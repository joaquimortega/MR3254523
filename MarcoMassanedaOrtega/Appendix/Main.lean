/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Appendix.Basic
public import MarcoMassanedaOrtega.Local
public import AnalysisToolkit.Dbar.Hormander
public import AnalysisToolkit.Complex.WeakDbar
public import AnalysisToolkit.Complex.RemovableSingularity

/-!
# Appendix: the solution of the `∂̄`-equation

Real inequalities, the bounds of the singular weight `Ψ = appendixWeight`, Hörmander's theorem on
`ℂ ∖ {η}`, the removable singularity at `η`, the weighted `L²` bound with decay and the `L^∞` bound
through Lemma 19(a) (`appendix_core`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Real inequalities -/

/-- The decay comparison on `D(z, ρ(z))`: if `ρ(z) ≤ A ρ(η) (1 + t(z))^{1-δ}` and
`|ζ - η| ≥ |z - η| - ρ(z)`, then `1 + t(ζ) ≥ (1 + t(z))/(2A)^{1/δ}`, with `t = |· - η|/ρ(η)`. -/
theorem appendix_one_add_ge {A δ ρη ρz d dz : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρη : 0 < ρη) (hdz : 0 ≤ dz) (hd : 0 ≤ d)
    (hρz : ρz ≤ A * ρη * (1 + dz / ρη) ^ (1 - δ)) (hdd : dz - ρz ≤ d) :
    (1 + dz / ρη) / (2 * A) ^ (1 / δ) ≤ 1 + d / ρη := by
  set T := 1 + dz / ρη
  have hT1 : 1 ≤ T := by have : 0 ≤ dz / ρη := div_nonneg hdz hρη.le; linarith
  have hc2 : 2 ≤ (2 * A) ^ (1 / δ) := by
    have h1 : (2 * A) ^ (1 : ℝ) ≤ (2 * A) ^ (1 / δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [le_div_iff₀ hδ]; linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hc0 : 0 < (2 * A) ^ (1 / δ) := by linarith
  have hd0 : 0 ≤ d / ρη := div_nonneg hd hρη.le
  rcases le_or_gt (2 * A) (T ^ δ) with hcase | hcase
  · have hTδ : 0 < T ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    have h1 : T ^ (1 - δ) = T / T ^ δ := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]
    have h2 : A * T ^ (1 - δ) ≤ T / 2 := by
      rw [h1, mul_div_assoc', div_le_div_iff₀ hTδ two_pos]
      nlinarith
    have h3 : ρz / ρη ≤ A * T ^ (1 - δ) := by
      rw [div_le_iff₀ hρη]
      calc ρz ≤ A * ρη * T ^ (1 - δ) := hρz
        _ = A * T ^ (1 - δ) * ρη := by ring
    have h4 : (dz - ρz) / ρη ≤ d / ρη := div_le_div_of_nonneg_right hdd hρη.le
    have h5 : (dz - ρz) / ρη = dz / ρη - ρz / ρη := sub_div _ _ _
    have h6 : T / (2 * A) ^ (1 / δ) ≤ T / 2 :=
      div_le_div_of_nonneg_left (by linarith) two_pos hc2
    linarith
  · have h1 : T < (2 * A) ^ (1 / δ) := by
      have := Real.rpow_lt_rpow (by positivity) hcase (by positivity : (0 : ℝ) < 1 / δ)
      rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hδ.ne', Real.rpow_one] at this
    have h2 : T / (2 * A) ^ (1 / δ) < 1 := (div_lt_one hc0).2 h1
    linarith

/-- Comparable bases: if `y ≤ C x` and `x ≤ C y` (`C ≥ 1`, `y > 0`) then
`x^{-M} ≤ C^{|M|} y^{-M}` for every real `M`. -/
theorem appendix_rpow_neg_le {x y C M : ℝ} (hC : 1 ≤ C) (hy : 0 < y) (h1 : y ≤ C * x)
    (h2 : x ≤ C * y) : x ^ (-M) ≤ C ^ |M| * y ^ (-M) := by
  have hC0 : 0 < C := by linarith
  have hx : 0 < x := by
    by_contra hx
    nlinarith [not_lt.1 hx]
  rcases le_or_gt 0 M with hM | hM
  · have hyx : y / C ≤ x := by rw [div_le_iff₀ hC0]; linarith
    calc x ^ (-M) ≤ (y / C) ^ (-M) := Real.rpow_le_rpow_of_nonpos (by positivity) hyx (by linarith)
      _ = C ^ |M| * y ^ (-M) := by
          rw [abs_of_nonneg hM, Real.div_rpow hy.le hC0.le, Real.rpow_neg hC0.le]
          field_simp
  · calc x ^ (-M) ≤ (C * y) ^ (-M) := Real.rpow_le_rpow hx.le h2 (by linarith)
      _ = C ^ |M| * y ^ (-M) := by rw [abs_of_neg hM, Real.mul_rpow hC0.le hy.le]

/-- `(1 + t)^{-N} ≤ (1 + t)^{-M}` for `t ≥ 0`, `M ≤ N`. -/
theorem appendix_one_add_rpow_neg_le {t M N : ℝ} (ht : 0 ≤ t) (hMN : M ≤ N) :
    (1 + t) ^ (-N) ≤ (1 + t) ^ (-M) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- `(e^{-x})² = e^{-2x}`. -/
theorem appendix_exp_neg_sq (x : ℝ) : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
  rw [← Real.exp_natCast_mul]
  ring_nf

/-! ## The singular weight `Ψ` -/

section Weight

variable {φ : ℂ → ℝ} {ρη R N : ℝ} {η z : ℂ}

/-- `e^{-2φ} (1 + |z - η|/ρη)^{2N} ≤ (2R²)^N e^{-Ψ}` off `η` (the decay factor). -/
theorem appendixWeight_lower_decay (hρ : 0 < ρη) (hR : 1 ≤ R) (hN : 0 ≤ N) (hz : z ≠ η) :
    Real.exp (-φ z) ^ 2 * (1 + dist z η / ρη) ^ (2 * N) ≤
      (2 * R ^ 2) ^ N * Real.exp (-appendixWeight φ ρη R N η z) := by
  rw [appendix_exp_neg_sq]
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hlog : 2 * Real.log s ≤ Real.log (1 + s ^ 2) := by
    have := Real.log_pow s 2
    push_cast at this
    rw [← this]
    exact Real.log_le_log (by positivity) (by linarith)
  have e : -appendixWeight φ ρη R N η z = -2 * φ z + 2 * (Real.log (1 + s ^ 2) - 2 * Real.log s)
      + N * Real.log (1 + s ^ 2) := by
    simp only [appendixWeight, ← hs]
    ring
  have h1 : Real.exp (-2 * φ z) * (1 + s ^ 2) ^ N ≤ Real.exp (-appendixWeight φ ρη R N η z) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp, e]
    nlinarith
  have ht : dist z η / ρη = R * s := by
    rw [hs, dist_eq_norm]
    field_simp
  have h2 : (1 + dist z η / ρη) ^ (2 * N) ≤ (2 * R ^ 2) ^ N * (1 + s ^ 2) ^ N := by
    rw [ht, Real.rpow_mul (by positivity), Real.rpow_two, ← Real.mul_rpow (by positivity)
      (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hN
    nlinarith [sq_nonneg (R * s - 1)]
  calc Real.exp (-2 * φ z) * (1 + dist z η / ρη) ^ (2 * N)
      ≤ Real.exp (-2 * φ z) * ((2 * R ^ 2) ^ N * (1 + s ^ 2) ^ N) := by gcongr
    _ = (2 * R ^ 2) ^ N * (Real.exp (-2 * φ z) * (1 + s ^ 2) ^ N) := by ring
    _ ≤ (2 * R ^ 2) ^ N * Real.exp (-appendixWeight φ ρη R N η z) := by gcongr

/-- `e^{-2φ} (Rρη)⁴/|z - η|⁴ ≤ e^{-Ψ}` off `η` (the singularity). -/
theorem appendixWeight_lower_sing (hρ : 0 < ρη) (hR : 0 < R) (hN : 0 ≤ N) (hz : z ≠ η) :
    Real.exp (-φ z) ^ 2 * (R * ρη) ^ 4 / ‖z - η‖ ^ 4 ≤
      Real.exp (-appendixWeight φ ρη R N η z) := by
  rw [appendix_exp_neg_sq]
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hl : 0 ≤ Real.log (1 + s ^ 2) := Real.log_nonneg (by nlinarith)
  have e4 : Real.exp (4 * Real.log s) = s ^ 4 := by
    have := Real.log_pow s 4
    push_cast at this
    rw [← this, Real.exp_log (by positivity)]
  have h1 : -2 * φ z - 4 * Real.log s ≤ -appendixWeight φ ρη R N η z := by
    simp only [appendixWeight, ← hs]
    nlinarith
  calc Real.exp (-2 * φ z) * (R * ρη) ^ 4 / ‖z - η‖ ^ 4
      = Real.exp (-2 * φ z - 4 * Real.log s) := by
        rw [Real.exp_sub, e4, hs, div_pow]
        field_simp
    _ ≤ Real.exp (-appendixWeight φ ρη R N η z) := Real.exp_le_exp.2 h1

/-- On the annulus `ρη ≤ |z - η| ≤ √2 ρη`: `e^{-Ψ} ≤ e^{-2φ} R⁴ 3^{2+N}`. -/
theorem appendixWeight_upper (hρ : 0 < ρη) (hR : 1 ≤ R) (hN : 0 ≤ N) (h1 : ρη ≤ ‖z - η‖)
    (h2 : ‖z - η‖ ^ 2 ≤ 2 * ρη ^ 2) :
    Real.exp (-appendixWeight φ ρη R N η z) ≤
      Real.exp (-φ z) ^ 2 * Real.exp (4 * Real.log R + (2 + N) * Real.log 3) := by
  rw [appendix_exp_neg_sq]
  set s := ‖z - η‖ / (R * ρη) with hs
  have hd : 0 < ‖z - η‖ := lt_of_lt_of_le hρ h1
  have hs1 : R⁻¹ ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]
    calc R⁻¹ * (R * ρη) = ρη := by field_simp
      _ ≤ ‖z - η‖ := h1
  have hlogs : -Real.log R ≤ Real.log s := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) hs1
  have hs2 : s ^ 2 ≤ 2 := by
    rw [hs, div_pow, div_le_iff₀ (by positivity)]
    have : 1 ≤ R ^ 2 := one_le_pow₀ hR
    nlinarith
  have hlog3 : Real.log (1 + s ^ 2) ≤ Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : (2 + N) * Real.log (1 + s ^ 2) ≤ (2 + N) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hlog3 (by linarith)
  rw [← Real.exp_add, Real.exp_le_exp]
  simp only [appendixWeight, ← hs]
  linarith

end Weight

/-! ## The function `F` -/

section F

variable {μ : Measure ℂ} {H : ℂ → ℂ} {η : ℂ}

/-- `F(z) ≠ 0 ⇒ |z - η| < √2 ρ(η)`. -/
theorem norm_sub_lt_of_appendixF_ne_zero (hρ : 0 < massRadius μ η) {z : ℂ}
    (hz : appendixF μ H η z ≠ 0) : ‖z - η‖ < Real.sqrt 2 * massRadius μ η := by
  have h : ‖z - η‖ ^ 2 < 2 * massRadius μ η ^ 2 := by
    by_contra h
    exact hz (appendixF_eq_zero hρ (not_lt.1 h))
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rwa [mul_pow, Real.sq_sqrt (by norm_num)]

theorem appendix_sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' two_pos]
  norm_num

/-- `|F| e^{-φ} ≤ √2 e^A ρ(η) e^{-φ(η)}`, from `|φ - φ(η) - Re H| ≤ A` on `D(η, 2ρ(η))`. -/
theorem norm_appendixF_mul_exp_le {φ : ℂ → ℝ} {A : ℝ} (hρ : 0 < massRadius μ η)
    (hA : ∀ z ∈ ball η (2 * massRadius μ η), |φ z - φ η - (H z).re| ≤ A) (z : ℂ) :
    ‖appendixF μ H η z‖ * Real.exp (-φ z) ≤
      Real.sqrt 2 * Real.exp A * massRadius μ η * Real.exp (-φ η) := by
  by_cases hz : appendixF μ H η z = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  have hlt := norm_sub_lt_of_appendixF_ne_zero hρ hz
  have hzb : z ∈ ball η (2 * massRadius μ η) := by
    rw [mem_ball, dist_eq_norm]
    nlinarith [appendix_sqrt_two_lt_two]
  have hre : (H z).re ≤ φ z - φ η + A := by
    have := (abs_le.1 (hA z hzb)).1
    linarith
  have e : Real.exp (φ z - φ η + A) * Real.exp (-φ z) = Real.exp A * Real.exp (-φ η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc ‖appendixF μ H η z‖ * Real.exp (-φ z)
      ≤ Real.sqrt 2 * massRadius μ η * Real.exp (H z).re * Real.exp (-φ z) := by
        gcongr
        exact norm_appendixF_le hρ z
    _ ≤ Real.sqrt 2 * massRadius μ η * Real.exp (φ z - φ η + A) * Real.exp (-φ z) := by
        gcongr
    _ = Real.sqrt 2 * massRadius μ η * (Real.exp (φ z - φ η + A) * Real.exp (-φ z)) := by ring
    _ = Real.sqrt 2 * Real.exp A * massRadius μ η * Real.exp (-φ η) := by rw [e]; ring

/-- The weighted `L²` norm of `F` with the decay weight `(1 + |z - η|/ρ(η))^{2N}`. -/
theorem lintegral_appendixF_le {φ : ℂ → ℝ} {A N : ℝ} (hρ : 0 < massRadius μ η) (hN : 0 ≤ N)
    (hA : ∀ z ∈ ball η (2 * massRadius μ η), |φ z - φ η - (H z).re| ≤ A) :
    ∫⁻ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / massRadius μ η) ^ (2 * N)) ≤
      ENNReal.ofReal (8 * Real.pi * Real.exp A ^ 2 * 3 ^ (2 * N) *
        massRadius μ η ^ 4 * Real.exp (-φ η) ^ 2) := by
  set ρ := massRadius μ η
  set c : ℝ := 2 * Real.exp A ^ 2 * 3 ^ (2 * N) * ρ ^ 2 * Real.exp (-φ η) ^ 2 with hc
  have hpt : ∀ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
      (1 + dist z η / ρ) ^ (2 * N)) ≤ (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal c) z := by
    intro z
    by_cases hz : appendixF μ H η z = 0
    · simp [hz]
    have hlt := norm_sub_lt_of_appendixF_ne_zero hρ hz
    have hzb : z ∈ ball η (2 * ρ) := by
      rw [mem_ball, dist_eq_norm]
      nlinarith [appendix_sqrt_two_lt_two]
    rw [indicator_of_mem hzb]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := norm_appendixF_mul_exp_le hρ hA z
    have h0 : 0 ≤ ‖appendixF μ H η z‖ * Real.exp (-φ z) := by positivity
    have h2 : (‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 ≤
        (Real.sqrt 2 * Real.exp A * ρ * Real.exp (-φ η)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : (1 + dist z η / ρ) ^ (2 * N) ≤ 3 ^ (2 * N) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [dist_eq_norm]
      have : ‖z - η‖ / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; nlinarith [appendix_sqrt_two_lt_two]
      linarith
    have e : (Real.sqrt 2 * Real.exp A * ρ * Real.exp (-φ η)) ^ 2 =
        2 * Real.exp A ^ 2 * ρ ^ 2 * Real.exp (-φ η) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [e] at h2
    calc (‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 * (1 + dist z η / ρ) ^ (2 * N)
        ≤ (2 * Real.exp A ^ 2 * ρ ^ 2 * Real.exp (-φ η) ^ 2) * 3 ^ (2 * N) := by gcongr
      _ = c := by rw [hc]; ring
  calc ∫⁻ z, ENNReal.ofReal ((‖appendixF μ H η z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / ρ) ^ (2 * N))
      ≤ ∫⁻ z, (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal c) z := lintegral_mono hpt
    _ = ENNReal.ofReal c * volume (ball η (2 * ρ)) := lintegral_indicator_const measurableSet_ball _
    _ = ENNReal.ofReal (8 * Real.pi * Real.exp A ^ 2 * 3 ^ (2 * N) * ρ ^ 4 *
          Real.exp (-φ η) ^ 2) := by
        rw [volume_ball_eq_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity), hc]
        congr 1
        ring

/-- `|F(z)| e^{-φ(z)} ρ(z) ≤ 3√2 e^A 3^N ρ(η)² e^{-φ(η)} (1 + |z - η|/ρ(η))^{-N}`
(`F` vanishes off `D(η, √2 ρ(η))`, where `ρ ≤ 3ρ(η)` and `1 + t ≤ 3`). -/
theorem appendixF_pointwise {φ : ℂ → ℝ} {A N : ℝ} (hρ : 0 < massRadius μ η) (hN : 0 ≤ N)
    (hA : ∀ z ∈ ball η (2 * massRadius μ η), |φ z - φ η - (H z).re| ≤ A) (z : ℂ) :
    ‖appendixF μ H η z‖ * Real.exp (-φ z) * massRadius μ z ≤
      3 * Real.sqrt 2 * Real.exp A * 3 ^ N * massRadius μ η ^ 2 * Real.exp (-φ η) *
        (1 + dist z η / massRadius μ η) ^ (-N) := by
  set ρ := massRadius μ η
  have hT : 0 < 1 + dist z η / ρ := by positivity
  have hrhs : 0 ≤ 3 * Real.sqrt 2 * Real.exp A * 3 ^ N * ρ ^ 2 * Real.exp (-φ η) *
      (1 + dist z η / ρ) ^ (-N) := by positivity
  by_cases hz : appendixF μ H η z = 0
  · rw [hz, norm_zero, zero_mul, zero_mul]
    exact hrhs
  have hlt := norm_sub_lt_of_appendixF_ne_zero hρ hz
  have h2 := appendix_sqrt_two_lt_two
  have hρz : massRadius μ z ≤ 3 * ρ := by
    have := massRadius_le_add_dist μ z η
    rw [dist_eq_norm] at this
    nlinarith
  have hT3 : 1 + dist z η / ρ ≤ 3 := by
    rw [dist_eq_norm]
    have : ‖z - η‖ / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; nlinarith
    linarith
  have h1 : 1 ≤ 3 ^ N * (1 + dist z η / ρ) ^ (-N) := by
    rw [Real.rpow_neg hT.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hT _), one_mul]
    exact Real.rpow_le_rpow hT.le hT3 hN
  have hF := norm_appendixF_mul_exp_le hρ hA z
  calc ‖appendixF μ H η z‖ * Real.exp (-φ z) * massRadius μ z
      ≤ (Real.sqrt 2 * Real.exp A * ρ * Real.exp (-φ η)) * (3 * ρ) :=
        mul_le_mul hF hρz (massRadius_nonneg μ z) (by positivity)
    _ = 3 * Real.sqrt 2 * Real.exp A * ρ ^ 2 * Real.exp (-φ η) * 1 := by ring
    _ ≤ 3 * Real.sqrt 2 * Real.exp A * ρ ^ 2 * Real.exp (-φ η) *
          (3 ^ N * (1 + dist z η / ρ) ^ (-N)) := by gcongr
    _ = _ := by ring

end F

/-! ## Hörmander's theorem on `ℂ ∖ {η}` -/

section Hormander

variable {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ} {H : ℂ → ℂ} {η : ℂ}

theorem IsRegularWeight.appendix_isDoublingMeasure (hφ : IsRegularWeight φ w Cd K) :
    IsDoublingMeasure (densityMeasure w) Cd :=
  hφ.doublingWeight.isDoublingMeasure hφ.doublingWith

theorem IsRegularWeight.appendix_density_pos (hφ : IsRegularWeight φ w Cd K) (z : ℂ) :
    0 < w z := by
  have hρ := hφ.appendix_isDoublingMeasure.massRadius_pos z
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  exact lt_of_lt_of_le (by positivity) (hφ.le_density z)

/-- `4/w(z) ≤ 4K ρ(z)²`. -/
theorem IsRegularWeight.appendix_inv_density_le (hφ : IsRegularWeight φ w Cd K) (z : ℂ) :
    (w z / 4)⁻¹ ≤ 4 * K * massRadius (densityMeasure w) z ^ 2 := by
  have hρ := hφ.appendix_isDoublingMeasure.massRadius_pos z
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  have hw := hφ.appendix_density_pos z
  have h := hφ.le_density z
  rw [inv_div, div_le_iff₀ hw]
  rw [div_le_iff₀ (by positivity)] at h
  have : K * (K⁻¹ * 1) = 1 := by field_simp
  nlinarith

/-- The integrand of Hörmander's estimate is `≤ B ρ(η)² e^{-2φ(η)}` on `D(η, 2ρ(η))`, and `0`
outside. -/
theorem appendix_hormander_integrand (hφ : IsRegularWeight φ w Cd K) {A N R C₁ : ℝ}
    (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hA : ∀ z ∈ ball η (2 * massRadius (densityMeasure w) η), |φ z - φ η - (H z).re| ≤ A)
    (hg : ∀ z, (dbar (appendixF (densityMeasure w) H η) z ≠ 0 →
        massRadius (densityMeasure w) η ≤ ‖z - η‖ ∧
          ‖z - η‖ ^ 2 ≤ 2 * massRadius (densityMeasure w) η ^ 2) ∧
        ‖dbar (appendixF (densityMeasure w) H η) z‖ ≤ C₁ * Real.exp (H z).re) (z : ℂ) :
    ENNReal.ofReal (‖dbar (appendixF (densityMeasure w) H η) z‖ ^ 2 *
        Real.exp (-appendixWeight φ (massRadius (densityMeasure w) η) R N η z) / (w z / 4)) ≤
      (ball η (2 * massRadius (densityMeasure w) η)).indicator (fun _ ↦ ENNReal.ofReal
        (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * Real.exp (4 * Real.log R + (2 + N) * Real.log 3) *
          massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) ^ 2)) z := by
  set ν := densityMeasure w
  set ρ := massRadius ν η
  have hρ : 0 < ρ := hφ.appendix_isDoublingMeasure.massRadius_pos η
  set g := dbar (appendixF ν H η)
  by_cases hz : g z = 0
  · simp [hz]
  obtain ⟨h12, h3⟩ := hg z
  obtain ⟨h1, h2⟩ := h12 hz
  have hlt : ‖z - η‖ < 2 * ρ := by
    have : ‖z - η‖ ^ 2 < (2 * ρ) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have hzb : z ∈ ball η (2 * ρ) := by rwa [mem_ball, dist_eq_norm]
  rw [indicator_of_mem hzb]
  refine ENNReal.ofReal_le_ofReal ?_
  have hre : (H z).re ≤ φ z - φ η + A := by
    have := (abs_le.1 (hA z hzb)).1
    linarith
  set E := Real.exp (4 * Real.log R + (2 + N) * Real.log 3)
  have hW := appendixWeight_upper (φ := φ) hρ hR hN h1 h2
  have hg2 : ‖g z‖ ^ 2 ≤ (C₁ * Real.exp (φ z - φ η + A)) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (h3.trans ?_) 2
    have hC₁ : 0 ≤ C₁ :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans h3)
    gcongr
  have hρz : massRadius ν z ≤ 3 * ρ := by
    have := massRadius_le_add_dist ν z η
    rw [dist_eq_norm] at this
    linarith
  have hinv : (w z / 4)⁻¹ ≤ 36 * K * ρ ^ 2 := by
    have := hφ.appendix_inv_density_le z
    have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
    have h0 := (hφ.appendix_isDoublingMeasure.massRadius_pos z).le
    calc (w z / 4)⁻¹ ≤ 4 * K * massRadius ν z ^ 2 := this
      _ ≤ 4 * K * (3 * ρ) ^ 2 := by gcongr
      _ = 36 * K * ρ ^ 2 := by ring
  have e : Real.exp (φ z - φ η + A) * Real.exp (-φ z) = Real.exp A * Real.exp (-φ η) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hw : 0 ≤ (w z / 4)⁻¹ := inv_nonneg.2 (by linarith [hφ.appendix_density_pos z])
  calc ‖g z‖ ^ 2 * Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)
      = ‖g z‖ ^ 2 * Real.exp (-appendixWeight φ ρ R N η z) * (w z / 4)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (C₁ * Real.exp (φ z - φ η + A)) ^ 2 * (Real.exp (-φ z) ^ 2 * E) *
          (36 * K * ρ ^ 2) := by gcongr
    _ = 36 * K * C₁ ^ 2 * (Real.exp (φ z - φ η + A) * Real.exp (-φ z)) ^ 2 * E * ρ ^ 2 := by
        ring
    _ = 36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2 := by rw [e]; ring

/-- **Hörmander's theorem** with the weight `e^{-Ψ}` on `ℂ ∖ {η}`: a solution `U`
of `∂̄U = ∂̄F` with `∫ |U|² e^{-Ψ} ≤ B ρ(η)⁴ e^{-2φ(η)}`. -/
theorem appendix_hormander_step (hφ : IsRegularWeight φ w Cd K) (h2 : ContDiff ℝ 2 φ)
    {A N R C₁ : ℝ} (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hRw : ∀ z, z ≠ η →
      w z / 4 ≤ ddbar (appendixWeight φ (massRadius (densityMeasure w) η) R N η) z)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius (densityMeasure w) η)))
    (hA : ∀ z ∈ ball η (2 * massRadius (densityMeasure w) η), |φ z - φ η - (H z).re| ≤ A)
    (hg : ∀ z, (dbar (appendixF (densityMeasure w) H η) z ≠ 0 →
        massRadius (densityMeasure w) η ≤ ‖z - η‖ ∧
          ‖z - η‖ ^ 2 ≤ 2 * massRadius (densityMeasure w) η ^ 2) ∧
        ‖dbar (appendixF (densityMeasure w) H η) z‖ ≤ C₁ * Real.exp (H z).re) :
    ∃ U : ℂ → ℂ, ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 *
        Real.exp (-appendixWeight φ (massRadius (densityMeasure w) η) R N η z)) ≤
      ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 *
        Real.exp (4 * Real.log R + (2 + N) * Real.log 3) *
          massRadius (densityMeasure w) η ^ 4 * Real.exp (-φ η) ^ 2) ∧
      IsWeakDbarSol {η}ᶜ U (dbar (appendixF (densityMeasure w) H η)) := by
  set ν := densityMeasure w
  set ρ := massRadius ν η
  have hρ : 0 < ρ := hφ.appendix_isDoublingMeasure.massRadius_pos η
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  set g := dbar (appendixF ν H η)
  set E := Real.exp (4 * Real.log R + (2 + N) * Real.log 3)
  have hF := contDiff_appendixF hρ hH
  have hgc : Continuous g :=
    continuous_dbar (hF.of_le (by exact_mod_cast le_top))
  have hI : ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖g z‖ ^ 2 *
        Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)) ≤
      ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 4 *
        Real.exp (-φ η) ^ 2) := by
    calc ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖g z‖ ^ 2 *
          Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4))
        ≤ ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 *
          Real.exp (-appendixWeight φ ρ R N η z) / (w z / 4)) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, (ball η (2 * ρ)).indicator (fun _ ↦ ENNReal.ofReal
            (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2)) z :=
          lintegral_mono (appendix_hormander_integrand hφ hR hN hA hg)
      _ = ENNReal.ofReal (36 * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 2 * Real.exp (-φ η) ^ 2) *
            volume (ball η (2 * ρ)) := lintegral_indicator_const measurableSet_ball _
      _ = ENNReal.ofReal (144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 * E * ρ ^ 4 *
            Real.exp (-φ η) ^ 2) := by
          rw [volume_ball_eq_ofReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  obtain ⟨U, hU2, hU1⟩ := exists_isWeakDbarSol_setLIntegral_le isOpen_compl_singleton
    (contDiffOn_appendixWeight h2 hρ (by linarith) N η) (hφ.continuous.div_const 4).continuousOn
    (fun z _ ↦ by linarith [hφ.appendix_density_pos z]) (fun z hz ↦ hRw z hz)
    hgc.aestronglyMeasurable
    (hI.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨U, hU1.trans hI, hU2⟩

end Hormander

/-! ## The entire function -/

section Entire

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {H : ℂ → ℂ} {η : ℂ}

/-- The `L²` condition for the removable singularity theorem in `appendix_entire_step`. -/
private theorem appendix_entire_step_L2 {φ : ℂ → ℝ} {η : ℂ} {ρ R N : ℝ} (hφc : Continuous φ)
    (hρ : 0 < ρ) (hR : 0 < R) (hN : 0 ≤ N) {F G U : ℂ → ℂ}
    (hae : ∀ᵐ z ∂(volume.restrict {η}ᶜ), (F - U) z = G z)
    (hU : ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 *
      Real.exp (-appendixWeight φ ρ R N η z)) < ∞) :
    ∫⁻ z in ball η ρ, ENNReal.ofReal (‖(G z - F z) / (z - η)‖ ^ 2 / ‖z - η‖ ^ 2) < ∞ := by
  set Ψ := appendixWeight φ ρ R N η
  have hΩ : IsOpen ({η}ᶜ : Set ℂ) := isOpen_compl_singleton
  set D : ℂ → ℂ := fun z ↦ (G z - F z) / (z - η) with hD
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall η ρ).exists_bound_of_continuousOn hφc.continuousOn
  set c : ℝ := Real.exp Mφ ^ 2 / (R * ρ) ^ 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ᵐ z ∂volume, z ∈ ({η}ᶜ : Set ℂ) → (F - U) z = G z :=
    (ae_restrict_iff' hΩ.measurableSet).1 hae
  have h2 : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ({η}ᶜ : Set ℂ) :=
    compl_mem_ae_iff.2 (measure_singleton η)
  have hpt : ∀ᵐ z ∂(volume.restrict (ball η ρ)), ENNReal.ofReal (‖D z‖ ^ 2 / ‖z - η‖ ^ 2) ≤
      ENNReal.ofReal c * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [h1, h2] with z hz hzη hzb
    have hzη' : z ≠ η := hzη
    have hGz : G z - F z = -U z := by rw [← hz hzη]; simp
    have hd : 0 < ‖z - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hzη')
    have hDz : ‖D z‖ = ‖U z‖ / ‖z - η‖ := by
      simp only [hD, hGz, norm_div, norm_neg]
    have hφz : φ z ≤ Mφ := (le_abs_self _).trans (hMφ z (ball_subset_closedBall hzb))
    have hW := appendixWeight_lower_sing (φ := φ) hρ hR hN hzη'
    have ha : 1 ≤ Real.exp Mφ * Real.exp (-φ z) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have key : 1 / ‖z - η‖ ^ 4 ≤ c * Real.exp (-Ψ z) := by
      calc 1 / ‖z - η‖ ^ 4 ≤ (Real.exp Mφ * Real.exp (-φ z)) ^ 2 / ‖z - η‖ ^ 4 := by
            gcongr
            nlinarith
        _ = c * (Real.exp (-φ z) ^ 2 * (R * ρ) ^ 4 / ‖z - η‖ ^ 4) := by
            rw [hc]
            field_simp
        _ ≤ c * Real.exp (-Ψ z) := by gcongr
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hDz]
    calc (‖U z‖ / ‖z - η‖) ^ 2 / ‖z - η‖ ^ 2 = ‖U z‖ ^ 2 * (1 / ‖z - η‖ ^ 4) := by
          field_simp
      _ ≤ ‖U z‖ ^ 2 * (c * Real.exp (-Ψ z)) := by gcongr
      _ = c * (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by ring
  calc ∫⁻ z in ball η ρ, ENNReal.ofReal (‖D z‖ ^ 2 / ‖z - η‖ ^ 2)
      ≤ ∫⁻ z in ball η ρ, ENNReal.ofReal c * ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal c * ∫⁻ z in ball η ρ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal c * ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by
        rw [restrict_compl_singleton]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

/-- From a solution `U` of `∂̄U = ∂̄F` on `ℂ ∖ {η}` with `∫ |U|² e^{-Ψ} < ∞`: an entire `f` with
`f(η) = 0`, `f'(η) = 1` and `F - f = U` a.e.  (`F - U` is holomorphic off `η`; near `η`,
`(F - U - F)/(z - η)` has a removable singularity with value `0` at `η`, because
`e^{-Ψ} ≳ |z - η|^{-4}` there.) -/
theorem appendix_entire_step (hφc : Continuous φ) {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hρ : 0 < massRadius μ η)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius μ η))) (hH0 : H η = 0) {U : ℂ → ℂ}
    (hU : ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 *
        Real.exp (-appendixWeight φ (massRadius μ η) R N η z)) < ∞)
    (hUs : IsWeakDbarSol {η}ᶜ U (dbar (appendixF μ H η))) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f η = 0 ∧ HasDerivAt f 1 η ∧
      ∀ᵐ z ∂(volume.restrict {η}ᶜ), appendixF μ H η z - f z = U z := by
  classical
  set ρ := massRadius μ η with hρdef
  set F := appendixF μ H η with hFdef
  set Ψ := appendixWeight φ ρ R N η with hΨ
  have hΩ : IsOpen ({η}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hF := contDiff_appendixF hρ hH
  have hFs : IsWeakDbarSol {η}ᶜ F (dbar F) :=
    isWeakDbarSol_of_contDiffOn hΩ (hF.of_le (by exact_mod_cast le_top)).contDiffOn
  have h0 : IsWeakDbarSol {η}ᶜ (F - U) 0 :=
    (hFs.sub hUs).congr hΩ.measurableSet (fun _ _ ↦ rfl) (fun z _ ↦ by simp)
  obtain ⟨G, hG, hae⟩ := h0.exists_differentiableOn_ae_eq hΩ
  -- `F` is holomorphic on `D(η, ρ)`
  have hball : ball η ρ ⊆ ball η (2 * ρ) := ball_subset_ball (by linarith)
  have hFd : DifferentiableOn ℂ F (ball η ρ) := by
    have : DifferentiableOn ℂ (fun z ↦ (z - η) * Complex.exp (H z)) (ball η ρ) :=
      (differentiableOn_id.sub_const η).mul ((hH.mono hball).cexp)
    exact this.congr (fun z hz ↦ appendixF_eq_of_mem_ball hz)
  set D : ℂ → ℂ := fun z ↦ (G z - F z) / (z - η) with hD
  have hDd : DifferentiableOn ℂ D (ball η ρ \ {η}) :=
    ((hG.mono fun z (hz : z ∈ ball η ρ \ {η}) ↦ hz.2).sub (hFd.mono sdiff_subset)).div
      (differentiableOn_id.sub_const η) fun z hz ↦ sub_ne_zero.2 hz.2
  -- the `L²` condition of the removable singularity theorem
  have hL2 : ∫⁻ z in ball η ρ, ENNReal.ofReal (‖D z‖ ^ 2 / ‖z - η‖ ^ 2) < ∞ :=
    appendix_entire_step_L2 hφc hρ hR hN hae hU
  set D' : ℂ → ℂ := Function.update D η 0 with hD'def
  have hD'd : DifferentiableOn ℂ D' (ball η ρ) :=
    differentiableOn_update_zero_of_setLIntegral_norm_sq_div_lt_top (ball_mem_nhds η hρ) hDd hL2
  have hD'0 : D' η = 0 := Function.update_self ..
  have hD'eq : ∀ z ∈ ball η ρ \ {η}, D' z = D z := fun z hz ↦
    Function.update_of_ne (show z ≠ η from hz.2) _ _
  -- the entire function
  set f : ℂ → ℂ := fun z ↦ if z = η then 0 else G z with hf
  have heqball : ∀ z ∈ ball η ρ, f z = F z + (z - η) * D' z := by
    intro z hz
    by_cases hzη : z = η
    · subst hzη
      simp [hf, hFdef, appendixF_self]
    · rw [hD'eq z ⟨hz, hzη⟩]
      have : z - η ≠ 0 := sub_ne_zero.2 hzη
      simp only [hf, hD, hzη, ite_false]
      field_simp
      ring
  have hloc : f =ᶠ[𝓝 η] fun z ↦ F z + (z - η) * D' z :=
    Filter.eventually_of_mem (ball_mem_nhds η hρ) heqball
  have hgd : DifferentiableOn ℂ (fun z ↦ F z + (z - η) * D' z) (ball η ρ) :=
    hFd.add ((differentiableOn_id.sub_const η).mul hD'd)
  refine ⟨f, fun z ↦ ?_, by simp [hf], ?_, ?_⟩
  · by_cases hzη : z = η
    · subst hzη
      exact (hgd.differentiableAt (ball_mem_nhds z hρ)).congr_of_eventuallyEq hloc
    · have hz' : f =ᶠ[𝓝 z] G := Filter.eventually_of_mem (hΩ.mem_nhds hzη)
        fun x hx ↦ by simp only [hf, show x ≠ η from hx, ite_false]
      exact (hG.differentiableAt (hΩ.mem_nhds hzη)).congr_of_eventuallyEq hz'
  · have hF' : HasDerivAt F 1 η := hasDerivAt_appendixF_self hρ hH hH0
    have hD'' : HasDerivAt D' (deriv D' η) η :=
      (hD'd.differentiableAt (ball_mem_nhds η hρ)).hasDerivAt
    have hm : HasDerivAt (fun z ↦ (z - η) * D' z) (1 * D' η + (η - η) * deriv D' η) η :=
      ((hasDerivAt_id' η).sub_const η).mul hD''
    have hs := hF'.add hm
    rw [hD'0, sub_self] at hs
    simp only [mul_zero, zero_mul, add_zero] at hs
    exact hs.congr_of_eventuallyEq hloc
  · filter_upwards [hae, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    have hzη : z ≠ η := hzΩ
    simp only [hf, hzη, ite_false, ← hz, Pi.sub_apply]
    ring

end Entire

/-! ## The weighted `L²` bounds with decay -/

section L2

variable {φ : ℂ → ℝ} {η : ℂ}

/-- `∫ |F - f|² e^{-2φ} (1 + |z - η|/ρη)^{2N} ≤ (2R²)^N ∫ |U|² e^{-Ψ}` when `F - f = U` a.e. -/
theorem appendix_L2_u {ρη R N B : ℝ} (hρ : 0 < ρη) (hR : 1 ≤ R) (hN : 0 ≤ N) {F f U : ℂ → ℂ}
    (hfU : ∀ᵐ z ∂(volume.restrict {η}ᶜ), F z - f z = U z)
    (hU : ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 *
      Real.exp (-appendixWeight φ ρη R N η z)) ≤ ENNReal.ofReal B) :
    ∫⁻ z, ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / ρη) ^ (2 * N)) ≤ ENNReal.ofReal ((2 * R ^ 2) ^ N * B) := by
  set Ψ := appendixWeight φ ρη R N η
  have hc : 0 ≤ (2 * R ^ 2) ^ N := by positivity
  calc ∫⁻ z, ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * (1 + dist z η / ρη) ^ (2 * N))
      = ∫⁻ z in {η}ᶜ, ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 *
          (1 + dist z η / ρη) ^ (2 * N)) := by rw [restrict_compl_singleton]
    _ ≤ ∫⁻ z in {η}ᶜ, ENNReal.ofReal ((2 * R ^ 2) ^ N) *
          ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfU, ae_restrict_mem (measurableSet_singleton η).compl] with z hz hzΩ
        have hzη : z ≠ η := hzΩ
        rw [← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hz, mul_pow]
        have hW := appendixWeight_lower_decay (φ := φ) hρ hR hN hzη
        calc ‖U z‖ ^ 2 * Real.exp (-φ z) ^ 2 * (1 + dist z η / ρη) ^ (2 * N)
            = ‖U z‖ ^ 2 * (Real.exp (-φ z) ^ 2 * (1 + dist z η / ρη) ^ (2 * N)) := by ring
          _ ≤ ‖U z‖ ^ 2 * ((2 * R ^ 2) ^ N * Real.exp (-Ψ z)) := by gcongr
          _ = (2 * R ^ 2) ^ N * (‖U z‖ ^ 2 * Real.exp (-Ψ z)) := by ring
    _ = ENNReal.ofReal ((2 * R ^ 2) ^ N) *
          ∫⁻ z in {η}ᶜ, ENNReal.ofReal (‖U z‖ ^ 2 * Real.exp (-Ψ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 * R ^ 2) ^ N) * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal ((2 * R ^ 2) ^ N * B) := (ENNReal.ofReal_mul hc).symm

/-- The decay weight `(1 + |z - η|/ρη)^{2N}` is continuous. -/
theorem appendix_continuous_decay {ρη N : ℝ} (hN : 0 ≤ N) :
    Continuous fun z : ℂ ↦ (1 + dist z η / ρη) ^ (2 * N) :=
  Continuous.rpow_const (by fun_prop) fun z ↦ Or.inr (by positivity)

/-- `∫ |f|² e^{-2φ} W ≤ 2 ∫ |F|² e^{-2φ} W + 2 ∫ |F - f|² e^{-2φ} W`. -/
theorem appendix_L2_f (hφc : Continuous φ) {ρη N BF Bu : ℝ} (hρ : 0 < ρη) (hN : 0 ≤ N)
    (hBF : 0 ≤ BF) (hBu : 0 ≤ Bu) {F f : ℂ → ℂ} (hFc : Continuous F)
    (hFI : ∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ 2 *
      (1 + dist z η / ρη) ^ (2 * N)) ≤ ENNReal.ofReal BF)
    (huI : ∫⁻ z, ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 *
      (1 + dist z η / ρη) ^ (2 * N)) ≤ ENNReal.ofReal Bu) :
    ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 * (1 + dist z η / ρη) ^ (2 * N)) ≤
      ENNReal.ofReal (2 * BF + 2 * Bu) := by
  set W : ℂ → ℝ := fun z ↦ (1 + dist z η / ρη) ^ (2 * N)
  have hWc : Continuous W := appendix_continuous_decay hN
  have hmeas : Measurable fun z ↦ 2 * ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z) :=
    (ENNReal.measurable_ofReal.comp (((hFc.norm.mul (Real.continuous_exp.comp
      hφc.neg)).pow 2).mul hWc).measurable).const_mul 2
  have h2x : ∀ x : ℝ, ENNReal.ofReal (2 * x) = 2 * ENNReal.ofReal x := fun x ↦ by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hpt : ∀ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 * W z) ≤
      2 * ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z) +
        2 * ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z) := by
    intro z
    have hW0 : 0 ≤ W z := by positivity
    have he : 0 < Real.exp (-φ z) := Real.exp_pos _
    have hn : ‖f z‖ ≤ ‖F z‖ + ‖F z - f z‖ := by
      have := norm_sub_le (F z) (F z - f z)
      rwa [sub_sub_cancel] at this
    have h1 : (‖f z‖ * Real.exp (-φ z)) ^ 2 * W z ≤
        2 * ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z) +
          2 * ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z) := by
      have h2 : (‖f z‖ * Real.exp (-φ z)) ^ 2 ≤
          2 * (‖F z‖ * Real.exp (-φ z)) ^ 2 + 2 * (‖F z - f z‖ * Real.exp (-φ z)) ^ 2 := by
        have h3 : ‖f z‖ * Real.exp (-φ z) ≤
            ‖F z‖ * Real.exp (-φ z) + ‖F z - f z‖ * Real.exp (-φ z) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right hn he.le
        have h4 : 0 ≤ ‖f z‖ * Real.exp (-φ z) := by positivity
        nlinarith [sq_nonneg (‖F z‖ * Real.exp (-φ z) - ‖F z - f z‖ * Real.exp (-φ z))]
      nlinarith
    calc ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 * W z)
        ≤ ENNReal.ofReal (2 * ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z) +
            2 * ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z)) := ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (2 * ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z)) +
            ENNReal.ofReal (2 * ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z)) :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [h2x, h2x]
  calc ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 * W z)
      ≤ ∫⁻ z, (2 * ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z) +
          2 * ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z)) := lintegral_mono hpt
    _ = 2 * (∫⁻ z, ENNReal.ofReal ((‖F z‖ * Real.exp (-φ z)) ^ 2 * W z)) +
          2 * ∫⁻ z, ENNReal.ofReal ((‖F z - f z‖ * Real.exp (-φ z)) ^ 2 * W z) := by
        rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal BF + 2 * ENNReal.ofReal Bu := by gcongr
    _ = ENNReal.ofReal (2 * BF + 2 * Bu) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), h2x, h2x]

end L2

/-! ## The `L^∞` bound through Lemma 19(a) -/

section Pointwise

variable {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}

/-- Integration against `σ = ρ⁻² dm` on a measurable set, for any integrand. -/
theorem appendix_setLIntegral_sigmaMeasure (μ : Measure ℂ) {s : Set ℂ} (hs : MeasurableSet s)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in s, g z ∂(sigmaMeasure μ) =
      ∫⁻ z in s, ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) * g z := by
  rw [sigmaMeasure, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_sigmaDensity μ)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- The local comparison in `appendix_pointwise`: on `D(z, ρ(z))` the integrand of `σ` is
bounded by the weighted integrand with the factor `K1`. -/
private theorem appendix_pointwise_local (hφ : IsRegularWeight φ w Cd K) {A' δ γ N : ℝ}
    (hA' : 1 ≤ A') (hδ : 0 < δ) (hδ1 : δ < 1) (hγ : 0 ≤ γ)
    (hcomp : ∀ z ζ : ℂ,
      massRadius (densityMeasure w) ζ ≤
          A' * massRadius (densityMeasure w) z * (1 + qdist (densityMeasure w) z ζ) ^ (1 - δ) ∧
        massRadius (densityMeasure w) z ≤
          A' * massRadius (densityMeasure w) ζ * (1 + qdist (densityMeasure w) z ζ) ^ γ)
    (hN : 0 ≤ N) (f : ℂ → ℂ) (η z : ℂ) :
    ∀ ζ ∈ rhoBall (densityMeasure w) z 1,
      ENNReal.ofReal ((massRadius (densityMeasure w) ζ ^ 2)⁻¹) *
        ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((A' * 2 ^ γ) ^ 2 * ((2 * A') ^ (1 / δ)) ^ (2 * N) *
          (massRadius (densityMeasure w) z ^ 2)⁻¹ *
          ((1 + dist z η / massRadius (densityMeasure w) η) ^ (2 * N))⁻¹) *
        ENNReal.ofReal ((‖f ζ‖ * Real.exp (-φ ζ)) ^ 2 *
          (1 + dist ζ η / massRadius (densityMeasure w) η) ^ (2 * N)) := by
  set ν := densityMeasure w
  set ρ := massRadius ν
  have hμ := hφ.appendix_isDoublingMeasure
  have hρη : 0 < ρ η := hμ.massRadius_pos η
  have hρz : 0 < ρ z := hμ.massRadius_pos z
  set T : ℂ → ℝ := fun x ↦ 1 + dist x η / ρ η with hT
  have hT1 : ∀ x, 1 ≤ T x := fun x ↦ by
    have := div_nonneg (dist_nonneg (x := x) (y := η)) hρη.le
    simp only [hT]
    linarith
  have hTpos : ∀ x, 0 < T x := fun x ↦ lt_of_lt_of_le one_pos (hT1 x)
  set c₀ := (2 * A') ^ (1 / δ)
  have hc₀ : 0 < c₀ := by positivity
  have hTz : 0 < T z ^ (2 * N) := Real.rpow_pos_of_pos (hTpos z) _
  set k := (A' * 2 ^ γ) ^ 2 * c₀ ^ (2 * N) with hk
  have hk0 : 0 ≤ k := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hc₀.le _)
  set K1 := k * (ρ z ^ 2)⁻¹ * (T z ^ (2 * N))⁻¹ with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (mul_nonneg hk0 (by positivity)) (inv_nonneg.2 hTz.le)
  intro ζ hζ
  have hζ' : dist ζ z < ρ z := by
    have : dist ζ z < 1 * ρ z := hζ
    linarith
  have hρζ : 0 < ρ ζ := hμ.massRadius_pos ζ
  set X := ‖f ζ‖ * Real.exp (-φ ζ)
  have hX0 : 0 ≤ X := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hX0 (by norm_num), Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK10]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ρ z ≤ A' * 2 ^ γ * ρ ζ := by
    have hq0 : 0 ≤ qdist ν z ζ := div_nonneg dist_nonneg hρz.le
    have hq : qdist ν z ζ ≤ 1 := by
      rw [qdist, div_le_one hρz, dist_comm]
      exact hζ'.le
    have h2 : (1 + qdist ν z ζ) ^ γ ≤ 2 ^ γ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hγ
    calc ρ z ≤ A' * ρ ζ * (1 + qdist ν z ζ) ^ γ := (hcomp z ζ).2
      _ ≤ A' * ρ ζ * 2 ^ γ := by gcongr
      _ = A' * 2 ^ γ * ρ ζ := by ring
  have h2 : (ρ ζ ^ 2)⁻¹ ≤ (A' * 2 ^ γ) ^ 2 * (ρ z ^ 2)⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := pow_le_pow_left₀ hρz.le h1 2
    rw [mul_pow] at this
    exact this
  have h3 : T z / c₀ ≤ T ζ := by
    refine appendix_one_add_ge (ρz := ρ z) hA' hδ hδ1 hρη dist_nonneg dist_nonneg ?_ ?_
    · have := (hcomp η z).1
      rwa [qdist, dist_comm η z] at this
    · have := dist_triangle z ζ η
      rw [dist_comm z ζ] at this
      linarith
  have h4 : T z ^ (2 * N) ≤ c₀ ^ (2 * N) * T ζ ^ (2 * N) := by
    have := Real.rpow_le_rpow (div_nonneg (hTpos z).le hc₀.le) h3 (by positivity : 0 ≤ 2 * N)
    rw [Real.div_rpow (hTpos z).le hc₀.le, div_le_iff₀ (Real.rpow_pos_of_pos hc₀ _)] at this
    linarith
  have h5 : 1 ≤ c₀ ^ (2 * N) * T ζ ^ (2 * N) * (T z ^ (2 * N))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hTz, one_mul]
    exact h4
  calc (ρ ζ ^ 2)⁻¹ * X ^ 2 ≤ (A' * 2 ^ γ) ^ 2 * (ρ z ^ 2)⁻¹ * X ^ 2 := by gcongr
    _ = (A' * 2 ^ γ) ^ 2 * (ρ z ^ 2)⁻¹ * X ^ 2 * 1 := by ring
    _ ≤ (A' * 2 ^ γ) ^ 2 * (ρ z ^ 2)⁻¹ * X ^ 2 *
          (c₀ ^ (2 * N) * T ζ ^ (2 * N) * (T z ^ (2 * N))⁻¹) := by gcongr
    _ = K1 * (X ^ 2 * T ζ ^ (2 * N)) := by rw [hK1, hk]; ring

/-- **The `L^∞` step** (replacing [Be, Lemma 3.1]): Lemma 19(a) on `D(z, ρ(z))` and the
decay comparison `1 + t(ζ) ≥ (1 + t(z))/(2A')^{1/δ}` there turn the weighted `L²` bound
`∫ |f|² e^{-2φ} (1 + t)^{2N} ≤ b²` into `|f(z)| e^{-φ(z)} ρ(z) ≤ C b (1 + t(z))^{-N}`. -/
theorem appendix_pointwise (hφ : IsRegularWeight φ w Cd K) {C₁₉ A' δ γ N : ℝ} (hC : 0 ≤ C₁₉)
    (h19 : ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall (densityMeasure w) z 1) →
      ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C₁₉ * ∫⁻ ζ in rhoBall (densityMeasure w) z 1,
          ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ) ∂(sigmaMeasure (densityMeasure w)))
    (hA' : 1 ≤ A') (hδ : 0 < δ) (hδ1 : δ < 1) (hγ : 0 ≤ γ)
    (hcomp : ∀ z ζ : ℂ,
      massRadius (densityMeasure w) ζ ≤
          A' * massRadius (densityMeasure w) z * (1 + qdist (densityMeasure w) z ζ) ^ (1 - δ) ∧
        massRadius (densityMeasure w) z ≤
          A' * massRadius (densityMeasure w) ζ * (1 + qdist (densityMeasure w) z ζ) ^ γ)
    (hN : 0 ≤ N) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (η : ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hI : ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 *
        (1 + dist z η / massRadius (densityMeasure w) η) ^ (2 * N)) ≤ ENNReal.ofReal (b ^ 2))
    (z : ℂ) :
    ‖f z‖ * Real.exp (-φ z) * massRadius (densityMeasure w) z ≤
      Real.sqrt (C₁₉ * (A' * 2 ^ γ) ^ 2 * ((2 * A') ^ (1 / δ)) ^ (2 * N)) * b *
        (1 + dist z η / massRadius (densityMeasure w) η) ^ (-N) := by
  set ν := densityMeasure w
  set ρ := massRadius ν
  have hμ := hφ.appendix_isDoublingMeasure
  have hρη : 0 < ρ η := hμ.massRadius_pos η
  have hρz : 0 < ρ z := hμ.massRadius_pos z
  set T : ℂ → ℝ := fun x ↦ 1 + dist x η / ρ η with hT
  have hT1 : ∀ x, 1 ≤ T x := fun x ↦ by
    have := div_nonneg (dist_nonneg (x := x) (y := η)) hρη.le
    simp only [hT]
    linarith
  have hTpos : ∀ x, 0 < T x := fun x ↦ lt_of_lt_of_le one_pos (hT1 x)
  set c₀ := (2 * A') ^ (1 / δ)
  have hc₀ : 0 < c₀ := by positivity
  have hTz : 0 < T z ^ (2 * N) := Real.rpow_pos_of_pos (hTpos z) _
  set k := (A' * 2 ^ γ) ^ 2 * c₀ ^ (2 * N) with hk
  have hk0 : 0 ≤ k := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hc₀.le _)
  set K1 := k * (ρ z ^ 2)⁻¹ * (T z ^ (2 * N))⁻¹ with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (mul_nonneg hk0 (by positivity)) (inv_nonneg.2 hTz.le)
  -- the pointwise bound on `D(z, ρ(z))`
  have hpt : ∀ ζ ∈ rhoBall ν z 1, ENNReal.ofReal ((ρ ζ ^ 2)⁻¹) *
      ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal K1 * ENNReal.ofReal ((‖f ζ‖ * Real.exp (-φ ζ)) ^ 2 * T ζ ^ (2 * N)) :=
    appendix_pointwise_local hφ hA' hδ hδ1 hγ hcomp hN f η z
  -- the `σ`-integral over `D(z, ρ(z))`
  have hBm : MeasurableSet (rhoBall ν z 1) := measurableSet_ball
  have hσ : ∫⁻ ζ in rhoBall ν z 1, ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ)
      ∂(sigmaMeasure ν) ≤ ENNReal.ofReal K1 * ENNReal.ofReal (b ^ 2) := by
    rw [appendix_setLIntegral_sigmaMeasure ν hBm]
    calc ∫⁻ ζ in rhoBall ν z 1, ENNReal.ofReal ((ρ ζ ^ 2)⁻¹) *
          ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ)
        ≤ ∫⁻ ζ in rhoBall ν z 1, ENNReal.ofReal K1 *
          ENNReal.ofReal ((‖f ζ‖ * Real.exp (-φ ζ)) ^ 2 * T ζ ^ (2 * N)) :=
          setLIntegral_mono' hBm hpt
      _ = ENNReal.ofReal K1 * ∫⁻ ζ in rhoBall ν z 1,
          ENNReal.ofReal ((‖f ζ‖ * Real.exp (-φ ζ)) ^ 2 * T ζ ^ (2 * N)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K1 * ∫⁻ ζ,
          ENNReal.ofReal ((‖f ζ‖ * Real.exp (-φ ζ)) ^ 2 * T ζ ^ (2 * N)) := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal (b ^ 2) := by gcongr
  have h6 : ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2) ≤
      ENNReal.ofReal (C₁₉ * (K1 * b ^ 2)) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hK10, ← Real.rpow_two,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ (2 : ℝ)
        ≤ ENNReal.ofReal C₁₉ * ∫⁻ ζ in rhoBall ν z 1,
          ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) ^ (2 : ℝ) ∂(sigmaMeasure ν) :=
          h19 f z hf.differentiableOn
      _ ≤ ENNReal.ofReal C₁₉ * (ENNReal.ofReal K1 * ENNReal.ofReal (b ^ 2)) := by gcongr
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  have e1 : (T z ^ (-N)) ^ 2 = (T z ^ (2 * N))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hTpos z).le, ← Real.rpow_neg (hTpos z).le]
    congr 1
    push_cast
    ring
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb) (Real.rpow_pos_of_pos (hTpos z) _).le) ?_
  calc (‖f z‖ * Real.exp (-φ z) * ρ z) ^ 2 = (‖f z‖ * Real.exp (-φ z)) ^ 2 * ρ z ^ 2 := by ring
    _ ≤ C₁₉ * (K1 * b ^ 2) * ρ z ^ 2 := by gcongr
    _ = C₁₉ * k * b ^ 2 * (T z ^ (2 * N))⁻¹ := by
        rw [hK1]
        field_simp
    _ = (Real.sqrt (C₁₉ * (A' * 2 ^ γ) ^ 2 * c₀ ^ (2 * N)) * b * T z ^ (-N)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e1, hk]
        ring

end Pointwise

/-! ## Lemma 47, core form -/

/-- **Lemma 47, core form**: the entire `f = F - u` with `f(η) = 0`, `f'(η) = 1`, and the
bounds `|f| e^{-φ} ρ ≤ C ρ(η)² e^{-φ(η)} (1 + t)^{-M}` and the same for `|F - f|` (`= |u|`). -/
theorem appendix_core (Cd : ℝ≥0) (K A M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ (η : ℂ) (H : ℂ → ℂ), DifferentiableOn ℂ H (rhoBall (densityMeasure w) η 2) → H η = 0 →
        (∀ z ∈ rhoBall (densityMeasure w) η 2, |φ z - φ η - (H z).re| ≤ A) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f η = 0 ∧ HasDerivAt f 1 η ∧
          (∀ z, ‖f z‖ * Real.exp (-φ z) * massRadius (densityMeasure w) z ≤
            C * massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) *
              (1 + dist z η / massRadius (densityMeasure w) η) ^ (-M)) ∧
          ∀ z, ‖appendixF (densityMeasure w) H η z - f z‖ * Real.exp (-φ z) *
              massRadius (densityMeasure w) z ≤
            C * massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) *
              (1 + dist z η / massRadius (densityMeasure w) η) ^ (-M) := by
  set N := max M 0
  have hN : 0 ≤ N := le_max_right _ _
  have hMN : M ≤ N := le_max_left _ _
  obtain ⟨R, hR1, hR⟩ := exists_R_appendixWeight Cd K N hN
  obtain ⟨C₁, -, hdbar⟩ := dbar_appendixF
  obtain ⟨A', δ, γ, hA', hδ, hδ1, hγ, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨C₁₉, hC₁₉, h19⟩ := lemma19a_pow Cd 1 one_pos 2 one_le_two
  set E := Real.exp (4 * Real.log R + (2 + N) * Real.log 3)
  set Bh := 144 * Real.pi * K * C₁ ^ 2 * Real.exp A ^ 2 * E
  set BF := 8 * Real.pi * Real.exp A ^ 2 * 3 ^ (2 * N)
  set Bf := 2 * BF + 2 * ((2 * R ^ 2) ^ N * Bh) with hBf
  set Cp := Real.sqrt (C₁₉ * (A' * 2 ^ γ) ^ 2 * ((2 * A') ^ (1 / δ)) ^ (2 * N)) *
    Real.sqrt Bf with hCp
  set CF := 3 * Real.sqrt 2 * Real.exp A * 3 ^ N
  have hCF0 : 0 < CF := by positivity
  refine ⟨CF + Cp, by positivity, fun φ w hφ h2 η H hH hH0 hA ↦ ?_⟩
  set ν := densityMeasure w
  set ρη := massRadius ν η
  have hμ := hφ.appendix_isDoublingMeasure
  have hρ : 0 < ρη := hμ.massRadius_pos η
  have hK : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  have hH' : DifferentiableOn ℂ H (ball η (2 * ρη)) := hH
  have hA2 : ∀ z ∈ ball η (2 * ρη), |φ z - φ η - (H z).re| ≤ A := hA
  -- Hörmander, the entire function, the weighted `L²` bounds
  obtain ⟨U, hU1, hU2⟩ := appendix_hormander_step hφ h2 hR1 hN
    (fun z hz ↦ hR φ w hφ h2 η z hz) hH' hA2 (hdbar ν H η hρ hH')
  obtain ⟨f, hfd, hf0, hf1, hfU⟩ := appendix_entire_step h2.continuous (by linarith : 0 < R) hN
    hρ hH' hH0 (hU1.trans_lt ENNReal.ofReal_lt_top) hU2
  have hu := appendix_L2_u (φ := φ) hρ hR1 hN hfU hU1
  have hFI := lintegral_appendixF_le (φ := φ) hρ hN hA2
  have hfI := appendix_L2_f h2.continuous hρ hN (by positivity) (by positivity)
    (contDiff_appendixF hρ hH').continuous hFI hu
  set b := Real.sqrt Bf * ρη ^ 2 * Real.exp (-φ η) with hb
  have hI : ∫⁻ z, ENNReal.ofReal ((‖f z‖ * Real.exp (-φ z)) ^ 2 *
      (1 + dist z η / ρη) ^ (2 * N)) ≤ ENNReal.ofReal (b ^ 2) := by
    refine hfI.trans_eq ?_
    congr 1
    rw [hb, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hBf]
    ring
  have hpw := appendix_pointwise hφ hC₁₉.le (h19 φ ν hφ.doublingWeight hφ.doublingWith) hA' hδ
    hδ1 hγ.le (hcomp ν hμ) hN hfd η (by positivity) hI
  have hFp := appendixF_pointwise (φ := φ) hρ hN hA2
  have hdec : ∀ z, (1 + dist z η / ρη) ^ (-N) ≤ (1 + dist z η / ρη) ^ (-M) := fun z ↦
    appendix_one_add_rpow_neg_le (div_nonneg dist_nonneg hρ.le) hMN
  have hf : ∀ z, ‖f z‖ * Real.exp (-φ z) * massRadius ν z ≤
      Cp * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := fun z ↦ by
    calc ‖f z‖ * Real.exp (-φ z) * massRadius ν z ≤ _ := hpw z
      _ = Cp * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := by rw [hb, hCp]; ring
  have hT0 : ∀ z, 0 ≤ ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := fun z ↦ by
    positivity
  have hfin : ∀ z, (CF + Cp) * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) ≤
      (CF + Cp) * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-M) := fun z ↦
    mul_le_mul_of_nonneg_left (hdec z) (by positivity)
  refine ⟨f, hfd, hf0, hf1, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine le_trans ?_ (hfin z)
    calc ‖f z‖ * Real.exp (-φ z) * massRadius ν z
        ≤ Cp * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := hf z
      _ = Cp * (ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N)) := by ring
      _ ≤ (CF + Cp) * (ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N)) :=
          mul_le_mul_of_nonneg_right (by linarith) (hT0 z)
      _ = (CF + Cp) * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := by ring
  · refine le_trans ?_ (hfin z)
    have hn : ‖appendixF ν H η z - f z‖ ≤ ‖appendixF ν H η z‖ + ‖f z‖ := norm_sub_le _ _
    have he : 0 ≤ Real.exp (-φ z) * massRadius ν z :=
      mul_nonneg (Real.exp_pos _).le (massRadius_nonneg ν z)
    have hF1 : ‖appendixF ν H η z‖ * Real.exp (-φ z) * massRadius ν z ≤
        CF * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := hFp z
    calc ‖appendixF ν H η z - f z‖ * Real.exp (-φ z) * massRadius ν z
        ≤ (‖appendixF ν H η z‖ + ‖f z‖) * Real.exp (-φ z) * massRadius ν z := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hn he
      _ = ‖appendixF ν H η z‖ * Real.exp (-φ z) * massRadius ν z +
            ‖f z‖ * Real.exp (-φ z) * massRadius ν z := by ring
      _ ≤ CF * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) +
            Cp * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := add_le_add hF1 (hf z)
      _ = (CF + Cp) * ρη ^ 2 * Real.exp (-φ η) * (1 + dist z η / ρη) ^ (-N) := by ring

end MMO
