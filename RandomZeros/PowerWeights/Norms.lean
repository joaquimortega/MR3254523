/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.PowerWeights.Gamma
public import RandomZeros.PowerWeights.Scaling
public import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The norms of the monomials for the weights `|z|^α / 2`

Appendix A of the paper: `zⁿ ∈ F²` and `‖zⁿ‖² ≃ Γ(2n/α + 1)`, with a bound for the part of the
norm outside a disc. The proof passes to polar coordinates and uses `ρ⁻² ≃ |z|^{α - 2}` outside the
unit disc.
-/

open MeasureTheory Metric Set Complex Filter AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate

public section

namespace RandomZeros

variable {α : ℝ} {μ : Measure ℂ}

/-- The radial integral of `‖z‖^{2n} e^{-‖z‖^α} ‖z‖^{α-2}` outside a disc. -/
private theorem integral_compl_ball_pow (hα : 0 < α) (n : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      2 * Real.pi / α * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
  set g : ℝ → ℝ := (Ici X).indicator
    fun r ↦ r ^ (2 * n) * Real.exp (-r ^ α) * r ^ (α - 2) with hg
  set G : ℝ → ℝ := (Ici (X ^ α)).indicator fun u ↦ u ^ (2 * n / α) * Real.exp (-u) with hG
  have h1 : ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      ∫ z : ℂ, g ‖z‖ := by
    rw [← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have : z ∈ (ball (0 : ℂ) X)ᶜ ↔ ‖z‖ ∈ Ici X := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_Ici]
    by_cases h : ‖z‖ ∈ Ici X
    · simp only [hg, indicator_of_mem h, indicator_of_mem (this.2 h)]
    · simp only [hg, indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  have h2 : ∫ r in Ioi (0 : ℝ), r • g r = α⁻¹ * ∫ u in Ioi (0 : ℝ), G u := by
    rw [← integral_comp_rpow_Ioi G hα.ne', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hiff : r ^ α ∈ Ici (X ^ α) ↔ r ∈ Ici X := Real.rpow_le_rpow_iff hX hr.le hα
    simp only [smul_eq_mul, abs_of_pos hα]
    by_cases h : r ∈ Ici X
    · simp only [hg, hG, indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      have e1 : (r ^ α) ^ (2 * (n : ℝ) / α) = r ^ (2 * n) := by
        rw [← Real.rpow_mul hr.le, ← Real.rpow_natCast]
        push_cast
        rw [mul_div_cancel₀ _ hα.ne']
      have e2 : r * r ^ (α - 2) = r ^ (α - 1) := by
        nth_rewrite 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr]
        ring_nf
      rw [e1, ← e2]
      field_simp
    · simp only [hg, hG, indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h), mul_zero]
  have h3 : ∫ u in Ioi (0 : ℝ), G u = ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
    rw [hG, setIntegral_indicator measurableSet_Ici]
    rcases (Real.rpow_nonneg hX α).eq_or_lt with h | h
    · rw [← h, inter_eq_left.2 Ioi_subset_Ici_self]
    · have : Ioi (0 : ℝ) ∩ Ici (X ^ α) = Ici (X ^ α) :=
        inter_eq_right.2 fun u hu ↦ h.trans_le hu
      rw [this, integral_Ici_eq_integral_Ioi]
  rw [h1, TauCeti.integral_fun_norm_complex, h2, h3, smul_eq_mul]
  ring

/-- The integral of `‖z‖^{2n} e^{-‖z‖^α} ‖z‖^{α-2}` over the plane is `2π/α Γ(2n/α + 1)`. -/
private theorem integral_pow (hα : 0 < α) (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      2 * Real.pi / α * Real.Gamma (2 * n / α + 1) := by
  have h := integral_compl_ball_pow hα n (X := 0) le_rfl
  rw [ball_zero, compl_empty, setIntegral_univ, Real.zero_rpow hα.ne'] at h
  have hs : (0 : ℝ) ≤ 2 * n / α := by positivity
  rw [h, integral_rpow_mul_exp_neg (by linarith)]

/-- The function `‖z‖^{2n} e^{-‖z‖^α} ‖z‖^{α-2}` is integrable. -/
private theorem integrable_pow (hα : 0 < α) (n : ℕ) :
    Integrable fun z : ℂ ↦ ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow hα n]
  have := Real.Gamma_pos_of_pos (show 0 < 2 * (n : ℝ) / α + 1 by positivity)
  positivity

/-- `ρ⁻²` is bounded on the unit disc and comparable to `‖z‖^{α-2}` outside it. -/
private theorem inv_massRadius_sq_bounds (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ M : ℝ, 0 < M ∧ (∀ z : ℂ, ‖z‖ < 1 → (massRadius μ z ^ 2)⁻¹ ≤ M) ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → M⁻¹ * ‖z‖ ^ (α - 2) ≤ (massRadius μ z ^ 2)⁻¹ ∧
        (massRadius μ z ^ 2)⁻¹ ≤ M * ‖z‖ ^ (α - 2) := by
  obtain ⟨_, A, _, hA, hρ⟩ := exists_massRadius_bounds_rpow hα hφ
  set b : ℝ := 2 ^ |α - 2| with hb
  have : 0 < b := by positivity
  set M : ℝ := A ^ 2 * b with hM
  have hM0 : 0 < M := by positivity
  set w : ℂ → ℝ := fun z ↦ (massRadius μ z ^ 2)⁻¹
  -- `ρ⁻² ≃ (1 + |z|)^{α - 2}`
  have hwb : ∀ z : ℂ, (A ^ 2)⁻¹ * (1 + ‖z‖) ^ (α - 2) ≤ w z ∧
      w z ≤ A ^ 2 * (1 + ‖z‖) ^ (α - 2) := by
    intro z
    have ht : 0 < 1 + ‖z‖ := by positivity
    set t := (1 + ‖z‖) ^ (1 - α / 2) with htdef
    have : 0 < t := Real.rpow_pos_of_pos ht _
    have e : (1 + ‖z‖) ^ (α - 2) = (t ^ 2)⁻¹ := by
      rw [htdef, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]
      congr 1
      push_cast
      ring
    obtain ⟨l, u⟩ := hρ z
    have hρ0 : 0 < massRadius μ z := lt_of_lt_of_le (by positivity) l
    rw [e]
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ0.le u 2)
    · have : (A⁻¹ * t) ^ 2 ≤ massRadius μ z ^ 2 := pow_le_pow_left₀ (by positivity) l 2
      have h := inv_anti₀ (by positivity) this
      rwa [mul_pow, mul_inv, inv_pow, inv_inv] at h
  -- comparison with `|z|^{α - 2}` for `|z| ≥ 1`
  have hcomp : ∀ z : ℂ, 1 ≤ ‖z‖ → M⁻¹ * ‖z‖ ^ (α - 2) ≤ w z ∧ w z ≤ M * ‖z‖ ^ (α - 2) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := one_pos.trans_le hz
    have h1 : (1 + ‖z‖) / ‖z‖ ≤ (1 / 2 : ℝ)⁻¹ := by
      rw [div_le_iff₀ hz0]; norm_num; linarith
    have h2 : (1 / 2 : ℝ) ≤ (1 + ‖z‖) / ‖z‖ := by
      rw [le_div_iff₀ hz0]; linarith
    have h3 := MMO.ExMeasure.rpow_mem_of_mem_Icc (by norm_num) h2 h1 (α - 2)
    have e : (1 + ‖z‖) ^ (α - 2) = ((1 + ‖z‖) / ‖z‖) ^ (α - 2) * ‖z‖ ^ (α - 2) := by
      rw [← Real.mul_rpow (by positivity) hz0.le, div_mul_cancel₀ _ hz0.ne']
    have e2 : (1 / 2 : ℝ) ^ |α - 2| = b⁻¹ := by rw [hb, one_div, Real.inv_rpow two_pos.le]
    have e3 : ((1 / 2 : ℝ)⁻¹) ^ |α - 2| = b := by rw [hb, one_div, inv_inv]
    rw [e2, e3] at h3
    have : 0 ≤ ‖z‖ ^ (α - 2) := by positivity
    constructor
    · refine le_trans ?_ (hwb z).1
      rw [e, hM, mul_inv, mul_assoc]
      gcongr
      exact h3.1
    · refine (hwb z).2.trans ?_
      rw [e, hM, mul_assoc]
      gcongr
      exact h3.2
  refine ⟨M, hM0, fun z hz ↦ ?_, hcomp⟩
  have h2 : (1 + ‖z‖) ^ (α - 2) ≤ b := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z])
      (le_abs_self _)).trans ?_
    exact Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
  exact (hwb z).2.trans (by rw [hM]; gcongr)

/-- `‖wⁿ‖² e^{-2φ(w)} = ‖w‖^{2n} e^{-‖w‖^α}` for `φ = |z|^α / 2`. -/
theorem norm_pow_sq_mul_exp_rpow (n : ℕ) (w : ℂ) :
    ‖w ^ n‖ ^ 2 * Real.exp (-2 * (‖w‖ ^ α / 2)) = ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) := by
  rw [norm_pow, ← pow_mul, mul_comm n 2]
  ring_nf

/-- The weight `e^{-2φ}` of `φ = |z|^α / 2` is `e^{-|z|^α}`. -/
theorem ofReal_exp_rpow_weight (z : ℂ) :
    (Real.exp (-2 * (‖z‖ ^ α / 2)) : ℂ) = (Real.exp (-‖z‖ ^ α) : ℂ) := by
  congr 2; ring

/-- `f ḡ e^{-2φ}` is integrable for `f, g ∈ F²`. -/
theorem integrable_fockInner {φ : ℂ → ℝ} {f g : ℂ → ℂ} (hf : MemFockSpace φ μ f)
    (hg : MemFockSpace φ μ g) :
    Integrable (fun z ↦ f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ)) (sigmaMeasure μ) := by
  refine (hf.2.integrable_mul hg.2.star).congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [show -2 * φ z = -φ z + -φ z by ring, Real.exp_add]
  push_cast
  ring

/-- The integrals of the weight `|z|^α / 2` against `σ` on a set, as Lebesgue integrals. -/
private theorem setIntegral_sigmaMeasure_eq {w : ℂ → ℝ} (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hw : w = fun z ↦ (massRadius μ z ^ 2)⁻¹) {s : Set ℂ} (hs : MeasurableSet s) (f : ℂ → ℝ) :
    ∫ z in s, f z ∂sigmaMeasure μ = ∫ z in s, w z * f z := by
  subst hw
  rw [sigmaMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hwm.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hs]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hw0 z)]

section Weight

/-! In this section `w` is a density comparable to `‖z‖^{α-2}` outside the unit disc and bounded on
it, as `ρ⁻²` is. -/

variable {w : ℂ → ℝ} {M : ℝ}

/-- The integral of `w ‖z‖^{2n} e^{-‖z‖^α}` converges, and it is at most
`Mπ + M (2π/α) Γ(2n/α + 1)`. -/
private theorem integrable_weight_mul_and_integral_le (hα : 0 < α) (hwm : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) (hM0 : 0 < M) (hsmall : ∀ z : ℂ, ‖z‖ < 1 → w z ≤ M)
    (hcomp : ∀ z : ℂ, 1 ≤ ‖z‖ → w z ≤ M * ‖z‖ ^ (α - 2)) (n : ℕ) :
    Integrable (fun z ↦ w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α))) ∧
      ∫ z, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) ≤
        M * Real.pi + M * (2 * Real.pi / α * Real.Gamma (2 * n / α + 1)) := by
  set h : ℂ → ℝ := fun z ↦ ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)
  set k : ℂ → ℝ := fun z ↦ h z * ‖z‖ ^ (α - 2) with hk
  have hk0 : ∀ z, 0 ≤ k z := fun z ↦ by positivity
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ by positivity
  have hkint : Integrable k := integrable_pow hα n
  set D : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (fun _ ↦ M) with hD
  have hDint : Integrable D := by
    rw [hD, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have hdom : ∀ z, w z * h z ≤ D z + M * k z := by
    intro z
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
      have h1 : h z ≤ 1 := by
        have := mul_le_mul (pow_le_one₀ (n := 2 * n) (norm_nonneg z) hz.le)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (norm_nonneg z) α)))
          (Real.exp_pos _).le zero_le_one
        rwa [mul_one] at this
      have h4 : w z * h z ≤ M * 1 := mul_le_mul (hsmall z hz) h1 (hh0 z) hM0.le
      rw [hD, indicator_of_mem hzb]
      have := mul_nonneg hM0.le (hk0 z)
      linarith
    · have hzb : z ∉ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, not_lt]
      rw [hD, indicator_of_notMem hzb, zero_add]
      calc w z * h z ≤ M * ‖z‖ ^ (α - 2) * h z :=
            mul_le_mul_of_nonneg_right (hcomp z hz) (hh0 z)
        _ = M * k z := by rw [hk]; ring
  have hwh : Integrable fun z ↦ w z * h z := by
    refine (hDint.add (hkint.const_mul M)).mono'
      (hwm.mul (by fun_prop : Measurable h)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 z) (hh0 z))]
    exact hdom z
  refine ⟨hwh, ?_⟩
  have h1 : ∫ z, w z * h z ≤ ∫ z, (D z + M * k z) :=
    integral_mono hwh (hDint.add (hkint.const_mul M)) hdom
  have h2 : ∫ z, D z = M * Real.pi := by
    rw [hD, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm,
      Measure.real, Complex.volume_ball]
    simp
  have h3 : ∫ z, k z = 2 * Real.pi / α * Real.Gamma (2 * n / α + 1) := integral_pow hα n
  rwa [integral_add hDint (hkint.const_mul M), integral_const_mul, h2, h3] at h1

/-- Outside a disc of radius `X ≥ 1`, the integral of `w ‖z‖^{2n} e^{-‖z‖^α}` is comparable to the
tail `∫_{X^α}^∞ u^{2n/α} e^{-u} du` of the Gamma integral. -/
private theorem setIntegral_compl_ball_weight_bounds (hα : 0 < α)
    (hcomp : ∀ z : ℂ, 1 ≤ ‖z‖ → M⁻¹ * ‖z‖ ^ (α - 2) ≤ w z ∧ w z ≤ M * ‖z‖ ^ (α - 2)) {n : ℕ}
    (hwh : Integrable (fun z ↦ w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)))) {X : ℝ}
    (hX : 1 ≤ X) :
    (∫ z in (ball (0 : ℂ) X)ᶜ, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α))) ≤
        M * (2 * Real.pi / α) * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) ∧
      M⁻¹ * (2 * Real.pi / α) * (∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u)) ≤
        ∫ z in (ball (0 : ℂ) X)ᶜ, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) := by
  set h : ℂ → ℝ := fun z ↦ ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)
  set k : ℂ → ℝ := fun z ↦ h z * ‖z‖ ^ (α - 2) with hk
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ by positivity
  have hkint : Integrable k := integrable_pow hα n
  have hz1 : ∀ z ∈ (ball (0 : ℂ) X)ᶜ, 1 ≤ ‖z‖ := fun z hz ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    exact hX.trans hz
  have hI : ∫ z in (ball (0 : ℂ) X)ᶜ, k z =
      2 * Real.pi / α * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) :=
    integral_compl_ball_pow hα n (by linarith)
  constructor
  · rw [mul_assoc, ← hI, ← integral_const_mul]
    refine setIntegral_mono_on hwh.integrableOn (hkint.const_mul M).integrableOn
      measurableSet_ball.compl fun z hz ↦ ?_
    calc w z * h z ≤ M * ‖z‖ ^ (α - 2) * h z :=
          mul_le_mul_of_nonneg_right (hcomp z (hz1 z hz)).2 (hh0 z)
      _ = M * k z := by rw [hk]; ring
  · rw [mul_assoc, ← hI, ← integral_const_mul]
    refine setIntegral_mono_on (hkint.const_mul M⁻¹).integrableOn hwh.integrableOn
      measurableSet_ball.compl fun z hz ↦ ?_
    calc M⁻¹ * k z = M⁻¹ * ‖z‖ ^ (α - 2) * h z := by rw [hk]; ring
      _ ≤ w z * h z := mul_le_mul_of_nonneg_right (hcomp z (hz1 z hz)).1 (hh0 z)

/-- `zⁿ ∈ F²` for the weight `|z|^α / 2`, if the integral defining its norm converges. -/
private theorem memFockSpace_pow_rpow (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hw : w = fun z ↦ (massRadius μ z ^ 2)⁻¹) {n : ℕ}
    (hwh : Integrable (fun z ↦ w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)))) :
    MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := by
  subst hw
  refine ⟨differentiable_pow n, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ ↦ z ^ n * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ)) (sigmaMeasure μ) := by
    have : Measurable fun z : ℂ ↦ z ^ n * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ) := by fun_prop
    exact this.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, sigmaMeasure,
    integrable_withDensity_iff hwm.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hwh.congr (Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hw0 z), mul_comm, ← norm_pow_sq_mul_exp_rpow, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
  congr 3
  push_cast
  ring

end Weight

/-- The norm of `zⁿ`: `c_{αn}² = ∫ |z|^{2n} e^{-|z|^α} dm / ρ² ≃ Γ(2n/α + 1)`, and its tails. -/
theorem fockNormSq_pow_bounds (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      C⁻¹ * Real.Gamma (2 * n / α + 1) ≤ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ≤ C * Real.Gamma (2 * n / α + 1) ∧
      ∀ X : ℝ, 1 ≤ X →
        ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z ^ n‖ ^ 2 * Real.exp (-2 * (‖z‖ ^ α / 2)) ∂sigmaMeasure μ ≤
          C * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
  obtain ⟨Cd, _, hd, _, _⟩ := exists_massRadius_bounds_rpow hα hφ
  obtain ⟨M, hM0, hsmall, hcomp⟩ := inv_massRadius_sq_bounds hα hφ
  set w : ℂ → ℝ := fun z ↦ (massRadius μ z ^ 2)⁻¹ with hw
  have hwm : Measurable w := (hd.continuous_massRadius.measurable.pow_const 2).inv
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by positivity
  set C := max 1 (max (M * (1 + Real.exp 2) * (α / (2 * Real.pi)))
    ((M * Real.pi * Real.exp 2 + M * (2 * Real.pi / α))))
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, le_max_left _ _, fun n ↦ ?_⟩
  set s : ℝ := 2 * n / α with hs
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨hwh, hup⟩ := integrable_weight_mul_and_integral_le hα hwm hw0 hM0 hsmall
    (fun z hz ↦ (hcomp z hz).2) n
  rw [← hs] at hup
  have htail := fun (X : ℝ) (hX : 1 ≤ X) ↦
    setIntegral_compl_ball_weight_bounds hα hcomp hwh hX
  have hnorm : fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) =
      ∫ z, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) := by
    rw [fockNormSq, ← setIntegral_univ,
      setIntegral_sigmaMeasure_eq hwm hw0 hw MeasurableSet.univ, setIntegral_univ]
    simp_rw [norm_pow_sq_mul_exp_rpow]
  refine ⟨memFockSpace_pow_rpow hwm hw0 hw hwh, ?_, ?_, fun X hX ↦ ?_⟩
  · have h1 := (htail 1 le_rfl).2
    rw [Real.one_rpow, ← hs] at h1
    have h2 : ∫ z in (ball (0 : ℂ) 1)ᶜ, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) ≤
        ∫ z, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) :=
      setIntegral_le_integral hwh
        (Eventually.of_forall fun z ↦ mul_nonneg (hw0 z) (by positivity))
    have h3 := Gamma_le_integral_Ioi_one hs0
    have h4 : M * (1 + Real.exp 2) * (α / (2 * Real.pi)) ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [hnorm, inv_mul_le_iff₀ hC0]
    set J := ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u)
    have hJ : 0 ≤ J := (Real.exp_pos _).le.trans (exp_neg_two_le_integral hs0)
    calc Real.Gamma (s + 1) ≤ (1 + Real.exp 2) * J := h3
      _ = M * (1 + Real.exp 2) * (α / (2 * Real.pi)) * (M⁻¹ * (2 * Real.pi / α) * J) := by
          field_simp
      _ ≤ C * ∫ z, w z * (‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)) :=
          mul_le_mul h4 (h1.trans h2) (by positivity) hC0.le
  · rw [hnorm]
    have hΓ := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
    have h4 : M * Real.pi * Real.exp 2 + M * (2 * Real.pi / α) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine hup.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h4 hΓ.le))
    have h5 := mul_le_mul_of_nonneg_left (one_le_exp_two_mul_Gamma hs0)
      (show 0 ≤ M * Real.pi by positivity)
    rw [mul_one] at h5
    nlinarith
  · rw [setIntegral_sigmaMeasure_eq hwm hw0 hw measurableSet_ball.compl]
    simp_rw [norm_pow_sq_mul_exp_rpow]
    refine (htail X hX).1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      exact le_add_of_nonneg_left (by positivity)
    · refine setIntegral_nonneg measurableSet_Ioi fun u (hu : X ^ α < u) ↦ ?_
      have : 0 ≤ u := (Real.rpow_nonneg (by linarith) _).trans hu.le
      exact mul_nonneg (Real.rpow_nonneg this _) (Real.exp_pos _).le

/-- The integral of `‖w‖^{2n} e^{-‖w‖^α}` over a set is at most the norm of `wⁿ`. -/
theorem setIntegral_norm_pow_le_fockNormSq {n : ℕ}
    (hmon : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)) (S : Set ℂ) :
    ∫ w in S, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) ∂sigmaMeasure μ ≤
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := by
  have hint : Integrable (fun w : ℂ ↦ ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α))
      (sigmaMeasure μ) := by
    refine (integrable_fockInner hmon hmon).norm.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← norm_pow_sq_mul_exp_rpow, sq]
  have : fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) =
      ∫ w, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) ∂sigmaMeasure μ :=
    integral_congr_ae (Eventually.of_forall (norm_pow_sq_mul_exp_rpow n))
  rw [this]
  exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)

end RandomZeros
