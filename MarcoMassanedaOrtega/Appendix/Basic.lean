/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Regularization
public import MarcoMassanedaOrtega.Appendix.Tools
public import AnalysisToolkit.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Appendix: definitions and tools

The cut-off, the function `F(z) = (z - η) 𝒳(|z - η|²/ρ(η)²) e^{H(z)}`, the pointwise Laplacian of a
smooth regular weight and the singular weight used in Hörmander's theorem.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- The cut-off `𝒳` of the Appendix: smooth, `= 1` on `(-∞, 1]` and `= 0` on `[2, ∞)`. -/
def appendixCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

/-- The function `F(z) = (z - η) 𝒳(|z - η|²/ρ(η)²) e^{H(z)}` of the Appendix (p. 911), where `H`
is holomorphic near `D̄(η, √2 ρ(η))` (Lemma 13).  Outside `D(η, √2 ρ(η))` it vanishes, whatever `H`
is there. -/
def appendixF (μ : Measure ℂ) (H : ℂ → ℂ) (η z : ℂ) : ℂ :=
  (z - η) * (appendixCutoff (‖z - η‖ ^ 2 / massRadius μ η ^ 2) : ℂ) * Complex.exp (H z)

/-! ## The function `F` -/

section F

variable {μ : Measure ℂ} {H : ℂ → ℂ} {η : ℂ}

theorem appendixF_eq_zero (hρ : 0 < massRadius μ η) {z : ℂ}
    (hz : 2 * massRadius μ η ^ 2 ≤ ‖z - η‖ ^ 2) : appendixF μ H η z = 0 := by
  have h : 2 ≤ ‖z - η‖ ^ 2 / massRadius μ η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hz
  simp only [appendixF, appendixCutoff, smoothTransition_two_sub_eq_zero h, Complex.ofReal_zero,
    mul_zero, zero_mul]

theorem contDiff_appendixF (hρ : 0 < massRadius μ η)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius μ η))) :
    ContDiff ℝ (⊤ : ℕ∞) (appendixF μ H η) := by
  set ρ := massRadius μ η
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball η (2 * ρ)
  · have hHc : ContDiffOn ℝ (⊤ : ℕ∞) H (ball η (2 * ρ)) :=
      (hH.contDiffOn isOpen_ball).restrict_scalars ℝ
    have hHz : ContDiffAt ℝ (⊤ : ℕ∞) H z := hHc.contDiffAt (isOpen_ball.mem_nhds hz)
    have hcut : ContDiff ℝ (⊤ : ℕ∞)
        (fun w : ℂ ↦ ((appendixCutoff (‖w - η‖ ^ 2 / ρ ^ 2) : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_smoothTransition_two_sub.comp
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _))
    exact ((contDiffAt_id.sub contDiffAt_const).mul hcut.contDiffAt).mul
      (Complex.contDiff_exp.contDiffAt.comp z hHz)
  · have hopen : IsOpen {w : ℂ | 2 * ρ ^ 2 < ‖w - η‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hzmem : 2 * ρ ^ 2 < ‖z - η‖ ^ 2 := by
      rw [mem_ball, dist_eq_norm, not_lt] at hz
      nlinarith
    have h : appendixF μ H η =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hzmem] with w hw
      exact appendixF_eq_zero hρ (le_of_lt hw)
    exact contDiffAt_const.congr_of_eventuallyEq h

/-- On `D(η, ρ(η))`, `F(z) = (z - η) e^{H(z)}`. -/
theorem appendixF_eq_of_mem_ball {z : ℂ} (hz : z ∈ ball η (massRadius μ η)) :
    appendixF μ H η z = (z - η) * Complex.exp (H z) := by
  have hρ : 0 < massRadius μ η := dist_nonneg.trans_lt (mem_ball.1 hz)
  have h : ‖z - η‖ ^ 2 / massRadius μ η ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    rw [mem_ball, dist_eq_norm] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  simp only [appendixF, appendixCutoff, smoothTransition_two_sub_eq_one h, Complex.ofReal_one,
    mul_one]

theorem appendixF_self : appendixF μ H η η = 0 := by
  simp [appendixF]

theorem hasDerivAt_appendixF_self (hρ : 0 < massRadius μ η)
    (hH : DifferentiableOn ℂ H (ball η (2 * massRadius μ η))) (hH0 : H η = 0) :
    HasDerivAt (appendixF μ H η) 1 η := by
  have hHη : DifferentiableAt ℂ H η :=
    hH.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
  have h1 := ((hasDerivAt_id' η).sub_const η).mul hHη.hasDerivAt.cexp
  simp only [sub_self, zero_mul, add_zero, one_mul, hH0, Complex.exp_zero] at h1
  have h2 : appendixF μ H η =ᶠ[𝓝 η] fun w ↦ (w - η) * Complex.exp (H w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
    exact appendixF_eq_of_mem_ball hw
  exact h1.congr_of_eventuallyEq h2

/-- `|F(z)| ≤ √2 ρ(η) e^{Re H(z)}` where `F(z) ≠ 0`. -/
theorem norm_appendixF_le (hρ : 0 < massRadius μ η) (z : ℂ) :
    ‖appendixF μ H η z‖ ≤ Real.sqrt 2 * massRadius μ η * Real.exp (H z).re := by
  set ρ := massRadius μ η
  have he := Real.exp_pos (H z).re
  by_cases hz : 2 * ρ ^ 2 ≤ ‖z - η‖ ^ 2
  · rw [appendixF_eq_zero hρ hz, norm_zero]
    positivity
  · rw [not_le] at hz
    have hn : ‖z - η‖ ≤ Real.sqrt 2 * ρ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hz.le
    have hc0 := Real.smoothTransition.nonneg (2 - ‖z - η‖ ^ 2 / ρ ^ 2)
    have hc1 := Real.smoothTransition.le_one (2 - ‖z - η‖ ^ 2 / ρ ^ 2)
    rw [appendixF, appendixCutoff, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hc1).trans hn) he.le

/-- `∂̄F` is supported in the annulus `ρ(η) ≤ |z - η| ≤ √2 ρ(η)` and `|∂̄F| ≤ C₁ e^{Re H}`. -/
theorem dbar_appendixF : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (μ : Measure ℂ) (H : ℂ → ℂ) (η : ℂ),
    0 < massRadius μ η → DifferentiableOn ℂ H (ball η (2 * massRadius μ η)) → ∀ z,
      (dbar (appendixF μ H η) z ≠ 0 →
        massRadius μ η ≤ ‖z - η‖ ∧ ‖z - η‖ ^ 2 ≤ 2 * massRadius μ η ^ 2) ∧
      ‖dbar (appendixF μ H η) z‖ ≤ C₁ * Real.exp (H z).re := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_mul_deriv_smoothTransition_two_sub
  have hcut : appendixCutoff = fun t : ℝ ↦ Real.smoothTransition (2 - t) := rfl
  refine ⟨B + 1, by linarith, fun μ H η hρ hH z ↦ ?_⟩
  set ρ := massRadius μ η
  have he := Real.exp_pos (H z).re
  by_cases hz : z ∈ ball η (2 * ρ)
  · have hHz : DifferentiableAt ℂ H z := hH.differentiableAt (isOpen_ball.mem_nhds hz)
    set t := ‖z - η‖ ^ 2 / ρ ^ 2 with htdef
    set G : ℝ → ℝ := fun s ↦ appendixCutoff (s / ρ ^ 2)
    have hGd : ∀ s, HasDerivAt G (deriv appendixCutoff (s / ρ ^ 2) * (1 / ρ ^ 2)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ ^ 2) (1 / ρ ^ 2) s := (hasDerivAt_id' s).div_const _
      have h2 : DifferentiableAt ℝ appendixCutoff (s / ρ ^ 2) := by
        rw [hcut]
        exact (contDiff_smoothTransition_two_sub (n := 1)).differentiable one_ne_zero _
      have h3 : HasDerivAt (appendixCutoff ∘ fun s : ℝ ↦ s / ρ ^ 2)
          (deriv appendixCutoff (s / ρ ^ 2) * (1 / ρ ^ 2)) s := HasDerivAt.comp s h2.hasDerivAt h1
      exact h3
    have hF : appendixF μ H η = fun w ↦ (w - η) * ((G (‖w - η‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (H w) := rfl
    have hd : dbar (appendixF μ H η) z =
        (z - η) ^ 2 * ((deriv appendixCutoff t * (1 / ρ ^ 2) : ℝ) : ℂ) * Complex.exp (H z) := by
      rw [hF, dbar_sub_mul_comp_normSq_mul_cexp (hGd _).differentiableAt hHz, (hGd _).deriv]
    have hnorm : ‖dbar (appendixF μ H η) z‖ =
        |t * deriv appendixCutoff t| * Real.exp (H z).re := by
      have ht0 : 0 ≤ t := by positivity
      rw [hd, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ ^ 2)]
      simp only [htdef]
      ring
    refine ⟨fun hne ↦ ?_, ?_⟩
    · have hd0 : deriv appendixCutoff t ≠ 0 := by
        intro h0
        apply hne
        rw [hd, h0]
        simp
      have ht1 : 1 ≤ t ∧ t ≤ 2 := by
        by_contra hc
        apply hd0
        rw [hcut]
        apply deriv_smoothTransition_two_sub_eq_zero
        rw [not_and_or, not_le, not_le] at hc
        exact hc
      have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
      rw [htdef, le_div_iff₀ hρ2, one_mul, div_le_iff₀ hρ2] at ht1
      refine ⟨?_, ht1.2⟩
      exact (pow_le_pow_iff_left₀ hρ.le (norm_nonneg _) two_ne_zero).1 ht1.1
    · rw [hnorm]
      exact mul_le_mul_of_nonneg_right ((hB t).trans (by linarith)) he.le
  · have hopen : IsOpen {w : ℂ | 2 * ρ ^ 2 < ‖w - η‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hzmem : 2 * ρ ^ 2 < ‖z - η‖ ^ 2 := by
      rw [mem_ball, dist_eq_norm, not_lt] at hz
      nlinarith
    have h : appendixF μ H η =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hzmem] with w hw
      exact appendixF_eq_zero hρ (le_of_lt hw)
    have hd : dbar (appendixF μ H η) z = 0 := by
      rw [dbar_congr h]
      exact dbar_eq_zero_of_differentiableAt (differentiableAt_const _)
    refine ⟨fun hne ↦ absurd hd hne, ?_⟩
    rw [hd, norm_zero]
    positivity

end F

/-! ## The pointwise Laplacian of a smooth regular weight -/

theorem laplacian_eq_of_isRegularWeight {φ w : ℂ → ℝ} {Cd : ℝ≥0} {K : ℝ}
    (hφ : IsRegularWeight φ w Cd K) (h2 : ContDiff ℝ 2 φ) (z : ℂ) :
    Laplacian.laplacian φ z = w z := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ le_trans (by positivity) (hφ.le_density z)
  have hΔc : Continuous (Laplacian.laplacian φ) := h2.continuous_laplacian
  have hwc : Continuous w := hφ.continuous
  have hae : ∀ᵐ x ∂(volume : Measure ℂ), Laplacian.laplacian φ x - w x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hΔc.sub hwc).locallyIntegrable ?_
    intro χ hχ hc
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_cast)
    have hlap := hφ.doublingWeight.weight.integral_mul_laplacian χ hχ hc (subset_univ _)
    have hIP := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) isOpen_univ
      h2.contDiffOn hχ2 hc
      (subset_univ _)
    rw [integral_densityMeasure hwc.measurable hw0, hIP] at hlap
    have hi1 : Integrable (fun x ↦ χ x * Laplacian.laplacian φ x) :=
      (hχ.continuous.mul hΔc).integrable_of_hasCompactSupport hc.mul_right
    have hi2 : Integrable (fun x ↦ χ x * w x) :=
      (hχ.continuous.mul hwc).integrable_of_hasCompactSupport hc.mul_right
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hi1 hi2, ← hlap, sub_eq_zero]
    congr 1
    funext x
    ring
  have heq : Laplacian.laplacian φ = w :=
    (Continuous.ae_eq_iff_eq volume hΔc hwc).1 (hae.mono fun x hx ↦ sub_eq_zero.1 hx)
  exact congr_fun heq z

/-! ## The singular weight -/

/-- `Ψ(z) = 2φ(z) + 4 log s − (2 + N) log(1 + s²)`, `s = |z − η|/(R ρη)`: the weight `e^{−Ψ}` of
Hörmander's theorem (`e^{−Ψ}` is the paper's `e^{−2ψ}`). -/
def appendixWeight (φ : ℂ → ℝ) (ρη R N : ℝ) (η z : ℂ) : ℝ :=
  2 * φ z + 4 * Real.log (‖z - η‖ / (R * ρη)) -
    (2 + N) * Real.log (1 + (‖z - η‖ / (R * ρη)) ^ 2)

theorem contDiffOn_appendixWeight {φ : ℂ → ℝ} (h2 : ContDiff ℝ 2 φ) {ρη R : ℝ} (hρ : 0 < ρη)
    (hR : 0 < R) (N : ℝ) (η : ℂ) : ContDiffOn ℝ 2 (appendixWeight φ ρη R N η) {η}ᶜ := by
  intro z hz
  have hc : R * ρη ≠ 0 := (mul_pos hR hρ).ne'
  exact (((contDiffAt_const.mul h2.contDiffAt).add
    (contDiffAt_const.mul (contDiffAt_log_norm_sub_div (mem_compl_singleton_iff.1 hz) hc))).sub
    (contDiffAt_const.mul (contDiff_log_one_add_sq_norm_sub_div η _).contDiffAt)).contDiffWithinAt

/-- `∂∂̄Ψ = ½Δφ − (2+N)/((Rρη)²(1+s²)²)` off `η` (`∂∂̄ = ¼Δ`). -/
theorem lap_appendixWeight {φ : ℂ → ℝ} (h2 : ContDiff ℝ 2 φ) {ρη R : ℝ} (hρ : 0 < ρη) (hR : 0 < R)
    (N : ℝ) {η z : ℂ} (hz : z ≠ η) :
    ddbar (appendixWeight φ ρη R N η) z = Laplacian.laplacian φ z / 2 -
      (2 + N) / ((R * ρη) ^ 2 * (1 + (‖z - η‖ / (R * ρη)) ^ 2) ^ 2) := by
  have hc : R * ρη ≠ 0 := (mul_pos hR hρ).ne'
  have e : appendixWeight φ ρη R N η = fun w ↦
      (2 * φ w + 4 * Real.log (‖w - η‖ / (R * ρη))) +
        -(2 + N) * Real.log (1 + (‖w - η‖ / (R * ρη)) ^ 2) := by
    funext w
    simp only [appendixWeight]
    ring
  have hA : ContDiffAt ℝ 2 (fun w ↦ 2 * φ w) z := contDiffAt_const.mul h2.contDiffAt
  have hL1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖w - η‖ / (R * ρη))) z :=
    contDiffAt_log_norm_sub_div hz hc
  have hL2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + (‖w - η‖ / (R * ρη)) ^ 2)) z :=
    (contDiff_log_one_add_sq_norm_sub_div η _).contDiffAt
  rw [e, ddbar_add (hA.add (contDiffAt_const.mul hL1)) (contDiffAt_const.mul hL2),
    ddbar_add hA (contDiffAt_const.mul hL1), ddbar_const_mul,
    ddbar_const_mul, ddbar_const_mul, lap_log_norm_sub_div hz hc,
    lap_log_one_add_sq_norm_sub_div hc,
    show ddbar φ z = Laplacian.laplacian φ z / 4 by rw [laplacian_eq_four_mul_ddbar]; ring]
  ring

/-- The choice of `R`: for a regular weight, `w/4 ≤ ∂∂̄Ψ` off `η` once `R` is large. -/
theorem exists_R_appendixWeight (Cd : ℝ≥0) (K N : ℝ) (hN : 0 ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ η z : ℂ, z ≠ η →
        w z / 4 ≤ ddbar (appendixWeight φ (massRadius (densityMeasure w) η) R N η) z := by
  obtain ⟨A, δ, γ, hA, hδ, hδ1, -, hcomp⟩ := massRadius_comparison Cd
  set X : ℝ := 16 * K * (2 + N) * A ^ 2
  refine ⟨max 1 (X ^ (2 * δ)⁻¹), le_max_left _ _, fun φ w hφ h2 η z hz ↦ ?_⟩
  set R := max 1 (X ^ (2 * δ)⁻¹)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hφ.one_le
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ R ^ (2 * δ) :=
    calc X = (X ^ (2 * δ)⁻¹) ^ (2 * δ) := (Real.rpow_inv_rpow hX0 (by positivity)).symm
      _ ≤ R ^ (2 * δ) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
  set μ := densityMeasure w
  have hμ : IsDoublingMeasure μ Cd := hφ.doublingWeight.isDoublingMeasure hφ.doublingWith
  set ρ := massRadius μ η with hρdef
  have hρ : 0 < ρ := hμ.massRadius_pos η
  have hr : 0 < massRadius μ z := hμ.massRadius_pos z
  rw [lap_appendixWeight h2 hρ hR0 N hz, laplacian_eq_of_isRegularWeight hφ h2 z]
  set s := ‖z - η‖ / (R * ρ) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hq : qdist μ η z = R * s := by
    rw [qdist, hsdef, dist_comm, dist_eq_norm, ← hρdef]
    field_simp
  have hcmp := (hcomp μ hμ η z).1
  rw [hq] at hcmp
  have key := four_mul_sq_le_of_le_rpow (by linarith) hδ hδ1 hK0 hN hR1 hρ hr.le hs0 hcmp hX
  have hwz := hφ.le_density z
  have hQ : 0 < (R * ρ) ^ 2 * (1 + s ^ 2) ^ 2 := by positivity
  have h1 : (2 + N) / ((R * ρ) ^ 2 * (1 + s ^ 2) ^ 2) ≤ K⁻¹ / massRadius μ z ^ 2 / 4 := by
    have e : K⁻¹ / massRadius μ z ^ 2 / 4 = 1 / (4 * K * massRadius μ z ^ 2) := by
      field_simp
    rw [e, div_le_div_iff₀ hQ (by positivity)]
    calc (2 + N) * (4 * K * massRadius μ z ^ 2) = 4 * K * (2 + N) * massRadius μ z ^ 2 := by ring
      _ ≤ R ^ 2 * ρ ^ 2 * (1 + s ^ 2) ^ 2 := key
      _ = 1 * ((R * ρ) ^ 2 * (1 + s ^ 2) ^ 2) := by ring
  linarith

end MMO
