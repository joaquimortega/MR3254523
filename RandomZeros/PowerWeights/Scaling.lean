/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs
public import MarcoMassanedaOrtega.Examples

/-!
# The weights `|z|^α / 2`: the measure, the radius and dilations

Appendix A of the paper. The measure of the weight `|z|^α / 2` is `α²/2 |z|^{α - 2} dm`. It is
homogeneous, so for `‖c‖ = L^{1/α}` the dilation `z ↦ c z` carries `L μ` to `μ` on discs,
`ρ_L(z) = L^{-1/α} ρ(c z)`, and the map preserves measure from `σ_L` to `σ`. With `L = 1` this is
the invariance under rotations.

## Implementation notes

SIMPLIFICATION: `ρ(z) ≃ (1 + |z|)^{1 - α/2}` comes from `isDoublingMeasure_of_rpow_comparable`
applied to the density `α²/2 |z|^{α - 2}` of `μ`.
-/

open MeasureTheory Metric Set Complex AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal

public section

namespace RandomZeros

variable {α : ℝ} {μ : Measure ℂ}

/-- The measure of the weight `|z|^α / 2` has density `α²/2 |z|^{α - 2}`. -/
theorem measure_eq_of_rpow (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    μ = volume.withDensity fun z ↦ ENNReal.ofReal (α ^ 2 / 2 * ‖z‖ ^ (α - 2)) := by
  have h := (isDoublingWeight_rpow hα).const_mul (c := 1 / 2) (by norm_num)
  have e : (fun z : ℂ ↦ 1 / 2 * ‖z‖ ^ α) = fun z ↦ ‖z‖ ^ α / 2 := by
    funext z; ring
  rw [e] at h
  rw [IsSubharmonicWeight.measure_unique isOpen_univ hφ.weight h.weight, densityMeasure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

/-- The measure of the weight `|z|^α / 2` is doubling, and `ρ(z) ≃ (1 + |z|)^{1 - α/2}`. -/
theorem exists_massRadius_bounds_rpow (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (Cd : ℝ≥0) (A : ℝ), IsDoublingMeasure μ Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (1 - α / 2) ≤ massRadius μ z ∧
        massRadius μ z ≤ A * (1 + ‖z‖) ^ (1 - α / 2) := by
  have hm : Measurable fun z : ℂ ↦ α ^ 2 / 2 * ‖z‖ ^ (α - 2) :=
    measurable_const.mul (continuous_norm.measurable.pow_const _)
  obtain ⟨Cd, A, hd, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (γ := α - 2)
    (c := α ^ 2 / 2) (C := α ^ 2 / 2) (by linarith) (by positivity) hm
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  rw [← measure_eq_of_rpow hα hφ] at hd hρ
  have e : -(α - 2) / 2 = 1 - α / 2 := by ring
  rw [e] at hρ
  exact ⟨Cd, A, hd, hA, hρ⟩

/-- Scaling by `1` does nothing. -/
theorem scaled_one (μ : Measure ℂ) : scaled 1 μ = μ := by
  rw [scaled, ENNReal.ofReal_one, one_smul]

/-- The preimage of a disc under `ζ ↦ c ζ` and the volume. -/
private theorem map_mul_volume {c : ℂ} (hc : c ≠ 0) :
    Measure.map (fun z : ℂ ↦ c * z) volume = ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ c) = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hpos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := LinearMap.mulLeft ℝ c) (by rw [hdet]; exact hpos.ne')
  rw [hdet, abs_of_pos (inv_pos.2 hpos)] at h
  exact h

/-- The change of variables `ζ ↦ c ζ` for lower Lebesgue integrals on `ℂ`. -/
private theorem lintegral_comp_mul {c : ℂ} (hc : c ≠ 0) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (c * z) = ENNReal.ofReal (‖c‖ ^ 2)⁻¹ * ∫⁻ z, F z := by
  rw [← lintegral_map hF (measurable_const_mul c), map_mul_volume hc, lintegral_smul_measure,
    smul_eq_mul]

/-- The homogeneity of `μ`: `L μ(D(z, s)) = μ(D(c z, ‖c‖ s))` if `‖c‖ = L^{1/α}`. -/
private theorem scaled_measure_ball (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (z : ℂ) (s : ℝ) :
    scaled L μ (ball z s) = μ (ball (c * z) (‖c‖ * s)) := by
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcpos
  have hcα : ‖c‖ ^ α = L := by
    rw [hc, ← Real.rpow_mul hL.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  set W : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (α ^ 2 / 2 * ‖z‖ ^ (α - 2)) with hW
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_norm.measurable.pow_const _))
  have hμ : ∀ (a : ℂ) (r : ℝ), μ (ball a r) = ∫⁻ ζ, (ball a r).indicator W ζ := by
    intro a r
    rw [lintegral_indicator measurableSet_ball, ← withDensity_apply _ measurableSet_ball, hW,
      ← measure_eq_of_rpow hα hφ]
  have hpt : ∀ ζ, (ball (c * z) (‖c‖ * s)).indicator W (c * ζ) =
      ENNReal.ofReal (‖c‖ ^ (α - 2)) * (ball z s).indicator W ζ := by
    intro ζ
    have hmem : c * ζ ∈ ball (c * z) (‖c‖ * s) ↔ ζ ∈ ball z s := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
        mul_lt_mul_iff_right₀ hcpos]
    by_cases h : ζ ∈ ball z s
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
      simp only [hW]
      rw [← ENNReal.ofReal_mul (by positivity), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring_nf
    · rw [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h, mul_zero]
  have h := lintegral_comp_mul hc0 (F := (ball (c * z) (‖c‖ * s)).indicator W)
    (hWm.indicator measurableSet_ball)
  simp_rw [hpt] at h
  rw [lintegral_const_mul _ (hWm.indicator measurableSet_ball), ← hμ, ← hμ] at h
  have h2 : ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖c‖ ^ (α - 2)) = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hcpos,
      ← hcα]
    congr 2
    push_cast
    ring
  have h3 : ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖c‖ ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [scaled, smul_apply, smul_eq_mul, ← h2, mul_assoc, h, ← mul_assoc, h3, one_mul]

/-- The radius of `L μ` is `ρ_L(z) = ‖c‖⁻¹ ρ(c z)` if `‖c‖ = L^{1/α}`. -/
theorem massRadius_scaled_mul (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (z : ℂ) :
    massRadius (scaled L μ) z = ‖c‖⁻¹ * massRadius μ (c * z) := by
  obtain ⟨Cd, _, hd, _, _⟩ := exists_massRadius_bounds_rpow hα hφ
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hL' : IsDoublingMeasure (scaled L μ) Cd :=
    hd.smul (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top
  have key : ∀ s, massRadius (scaled L μ) z ≤ s ↔ ‖c‖⁻¹ * massRadius μ (c * z) ≤ s := by
    intro s
    rw [← hL'.one_le_measure_ball_iff, scaled_measure_ball hα hφ hL hc,
      hd.one_le_measure_ball_iff, inv_mul_le_iff₀ hcpos]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- The radius is `ρ_L(z) = L^{-1/α} ρ(L^{1/α} z)`, and `ρ(z)` depends only on `|z|`. -/
theorem massRadius_scaled_rpow (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {L : ℝ} (hL : 0 < L) (z w : ℂ) (hw : ‖w‖ = L ^ α⁻¹ * ‖z‖) :
    massRadius (scaled L μ) z = L ^ (-α⁻¹) * massRadius μ w := by
  have hlam : 0 < L ^ α⁻¹ := Real.rpow_pos_of_pos hL _
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℂ, ‖c‖ = L ^ α⁻¹ ∧ c * z = w := by
    rcases eq_or_ne z 0 with hz | hz
    · have hw0 : w = 0 := by
        rw [hz, norm_zero, mul_zero] at hw
        exact norm_eq_zero.1 hw
      refine ⟨(L ^ α⁻¹ : ℝ), ?_, by rw [hz, mul_zero, hw0]⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
    · refine ⟨w / z, ?_, div_mul_cancel₀ _ hz⟩
      rw [norm_div, hw, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]
  rw [massRadius_scaled_mul hα hφ hL hc, hcz, hc, Real.rpow_neg hL.le]

/-- The dilation `z ↦ c z`, `‖c‖ = L^{1/α}`, maps `σ_L` to `σ`. -/
theorem measurePreserving_mul (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) :
    MeasurePreserving (fun z : ℂ ↦ c * z) (sigmaMeasure (scaled L μ)) (sigmaMeasure μ) := by
  obtain ⟨Cd, _, hd, _, _⟩ := exists_massRadius_bounds_rpow hα hφ
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcpos
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹
  have hwm : Measurable w :=
    (hd.continuous_massRadius.measurable.pow_const 2).inv.ennreal_ofReal
  have hwL : (fun z ↦ ENNReal.ofReal (massRadius (scaled L μ) z ^ 2)⁻¹) =
      fun z ↦ ENNReal.ofReal (‖c‖ ^ 2) * w (c * z) := by
    funext z
    rw [massRadius_scaled_mul hα hφ hL hc, ← ENNReal.ofReal_mul (by positivity), mul_pow,
      mul_inv, inv_pow, inv_inv]
  refine ⟨measurable_const_mul c, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  have hg' : Measurable fun z ↦ g (c * z) := hg.comp (measurable_const_mul c)
  rw [lintegral_map hg (measurable_const_mul c), sigmaMeasure, sigmaMeasure, hwL,
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable fun z ↦ ENNReal.ofReal (‖c‖ ^ 2) * w (c * z) by fun_prop) hg',
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹ from hwm) hg]
  simp only [Pi.mul_apply, mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun z ↦ w (c * z) * g (c * z)),
    lintegral_comp_mul hc0 (F := fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹ * g z)
      (hwm.mul hg), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

/-- The change of variables `z ↦ c z`, `‖c‖ = L^{1/α}`, in integrals against `σ_L`. -/
theorem integral_comp_dilation (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (g : ℂ → ℂ) :
    ∫ z, g (c * z) ∂sigmaMeasure (scaled L μ) = ∫ z, g z ∂sigmaMeasure μ := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ Real.rpow_pos_of_pos hL _)
  exact (measurePreserving_mul hα hφ hL hc).integral_comp
    (Homeomorph.mulLeft₀ c hc0).measurableEmbedding g

/-- The weight `L |z|^α / 2` is the weight `|z|^α / 2` dilated by `c`, `‖c‖ = L^{1/α}`. -/
theorem mul_rpow_weight_eq (hα : 0 < α) {L : ℝ} (hL : 0 < L) {c : ℂ} (hc : ‖c‖ = L ^ α⁻¹)
    (z : ℂ) : L * (‖z‖ ^ α / 2) = ‖c * z‖ ^ α / 2 := by
  rw [norm_mul, hc, Real.mul_rpow (Real.rpow_nonneg hL.le _) (norm_nonneg _),
    ← Real.rpow_mul hL.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, mul_div_assoc]

end RandomZeros
