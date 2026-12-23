/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals

/-!
# Logarithmic estimates for the local potential

Elementary inequalities for `log` and the "near part" estimate
`∫_N |log|w - η| - log|x - η|| dμ ≤ C μ(D(x, S))` for `N ⊆ D(x, S) ∩ D(w, S)`
(`lintegral_abs_log_sub_le_near`, from Lemma 5(a) centred and off-centre), used in the
boundedness and Hölder estimates of the local potential.  Adapted from MR2006561.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- `|log a - log b| ≤ log(2S/a) + log(2S/b)` for `0 < a, b < S`. -/
theorem abs_log_sub_log_le_log_add_log {a b S : ℝ} (ha : 0 < a) (hb : 0 < b) (haS : a < S)
    (hbS : b < S) :
    |Real.log a - Real.log b| ≤ Real.log (2 * S / a) + Real.log (2 * S / b) := by
  have hS : 0 < S := ha.trans haS
  rw [Real.log_div (by positivity) ha.ne', Real.log_div (by positivity) hb.ne']
  have h1 : Real.log a ≤ Real.log (2 * S) := Real.log_le_log ha (by linarith)
  have h2 : Real.log b ≤ Real.log (2 * S) := Real.log_le_log hb (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- `|log a - log b| ≤ 2|a - b|/b` when `2|a - b| ≤ b`. -/
theorem abs_log_sub_log_le_of_two_mul_le {a b t : ℝ} (hb : 0 < b) (hab : |a - b| ≤ t)
    (htb : 2 * t ≤ b) : |Real.log a - Real.log b| ≤ 2 * t / b := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hab
  rw [abs_le] at hab
  have ha0 : 0 < a := by linarith
  rw [abs_le]
  constructor
  · -- `log b - log a = log (b/a) ≤ b/a - 1 ≤ t/a ≤ 2t/b`
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha0)
    rw [Real.log_div hb.ne' ha0.ne'] at h
    have h2 : b / a - 1 ≤ 2 * t / b := by
      rw [div_sub_one ha0.ne', div_le_div_iff₀ ha0 hb]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
    rw [Real.log_div ha0.ne' hb.ne'] at h
    have h2 : a / b - 1 ≤ 2 * t / b := by
      rw [div_sub_one hb.ne']
      exact div_le_div_of_nonneg_right (by linarith) hb.le
    linarith

theorem measurable_ofReal_log_div_dist (S : ℝ) (w : ℂ) :
    Measurable fun η : ℂ ↦ ENNReal.ofReal (Real.log (2 * S / dist w η)) :=
  (Real.measurable_log.comp (measurable_const.div
    (continuous_const.dist continuous_id).measurable)).ennreal_ofReal

/-- **Near part of the potential estimates**: if `N ⊆ D(x, S) ∩ D(w, S)`, then
`∫_N |log|w - η| - log|x - η|| dμ ≤ C μ(D(x, S))`, `C = C(Cd)` (Lemma 5(a), centred and
off-centre). -/
theorem lintegral_abs_log_sub_le_near (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (x w : ℂ) (S : ℝ) (N : Set ℂ),
      0 < S → MeasurableSet N → N ⊆ ball x S → N ⊆ ball w S →
        ∫⁻ η in N, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
          ENNReal.ofReal C * μ (ball x S) := by
  obtain ⟨C₁, hC₁, h5a⟩ := lemma5a Cd
  obtain ⟨C₂, hC₂, h5b⟩ := lemma5a_offCenter Cd
  refine ⟨C₂ + C₁, by positivity, fun μ hμ x w S N hS hNm hNx hNw ↦ ?_⟩
  have hae : ∀ᵐ η ∂μ, η ≠ x ∧ η ≠ w := by
    have h1 : ∀ᵐ η ∂μ, η ≠ x := by
      rw [ae_iff]; simpa using hμ.measure_singleton x
    have h2 : ∀ᵐ η ∂μ, η ≠ w := by
      rw [ae_iff]; simpa using hμ.measure_singleton w
    exact h1.and h2
  calc ∫⁻ η in N, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ
      ≤ ∫⁻ η in N, (ENNReal.ofReal (Real.log (2 * S / dist w η)) +
          ENNReal.ofReal (Real.log (2 * S / dist x η))) ∂μ := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hNm]
        filter_upwards [hae] with η hη hηN
        have hx : 0 < ‖x - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hη.1.symm)
        have hw : 0 < ‖w - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hη.2.symm)
        have hxS : ‖x - η‖ < S := by
          have := hNx hηN; rw [mem_ball, dist_comm, dist_eq_norm] at this; exact this
        have hwS : ‖w - η‖ < S := by
          have := hNw hηN; rw [mem_ball, dist_comm, dist_eq_norm] at this; exact this
        have h := abs_log_sub_log_le_log_add_log hw hx hwS hxS
        rw [dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_add]
        · exact ENNReal.ofReal_le_ofReal h
        · exact Real.log_nonneg ((one_le_div hw).2 (by linarith))
        · exact Real.log_nonneg ((one_le_div hx).2 (by linarith))
    _ ≤ ∫⁻ η in ball x S, (ENNReal.ofReal (Real.log (2 * S / dist w η)) +
          ENNReal.ofReal (Real.log (2 * S / dist x η))) ∂μ := lintegral_mono_set hNx
    _ = ∫⁻ η in ball x S, ENNReal.ofReal (Real.log (2 * S / dist w η)) ∂μ +
          ∫⁻ η in ball x S, ENNReal.ofReal (Real.log (2 * S / dist x η)) ∂μ :=
        lintegral_add_left (measurable_ofReal_log_div_dist S w) _
    _ ≤ ENNReal.ofReal C₂ * μ (ball x S) + ENNReal.ofReal C₁ * μ (ball x S) :=
        add_le_add (h5b μ hμ x w S) (h5a μ hμ x S hS)
    _ = ENNReal.ofReal (C₂ + C₁) * μ (ball x S) := by
        rw [← add_mul, ENNReal.ofReal_add hC₂.le hC₁.le]


theorem integrableOn_log_norm_sub_ball {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (w z : ℂ) (R : ℝ) : IntegrableOn (fun η ↦ Real.log ‖w - η‖) (ball z R) μ :=
  ((hμ.locallyIntegrable_log_norm_sub w).integrableOn_isCompact
    (isCompact_closedBall z R)).mono_set ball_subset_closedBall


/-! ## The measure `σ` -/

/-- The density of `σ` is measurable (for every measure, `ρ` is continuous). -/
theorem measurable_sigmaDensity (μ : Measure ℂ) :
    Measurable fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) :=
  ENNReal.measurable_ofReal.comp ((continuous_massRadius_any μ).pow 2).measurable.inv

/-- `σ` charges every nonempty open set (doubling `μ`). -/
theorem IsDoublingMeasure.isOpenPosMeasure_sigma {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) : (sigmaMeasure μ).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 ↦ ?_⟩
  unfold sigmaMeasure at h0
  rw [withDensity_apply_eq_zero (measurable_sigmaDensity μ)] at h0
  have hset : {x | ENNReal.ofReal ((massRadius μ x ^ 2)⁻¹) ≠ 0} ∩ U = U := by
    refine inter_eq_right.2 fun x _ ↦ ?_
    have := hμ.massRadius_pos x
    simp only [mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [hset] at h0
  exact (hU.measure_ne_zero volume hne) h0

/-- On `D^t(z)`, `ρ ≤ (1 + t) ρ(z)` (1-Lipschitz), hence `σ ≥ ((1 + t)ρ(z))⁻² dm` there. -/
theorem ofReal_mul_volume_le_sigmaMeasure {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) {t : ℝ} {B : Set ℂ}
    (hB : B ⊆ ball z (t * massRadius μ z)) (hBm : MeasurableSet B) :
    ENNReal.ofReal ((((1 + t) * massRadius μ z) ^ 2)⁻¹) * volume B ≤ sigmaMeasure μ B := by
  rw [sigmaMeasure, withDensity_apply _ hBm, ← setLIntegral_const]
  refine setLIntegral_mono (measurable_sigmaDensity μ) fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
  have hρw := hμ.massRadius_pos w
  have hle : massRadius μ w ≤ (1 + t) * massRadius μ z := by
    have h1 := massRadius_le_add_dist μ w z
    have h2 : dist w z < t * massRadius μ z := hB hw
    linarith
  gcongr

end MMO
