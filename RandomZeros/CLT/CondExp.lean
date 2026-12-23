/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Integrals of functions measurable for a sub-σ-algebra
-/

open MeasureTheory
open scoped ENNReal NNReal

public section

namespace RandomZeros

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]

/-- The proof of `integral_ae_eq_condExp`. -/
theorem ae_eq_condExp_integral {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → T → ℝ}
    (hg : Measurable (Function.uncurry g)) (hgi : Integrable (Function.uncurry g) (P.prod ν))
    (hg𝒢 : ∀ s, Measurable[𝒢] fun ω ↦ g ω s) :
    (fun ω ↦ ∫ s, g ω s ∂ν) =ᵐ[P] P[fun ω ↦ ∫ s, g ω s ∂ν | 𝒢] := by
  set Y : Ω → ℝ := fun ω ↦ ∫ s, g ω s ∂ν
  have hYi : Integrable Y P := hgi.integral_prod_left
  have hYm : Measurable Y := hg.stronglyMeasurable.integral_prod_right'.measurable
  set Z := P[Y | 𝒢] with hZ
  have hZm : StronglyMeasurable[𝒢] Z := stronglyMeasurable_condExp
  have hZm' : Measurable Z := (hZm.mono h𝒢).measurable
  have hZi : Integrable Z P := integrable_condExp
  set W : Ω → ℝ := fun ω ↦ if 0 ≤ Y ω - Z ω then 1 else -1 with hW
  have hWm : Measurable W := Measurable.ite (measurableSet_le measurable_const (hYm.sub hZm'))
    measurable_const measurable_const
  have hWb : ∀ ω, ‖W ω‖ ≤ 1 := fun ω ↦ by
    simp only [hW]
    split_ifs <;> simp
  have hWi : Integrable W P := Integrable.of_bound hWm.aestronglyMeasurable 1 (ae_of_all _ hWb)
  set W' := P[W | 𝒢] with hW'
  have hW'm : StronglyMeasurable[𝒢] W' := stronglyMeasurable_condExp
  have hW'b : ∀ᵐ ω ∂P, ‖W' ω‖ ≤ 1 := by
    exact ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hWb)
  set V : Ω → ℝ := W - W' with hV
  have hVm : AEStronglyMeasurable V P :=
    hWi.aestronglyMeasurable.sub (hW'm.mono h𝒢).aestronglyMeasurable
  have hVb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ 2 := by
    filter_upwards [hW'b] with ω h
    refine (norm_sub_le _ _).trans ?_
    linarith [hWb ω]
  have hVi : Integrable V P := Integrable.of_bound hVm 2 hVb
  have hVc : P[V | 𝒢] =ᵐ[P] 0 := by
    have h1 := condExp_sub (μ := P) hWi (integrable_condExp (μ := P) (m := 𝒢) (f := W)) 𝒢
    have h2 : P[W' | 𝒢] = W' :=
      condExp_of_stronglyMeasurable h𝒢 hW'm integrable_condExp
    refine h1.trans (ae_of_all _ fun ω ↦ ?_)
    rw [h2]
    simp [hW']
  -- `V` is orthogonal to the integrable `𝒢`-measurable functions
  have horth : ∀ f : Ω → ℝ, StronglyMeasurable[𝒢] f → Integrable f P →
      ∫ ω, f ω * V ω ∂P = 0 := by
    intro f hf hfi
    have hfV : Integrable (f * V) P := hfi.mul_bdd hVm hVb
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hf hfV hVi
    have h2 : P[f * V | 𝒢] =ᵐ[P] 0 := by
      filter_upwards [h1, hVc] with ω h h'
      rw [h]
      simp [h']
    have h3 := integral_condExp (μ := P) (m := 𝒢) (f := f * V) h𝒢
    rw [integral_congr_ae h2] at h3
    simpa using h3.symm
  have hgV : Integrable (Function.uncurry fun ω s ↦ g ω s * V ω) (P.prod ν) := by
    refine hgi.mul_bdd (c := 2) (hVm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst) ?_
    exact Measure.quasiMeasurePreserving_fst.ae hVb
  have hYV : ∫ ω, Y ω * V ω ∂P = 0 := by
    have h1 : ∫ ω, Y ω * V ω ∂P = ∫ ω, ∫ s, g ω s * V ω ∂ν ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact (integral_mul_const (V ω) (g ω)).symm
    rw [h1, integral_integral_swap hgV]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgi.prod_left_ae] with s hs
    exact horth _ (hg𝒢 s).stronglyMeasurable hs
  have hZV : ∫ ω, Z ω * V ω ∂P = 0 := horth Z hZm hZi
  have hDi : Integrable (Y - Z) P := hYi.sub hZi
  have hDW' : ∫ ω, (Y - Z) ω * W' ω ∂P = 0 := by
    have hfi : Integrable (W' * (Y - Z)) P :=
      hDi.bdd_mul (hW'm.mono h𝒢).aestronglyMeasurable hW'b
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hW'm hfi hDi
    have h2 : P[Y - Z | 𝒢] =ᵐ[P] 0 := by
      have h := condExp_sub (μ := P) hYi hZi 𝒢
      have h' : P[Z | 𝒢] = Z := condExp_of_stronglyMeasurable h𝒢 hZm hZi
      refine h.trans (ae_of_all _ fun ω ↦ ?_)
      rw [h', ← hZ]
      simp
    have h3 : P[W' * (Y - Z) | 𝒢] =ᵐ[P] 0 := by
      filter_upwards [h1, h2] with ω h h'
      rw [h]
      simp [h']
    have h4 := integral_condExp (μ := P) (m := 𝒢) (f := W' * (Y - Z)) h𝒢
    rw [integral_congr_ae h3] at h4
    simp only [Pi.zero_apply, integral_zero, Pi.mul_apply] at h4
    rw [h4]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
  have habs : ∫ ω, |Y ω - Z ω| ∂P = 0 := by
    have e : ∀ ω, |Y ω - Z ω| = (Y ω * V ω - Z ω * V ω) + (Y - Z) ω * W' ω := by
      intro ω
      have h1 : |Y ω - Z ω| = (Y ω - Z ω) * W ω := by
        simp only [hW]
        split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.1 h)]
          ring
      rw [h1]
      simp only [hV, Pi.sub_apply]
      ring
    simp_rw [e]
    have i1 : Integrable (fun ω ↦ Y ω * V ω) P := hYi.mul_bdd hVm hVb
    have i2 : Integrable (fun ω ↦ Z ω * V ω) P := hZi.mul_bdd hVm hVb
    have i3 : Integrable (fun ω ↦ (Y - Z) ω * W' ω) P :=
      hDi.mul_bdd (hW'm.mono h𝒢).aestronglyMeasurable hW'b
    have i12 : Integrable (fun ω ↦ Y ω * V ω - Z ω * V ω) P := i1.sub i2
    rw [integral_add i12 i3, integral_sub i1 i2, hYV, hZV, hDW']
    ring
  have h := (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg (Y ω - Z ω)) hDi.abs).1 habs
  filter_upwards [h] with ω hω
  exact sub_eq_zero.1 (abs_eq_zero.1 hω)

end RandomZeros
