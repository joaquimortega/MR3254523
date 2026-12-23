/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of functions measurable for a sub-σ-algebra

If `g(·, s)` is measurable for a sub-σ-algebra `𝒢` for every `s`, and `g` is integrable
for the product measure, then `ω ↦ ∫ g(ω, s) dν(s)` agrees almost surely with a function measurable
for `𝒢`: it has the same integral as its conditional expectation on every measurable set.
-/

open MeasureTheory

public section

namespace RandomZeros

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]

/-- A function measurable for a sub-σ-algebra `𝒢` can be tested against the conditional
expectation of a bounded weight instead of the weight itself. -/
private lemma integral_mul_condExp_of_stronglyMeasurable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {f w : Ω → ℝ}
    (hf : StronglyMeasurable[𝒢] f) (hfi : Integrable f P) (hwm : AEStronglyMeasurable w P)
    (hwb : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1) : ∫ ω, f ω * (P[w | 𝒢]) ω ∂P = ∫ ω, f ω * w ω ∂P := by
  have hwi : Integrable w P := Integrable.of_bound hwm 1 hwb
  have hfw : Integrable (f * w) P := hfi.mul_bdd hwm hwb
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hf hfw hwi
  exact (integral_congr_ae h).symm.trans (integral_condExp h𝒢)

/-- An integral `∫ g(·, s) dν(s)` of functions measurable for a σ-algebra `𝒢` is almost surely
measurable for `𝒢`, without joint measurability with respect to `𝒢`. -/
theorem integral_ae_eq_condExp {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → T → ℝ}
    (hgi : Integrable (Function.uncurry g) (P.prod ν))
    (hg𝒢 : ∀ s, Measurable[𝒢] fun ω ↦ g ω s) :
    (fun ω ↦ ∫ s, g ω s ∂ν) =ᵐ[P] P[fun ω ↦ ∫ s, g ω s ∂ν | 𝒢] := by
  set Y : Ω → ℝ := fun ω ↦ ∫ s, g ω s ∂ν
  have hYi : Integrable Y P := hgi.integral_prod_left
  set Z := P[Y | 𝒢]
  have hZm : StronglyMeasurable[𝒢] Z := stronglyMeasurable_condExp
  have hZi : Integrable Z P := integrable_condExp
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hYi hZi fun A hA _ ↦ ?_
  set w : Ω → ℝ := A.indicator fun _ ↦ 1 with hw
  have hwm : AEStronglyMeasurable w P :=
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
  have hwb : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 :=
    ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp)
  have hmul : ∀ f : Ω → ℝ, ∫ ω in A, f ω ∂P = ∫ ω, f ω * w ω ∂P := fun f ↦ by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h : ω ∈ A <;> simp [hw, h]
  set W := P[w | 𝒢]
  have hWm : AEStronglyMeasurable W P :=
    (stronglyMeasurable_condExp.mono h𝒢).aestronglyMeasurable
  have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hwb
  have hswap : Integrable (Function.uncurry fun ω s ↦ g ω s * W ω) (P.prod ν) :=
    hgi.mul_bdd (c := 1) hWm.comp_fst (Measure.quasiMeasurePreserving_fst.ae hWb)
  have hswap' : Integrable (Function.uncurry fun ω s ↦ g ω s * w ω) (P.prod ν) :=
    hgi.mul_bdd (c := 1) hwm.comp_fst (Measure.quasiMeasurePreserving_fst.ae hwb)
  have key : ∫ ω, Y ω * W ω ∂P = ∫ ω, Y ω * w ω ∂P := by
    simp only [Y, ← integral_mul_const]
    rw [integral_integral_swap hswap, integral_integral_swap hswap']
    refine integral_congr_ae ?_
    filter_upwards [hgi.prod_left_ae] with s hs
    exact integral_mul_condExp_of_stronglyMeasurable h𝒢 (hg𝒢 s).stronglyMeasurable hs hwm hwb
  have hYW : ∫ ω, Y ω * W ω ∂P = ∫ ω, Z ω * W ω ∂P := by
    have hWm' : StronglyMeasurable[𝒢] W := stronglyMeasurable_condExp
    have hWY : Integrable (W * Y) P := hYi.bdd_mul hWm hWb
    have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hWm' hWY hYi
    have e := (integral_condExp h𝒢).symm.trans (integral_congr_ae h)
    simpa only [Pi.mul_apply, mul_comm] using e
  rw [hmul, hmul, ← key, hYW,
    integral_mul_condExp_of_stronglyMeasurable h𝒢 hZm hZi hwm hwb]

end RandomZeros
