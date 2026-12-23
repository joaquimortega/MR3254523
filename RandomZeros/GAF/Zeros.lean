/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Law

/-!
# The zeros of an entire function and of a Gaussian analytic function

The formula `∫ ψ dn = (2π)⁻¹ ∫ Δψ log |f| dm` for the counting measure of the zeros, and its
consequences for the linear statistics of a Gaussian analytic function.  Almost surely the zeros
are simple.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

section Deterministic

variable {f : ℂ → ℂ}

/-- The zeros in a compact set are finitely many, with multiplicity. -/
theorem zeroMeasure_lt_top (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : zeroMeasure f S < ∞ := by
  sorry

/-- For a measurable set `U`, `f` has no zeros in `U` if and only if its counting measure vanishes
on `U`. -/
theorem zeroMeasure_eq_zero_iff (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {U : Set ℂ}
    (hU : MeasurableSet U) : zeroMeasure f U = 0 ↔ ∀ z ∈ U, f z ≠ 0 := by
  sorry

theorem locallyIntegrable_log_norm (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    LocallyIntegrable (fun z ↦ Real.log ‖f z‖) := by
  sorry

/-- `Δ log |f| = 2π n` in the sense of distributions. -/
theorem integral_zeroMeasure (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ := by
  sorry

end Deterministic

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

theorem ae_gaf_ne_zero (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {z : ℂ}
    (hz : 0 < (covKernel u z z).re) : ∀ᵐ ω ∂P, gaf u a ω z ≠ 0 := by
  sorry

/-- The linear statistics in terms of the normalized function `f̂`. -/
theorem ae_integral_zeroMeasure_gaf (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ z, ψ z ∂zeroMeasure (gaf u a ω) =
      (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖normGaf u a ω z‖ +
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  sorry

theorem aemeasurable_integral_zeroMeasure (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    AEMeasurable (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P := by
  sorry

theorem aemeasurable_zeroMeasure (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    AEMeasurable (fun ω ↦ zeroMeasure (gaf u a ω) U) P := by
  sorry

/-- Almost surely all the zeros are simple. -/
theorem ae_deriv_ne_zero (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (hu2 : ∀ z w, z ≠ w → ‖corr u z w‖ < 1) (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, ∀ z, gaf u a ω z = 0 → deriv (gaf u a ω) z ≠ 0 := by
  sorry

end Random

end RandomZeros
