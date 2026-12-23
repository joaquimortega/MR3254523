/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.System
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Continuity
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Gaussian analytic functions: convergence and law

Almost surely the partial sums of `∑ aₙ uₙ` converge locally uniformly, and the finite-dimensional
distributions of the sum are the proper complex Gaussian measures of covariance `K(zᵢ, zⱼ)`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

theorem stdComplexGaussian_eq : stdComplexGaussian = properComplexGaussianScalar := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

theorem IsGaussianSeq.isProbabilityMeasure (ha : IsGaussianSeq a P) : IsProbabilityMeasure P := by
  sorry

/-- The coefficients can be replaced by measurable ones. -/
theorem IsGaussianSeq.exists_measurable (ha : IsGaussianSeq a P) :
    ∃ a' : ℕ → Ω → ℂ, (∀ n, Measurable (a' n)) ∧ IsGaussianSeq a' P ∧
      ∀ᵐ ω ∂P, ∀ n, a n ω = a' n ω := by
  sorry

/-- Almost surely the series `∑ aₙ uₙ` converges locally uniformly. -/
theorem ae_tendstoLocallyUniformly_gaf (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun (N : ℕ) z ↦ ∑ n ∈ Finset.range N, a n ω * u n z)
      (gaf u a ω) atTop := by
  sorry

theorem ae_differentiable_gaf (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) := by
  sorry

/-- Joint measurability of `(ω, z) ↦ ∑ aₙ(ω) uₙ(z)`, up to a null set of `ω`. -/
theorem exists_measurable_gaf (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) :
    ∃ F : Ω → ℂ → ℂ, Measurable (Function.uncurry F) ∧ ∀ᵐ ω ∂P, ∀ z, gaf u a ω z = F ω z := by
  sorry

/-- The finite-dimensional distributions of a Gaussian analytic function. -/
theorem hasLaw_gaf (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (z : ι → ℂ) :
    HasLaw (fun ω i ↦ gaf u a ω (z i))
      (properComplexGaussianMeasure 0 (Matrix.of fun i j ↦ covKernel u (z i) (z j))) P := by
  sorry

/-- The normalized function `f̂(z) = f(z) / K(z, z)^{1/2}`. -/
@[expose] noncomputable def normGaf (u : ℕ → ℂ → ℂ) (a : ℕ → Ω → ℂ) (ω : Ω) (z : ℂ) : ℂ :=
  gaf u a ω z / (√(covKernel u z z).re : ℂ)

theorem hasLaw_normGaf (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (z : ι → ℂ) :
    HasLaw (fun ω i ↦ normGaf u a ω (z i))
      (properComplexGaussianMeasure 0 (Matrix.of fun i j ↦ corr u (z i) (z j))) P := by
  sorry

theorem hasLaw_normGaf_apply (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {z : ℂ}
    (hz : 0 < (covKernel u z z).re) :
    HasLaw (fun ω ↦ normGaf u a ω z) stdComplexGaussian P := by
  sorry

end RandomZeros
