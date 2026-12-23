/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.LogCovariance
public import WeightedFock.Integrability

/-!
# Mean and variance of the smooth linear statistics

Theorems 1.2 and 1.3 of the paper, for any system with `HasKernelEstimates`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- The integrals of `|Δψ|`-type functions against the logarithm of the normalized function are in
`L²(P)`, and can be computed with Fubini's theorem. -/
theorem integral_mul_log_normGaf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ}
    {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P ∧
      ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
        -Real.eulerMascheroniConstant / 2 * ∫ z, h z ∧
      variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
        4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corr u z w‖ ^ 2) := by
  sorry

/-- The Edelman–Kostlan formula: `E ∫ ψ dn = (4π)⁻¹ ∫ Δψ log K(z, z) dm`. -/
theorem integral_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) 2 P ∧
      ∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P =
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  sorry

/-- The variance of a smooth linear statistic. -/
theorem variance_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P =
      (16 * Real.pi ^ 2)⁻¹ * ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  sorry

/-- Theorem 1.2 (a), for one weight. -/
theorem abs_integral_integral_zeroMeasure_sub_le {φ : ℂ → ℝ} {μ : Measure ℂ} {C c ε : ℝ}
    {u : ℕ → ℂ → ℂ} (hφ : IsDoublingWeight φ μ) (hu : HasKernelEstimates φ μ u C c ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    |∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ| ≤
      Real.log C * ∫ z, |Δ ψ z| := by
  sorry

/-- `∫ |θ(z, w)| dm(w) ≤ C ρ(z)²`. -/
theorem integral_norm_corr_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ z,
      (Integrable fun w ↦ ‖corr u z w‖) ∧ ∫ w, ‖corr u z w‖ ≤ C' * massRadius μ z ^ 2 := by
  sorry

/-- Theorem 1.3, upper bound, for one weight. -/
theorem variance_integral_zeroMeasure_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P ≤
        C' * ∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2 := by
  sorry

end RandomZeros
