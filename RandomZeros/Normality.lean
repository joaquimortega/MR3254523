/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT
public import RandomZeros.VarianceLower

/-!
# Asymptotic normality for locally flat measures

Theorem 1.7 of the paper, for any system with `HasKernelEstimates`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- **Estimate (2.8).**  If `μ` is locally flat, then `ρ_L ≃ L^{-1/2} ρ` for `L ≥ 1`. -/
theorem massRadius_scaled_of_isLocallyFlat {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hf : IsLocallyFlat μ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ L : ℝ, 1 ≤ L → ∀ z : ℂ, C⁻¹ * massRadius μ z / √L ≤ massRadius (scaled L μ) z ∧
      massRadius (scaled L μ) z ≤ C * massRadius μ z / √L := by
  sorry

/-- Condition (4.1): `∬ |θ|² Δψ Δψ ≥ c / L`. -/
theorem le_integral_corr_sq_of_isLocallyFlat {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (hf : IsLocallyFlat μ) (C c ε : ℝ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : ℕ → ℂ → ℂ,
      HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      c' / L ≤ ∫ z, ∫ w, Δ ψ z * Δ ψ w * ‖corr u z w‖ ^ 2 := by
  sorry

theorem tendstoInDistribution_integral_zeroMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (hf : IsLocallyFlat μ) {C c ε : ℝ} {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0)
    {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : ∀ i, 0 < L i) (hLl : Tendsto L l atTop)
    {u : ι → ℕ → ℂ → ℂ}
    (hu : ∀ i, HasKernelEstimates (fun z ↦ L i * φ z) (scaled (L i) μ) (u i) C c ε)
    {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {a : ∀ i, ℕ → Ω i → ℂ} (ha : ∀ i, IsGaussianSeq (a i) (P i)) :
    TendstoInDistribution
      (fun i ω ↦ ((∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω)) -
          ∫ ω', (∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω')) ∂P i) /
        √(variance (fun ω' ↦ ∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω')) (P i)))
      l id P (gaussianReal 0 1) := by
  sorry

end RandomZeros
