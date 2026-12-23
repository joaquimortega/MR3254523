/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.MeanVariance

/-!
# Lower bound for the variance of the smooth linear statistics

The lower bound of Theorem 1.3.  The proof in the paper has a gap, because the radii `ρ_L` at
different points of the support are not comparable uniformly in `L`; the argument here is different
(see `NOTEBOOK.md`).
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- One term of the series of the variance: for `n ≥ 1` the quadratic form of `|θ|^{2n}` is
nonnegative. -/
theorem integral_mul_corr_pow_nonneg {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) {h : ℂ → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) (n : ℕ) :
    0 ≤ ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) := by
  sorry

/-- The estimate for one term: with `a = Δψ` and `A z` a bound for the gradient of `a` on
`D(z, ρ(z)/4)`,
`∬ a a |θ|^{2n} ≥ (c/n - C qⁿ) ∫ a² ρ² - (C/n²) ∫ A² ρ⁴`. -/
theorem le_integral_mul_corr_pow (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' C' q : ℝ, 0 < c' ∧ 0 < C' ∧
    0 < q ∧ q < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ n : ℕ, 1 ≤ n →
    ∀ h A : ℂ → ℝ, Continuous h → HasCompactSupport h → Measurable A → (∀ z, 0 ≤ A z) →
      (∀ z w, dist z w < massRadius μ z / 4 → |h z - h w| ≤ A z * dist z w) →
      (Integrable fun z ↦ A z ^ 2 * massRadius μ z ^ 4) →
      (c' / n - C' * q ^ n) * (∫ z, h z ^ 2 * massRadius μ z ^ 2) -
          C' / n ^ 2 * (∫ z, A z ^ 2 * massRadius μ z ^ 4) ≤
        ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) := by
  sorry

/-- A smooth function is controlled at the scale `r` by its mean square and by its derivatives of
order `k`: `r² |h(z) - h(w)|² ≤ |z - w|² C (r⁻² ∫_{D(z, r/2)} h² + M² r^{2k})`. -/
theorem abs_sub_sq_le_of_taylor (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ (z w : ℂ) (r : ℝ), 0 < r → dist z w < r / 4 →
      r ^ 2 * (h z - h w) ^ 2 ≤
        dist z w ^ 2 *
          (C * ((r ^ 2)⁻¹ * (∫ ζ in ball z (r / 2), h ζ ^ 2) + M ^ 2 * r ^ (2 * k))) := by
  sorry

/-- On a bounded set the radii of `L μ` decay at least like a power of `L`, and at most like
another power. -/
theorem massRadius_scaled_bounds (Cd : ℝ≥0) : ∃ γ γ' : ℝ, 0 < γ ∧ 0 < γ' ∧
    ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, 1 ≤ L → ∀ z ∈ closedBall (0 : ℂ) R,
      C⁻¹ * L ^ (-γ') ≤ massRadius (scaled L μ) z ∧ massRadius (scaled L μ) z ≤ C * L ^ (-γ) := by
  sorry

/-- Theorem 1.3, lower bound. -/
theorem le_variance_integral_zeroMeasure (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : ℕ → ℂ → ℂ,
      HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      c' * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ≤
        ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  sorry

end RandomZeros
