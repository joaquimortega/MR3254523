/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import MarcoMassanedaOrtega.Examples

/-!
# The weights `|z|^α / 2`

Appendix A of the paper.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- The incomplete Gamma function: `∫_X^∞ u^s e^{-u} du ≤ 2^{s+1} e^{-X/2} Γ(s + 1)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_le {s X : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X) :
    ∫ u in Ioi X, u ^ s * Real.exp (-u) ≤
      2 ^ (s + 1) * Real.exp (-X / 2) * Real.Gamma (s + 1) := by
  sorry

/-- `x^s / Γ(s + 1) ≤ e^x`. -/
theorem rpow_div_Gamma_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    x ^ s / Real.Gamma (s + 1) ≤ Real.exp x := by
  sorry

/-- A bound for the Mittag-Leffler function: `∑ x^{βn} / Γ(βn + 1) ≤ C e^{2x}`. -/
theorem tsum_rpow_div_Gamma_le {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    (Summable fun n : ℕ ↦ x ^ (β * n) / Real.Gamma (β * n + 1)) ∧
      ∑' n : ℕ, x ^ (β * n) / Real.Gamma (β * n + 1) ≤ C * Real.exp (2 * x) := by
  sorry

variable {α : ℝ} {μ : Measure ℂ}

/-- The radius is `ρ_L(z) = L^{-1/α} ρ(L^{1/α} z)`, and `ρ(z)` depends only on `|z|`. -/
theorem massRadius_scaled_rpow (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {L : ℝ} (hL : 0 < L) (z w : ℂ) (hw : ‖w‖ = L ^ α⁻¹ * ‖z‖) :
    massRadius (scaled L μ) z = L ^ (-α⁻¹) * massRadius μ w := by
  sorry

/-- The norm of `zⁿ`: `c_{αn}² = ∫ |z|^{2n} e^{-|z|^α} dm / ρ² ≃ Γ(2n/α + 1)`, and its tails. -/
theorem fockNormSq_pow_bounds (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      C⁻¹ * Real.Gamma (2 * n / α + 1) ≤ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ≤ C * Real.Gamma (2 * n / α + 1) ∧
      ∀ X : ℝ, 1 ≤ X →
        ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z ^ n‖ ^ 2 * Real.exp (-2 * (‖z‖ ^ α / 2)) ∂sigmaMeasure μ ≤
          C * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
  sorry

theorem isFockBasis_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, C⁻¹ * √(Real.Gamma (2 * n / α + 1)) ≤ c n ∧
        c n ≤ C * √(Real.Gamma (2 * n / α + 1))) ∧
      ∀ L : ℝ, 0 < L → IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
        fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n / (c n : ℂ) := by
  sorry

theorem hasFastDecay_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {K : ℝ → ℂ → ℂ → ℂ}
    (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (K L)) :
    HasFastDecay (fun z ↦ ‖z‖ ^ α / 2) μ K := by
  sorry

end RandomZeros
