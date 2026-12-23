/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.Frames
public import RandomZeros.VarianceLower

/-!
# Lower bounds for the hole probability

Section 7 of the paper: Lemma 7.1 and the lower bounds of Theorem 1.9.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- **Lemma 7.1.**  There are functions of norm at most `1` in the Fock space of `L φ` that are
larger than `e^{Lφ - C₀ L}` on a given disc. -/
theorem exists_nonvanishing {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (R : ℝ) :
    ∃ C₀ L₀ : ℝ, 0 < C₀ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ h : ℂ → ℂ,
      MemFockSpace (fun z ↦ L * φ z) (scaled L μ) h ∧
      fockNormSq (fun z ↦ L * φ z) (scaled L μ) h ≤ 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) R, Real.exp (L * φ z - C₀ * L) ≤ ‖h z‖ := by
  sorry

/-- The probability that a standard Gaussian variable is close to a given bounded number. -/
theorem le_stdComplexGaussian_closedBall (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ b : ℂ, ‖b‖ ≤ B → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ 2) ≤ stdComplexGaussian (closedBall b t) := by
  sorry

/-- The event of the proof of Theorem 1.9: the coefficients are close to those of a function
`h = ∑ bₙ uₙ` with `|h| ≥ η / w` on `U`, within `t n` for `n ∉ S` and very close for `n ∈ S`.  Then
`∑ aₙ uₙ` has no zeros in `U`. -/
theorem le_measure_forall_ne_zero (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ u : ℕ → ℂ → ℂ, IsGAFSystem u →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (U : Set ℂ) (w : ℂ → ℝ) (b : ℕ → ℂ) (t : ℕ → ℝ) (S : Finset ℕ) (η M : ℝ),
      0 < η → η ≤ 1 → 1 ≤ M → (∀ z ∈ U, 0 < w z) → (∀ n, ‖b n‖ ≤ B) → (∀ n, 0 ≤ t n) →
      (∀ z ∈ U, (Summable fun n ↦ ‖u n z‖ ^ 2) ∧ (∑' n, ‖u n z‖ ^ 2) * w z ^ 2 ≤ M ^ 2) →
      (∀ z ∈ U, (Summable fun n ↦ b n * u n z) ∧ η ≤ ‖∑' n, b n * u n z‖ * w z) →
      (∀ z ∈ U, ∑' n, (if n ∈ S then 0 else ENNReal.ofReal (t n * ‖u n z‖ * w z)) ≤
        ENNReal.ofReal (η / 2)) →
      ∑' n, (if n ∈ S then 0 else P {ω | t n < ‖a n ω - b n‖}) ≤ 1 / 2 →
      ENNReal.ofReal (1 / 2 * (c * (η / (4 * M)) ^ 2 / (S.card + 1)) ^ S.card) ≤
        P {ω | ∀ z ∈ U, gaf u a ω z ≠ 0} := by
  sorry

/-- The coefficients far from the disc satisfy the first event with probability at least `1/2`. -/
theorem tsum_measure_far_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (N : ℕ)
    (B : ℝ) {r : ℝ} (hr : 0 < r) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ,
      HasBoundedCount (scaled L μ) p N →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ B) →
      ∑' n, (if ‖p n‖ < r then 0 else
        P {ω | L * ‖p n‖ / massRadius (scaled L μ) 0 < ‖a n ω - b n‖}) ≤ 1 / 2 := by
  sorry

/-- The sum of the elements of the frame far from the disc is very small. -/
theorem tsum_far_le (Cd : ℝ≥0) : ∃ β : ℝ, 0 ≤ β ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (N : ℕ) (R C₀ : ℝ), ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (p : ℕ → ℂ) (K : ℂ → ℂ → ℂ), HasBoundedCount (scaled L μ) p N →
      IsFockKernel (fun z ↦ L * φ z) (scaled L μ) K → ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ * L ^ β then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 * ‖normalizedKernel K (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤ ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  sorry

/-- The same with fast decay: a disc of fixed radius is enough. -/
theorem tsum_far_le_of_hasFastDecay {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (N : ℕ) (R C₀ : ℝ) : ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ, HasBoundedCount (scaled L μ) p N →
      ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 *
          ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)))) ≤
        ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  sorry

end RandomZeros
