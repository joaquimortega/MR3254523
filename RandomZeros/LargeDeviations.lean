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
# Large deviations

Lemmas 5.1, 5.2 and 5.3 of the paper, for any system with `HasKernelEstimates`.  The upper bound for
the maximum is proved without using the decay of the elements of the system, so the results hold for
orthonormal bases as well as for frames.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

section Potential

/-- The mean of `log |g|` over a disc is at least the value at the centre. -/
theorem log_norm_le_average {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ζ : ℂ} (hζ : g ζ ≠ 0) {s : ℝ}
    (hs : 0 < s) :
    Real.log ‖g ζ‖ ≤ (Real.pi * s ^ 2)⁻¹ * ∫ z in ball ζ s, Real.log ‖g z‖ := by
  sorry

/-- The mean of a doubling weight over a disc exceeds the value at the centre by at most
`C μ(D)`. -/
theorem average_weight_le (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (ζ : ℂ) (s : ℝ), 0 < s →
      (Real.pi * s ^ 2)⁻¹ * ∫ z in ball ζ s, φ z ≤ φ ζ + C * μ.real (ball ζ s) := by
  sorry

/-- The deterministic part of Lemma 5.3: if `log |g| - φ ≥ -A` at the centre `ζ` and
`log |g| - φ ≤ A` on the disc, then `∫ |log |g| - φ| ≤ C s² (A + μ(D))`. -/
theorem integral_abs_log_sub_weight_le (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ (ζ : ℂ) (s A : ℝ), 0 < s → 0 ≤ A → g ζ ≠ 0 →
      -A ≤ Real.log ‖g ζ‖ - φ ζ → (∀ z ∈ ball ζ s, ‖g z‖ ≤ Real.exp (φ z + A)) →
      ∫ z in ball ζ s, |Real.log ‖g z‖ - φ z| ≤ C * s ^ 2 * (A + μ.real (ball ζ s)) := by
  sorry

end Potential

/-- The maximum of `|f| e^{-φ}` on a disc `D^1(z₀)` has a Gaussian tail. -/
theorem measure_exists_large_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (z₀ : ℂ) (t : ℝ), 0 < t →
      P {ω | ∃ z ∈ rhoBall μ z₀ 1, t < ‖gaf u a ω z‖ * Real.exp (-φ z)} ≤
        ENNReal.ofReal (2 * Real.exp (-(c' * t ^ 2))) := by
  sorry

/-- **Lemma 5.2**, upper bound for the maximum. -/
theorem measure_exists_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | ∃ z ∈ closedBall (0 : ℂ) R, Real.exp (L * φ z + δ * L) < ‖gaf u a ω z‖} ≤
        ENNReal.ofReal (Real.exp (-L ^ 2)) := by
  sorry

/-- A small ball estimate for a Gaussian vector with a diagonally dominant covariance matrix. -/
theorem measure_forall_norm_le_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (h1 : ∀ i, S i i = 1)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖S i j‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) :
    properComplexGaussianMeasure 0 S {x | ∀ i, ‖x i‖ ≤ η} ≤
      ENNReal.ofReal ((2 * η ^ 2) ^ Fintype.card ι) := by
  sorry

/-- In a fixed disc there are at least `c L` points at which the normalized functions are almost
independent. -/
theorem exists_almost_independent_points {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε : ℝ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) : ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ ball z₀ r ∧ c' * L ≤ S.card ∧
      ∀ z ∈ S, ∑ w ∈ S.erase z, ‖corr u z w‖ ≤ 1 / 2 := by
  sorry

/-- **Lemma 5.2**, lower bound for the maximum. -/
theorem measure_forall_le_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε : ℝ) (z₀ : ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | ∀ z ∈ ball z₀ r, ‖gaf u a ω z‖ ≤ Real.exp (L * φ z - δ * L)} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  sorry

/-- **Lemma 5.1.** -/
theorem measure_integral_abs_log_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ * L < ∫ z in ball (0 : ℂ) R, |Real.log ‖gaf u a ω z‖ - L * φ z|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  sorry

/-- The large deviations estimate for `∫ ψ dn`, in additive form. -/
theorem measure_abs_integral_zeroMeasure_sub_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (C c ε : ℝ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |linStat (gaf u a ω) L ψ - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  sorry

/-- Smooth functions between a compact set or an open set and its neighbourhoods. -/
theorem exists_smooth_approx {μ : Measure ℂ} (hμ : ∀ R : ℝ, μ (ball 0 R) < ∞) {U : Set ℂ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ₁ ψ₂ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ₁ ∧ HasCompactSupport ψ₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ₂ ∧ HasCompactSupport ψ₂ ∧
      (∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ U.indicator 1 z ∧ U.indicator 1 z ≤ ψ₂ z ∧ ψ₂ z ≤ 1) ∧
      μ.real U - δ ≤ ∫ z, ψ₁ z ∂μ ∧ ∫ z, ψ₂ z ∂μ ≤ μ.real U + δ := by
  sorry

/-- The large deviations estimate for the number of zeros in an open set, in additive form. -/
theorem measure_abs_zeroMeasure_sub_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (C c ε : ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U - (2 * Real.pi)⁻¹ * μ.real U|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  sorry

end RandomZeros
