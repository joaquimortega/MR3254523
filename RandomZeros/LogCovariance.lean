/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Law

/-!
# The covariance of the logarithms of two Gaussian variables

If `(ξ, η)` is a centred proper complex Gaussian vector with `E|ξ|² = E|η|² = 1` and `E ξ η̄ = θ`,
then `Cov(log|ξ|, log|η|) = ¼ ∑_{n ≥ 1} |θ|^{2n} / n²`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²`. -/
@[expose] noncomputable def dilog (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) / ((n : ℝ) + 1) ^ 2

theorem summable_dilog {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Summable fun n : ℕ ↦ t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  sorry

/-- `t ≤ Li₂(t) ≤ 2 t` on `[0, 1]`. -/
theorem dilog_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ dilog t ∧ dilog t ≤ 2 * t := by
  sorry

theorem memLp_log_norm_stdComplexGaussian (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ Real.log ‖z‖) p stdComplexGaussian := by
  sorry

theorem integral_log_norm_stdComplexGaussian :
    ∫ z, Real.log ‖z‖ ∂stdComplexGaussian = -Real.eulerMascheroniConstant / 2 := by
  sorry

/-- The covariance of the logarithms. -/
theorem covariance_log_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin 2 → ℂ}
    {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (hX : HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P) :
    covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      dilog (‖θ‖ ^ 2) / 4 := by
  sorry

end RandomZeros
