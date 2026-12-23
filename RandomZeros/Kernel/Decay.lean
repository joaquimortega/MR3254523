/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Regularization
public import WeightedFock.MainEstimate

/-!
# Off-diagonal decay of the reproducing kernel of `F²_φ`

The proof of Theorem 1.1 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman
kernel of the weighted Fock space*, for a continuous weight with a regularization, and Proposition
2.9 (a) of the paper.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The estimate of the Bergman kernel for a continuous weight `χ` that has a regularization at the
scale of a doubling measure `μ`. -/
theorem norm_bergmanKernel_le_of_isRegularization (Cd Cd' : ℝ≥0) (A : ℝ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (χ : ℂ → ℝ) (μ : Measure ℂ), Continuous χ →
      IsDoublingMeasure μ Cd → ∀ Φ : ℂ → ℝ, IsRegularization χ μ Φ Cd' A →
      ∀ K, IsBergmanKernel χ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (χ z + χ ζ) / Real.exp (phiDist μ z ζ ^ ε)) := by
  sorry

/-- **Proposition 2.9 (a).** -/
theorem norm_fockKernel_le (Cd : ℝ≥0) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K → ∀ z w,
      ‖K z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-phiDist μ z w ^ ε) := by
  sorry

end RandomZeros
