/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Basic
public import WeightedFock.Regularization

/-!
# Regularization of the weight `φ + log ρ`

The weight `φ + log ρ` is at bounded distance of a smooth weight whose Laplacian is comparable to
`ρ⁻²`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

theorem isRegularization_fockWeight (Cd : ℝ≥0) : ∃ (Cd' : ℝ≥0) (A : ℝ), 1 ≤ A ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∃ Φ : ℂ → ℝ, IsRegularization (fockWeight φ μ) μ Φ Cd' A := by
  sorry

end RandomZeros
