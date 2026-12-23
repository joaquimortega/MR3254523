/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.MassRadius
public import AnalysisToolkit.Weights.Subharmonic

/-!
# Doubling weights on the plane

Definitions of N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for
entire functions*, Geom. Funct. Anal. **13** (2003), 862–914, adapted from the formalization
MR2006561 (see `VENDORED.md`).  The weights `AnalysisToolkit.IsSubharmonicWeight` and the radius
`AnalysisToolkit.massRadius` come from the common library.

`Δ` is the *standard* Laplacian `∂²/∂x² + ∂²/∂y²`.  A weight is a pair `(φ, μ)` with `φ` continuous
and `Δφ = μ` in the sense of distributions; a subharmonic function whose Laplacian is doubling is
automatically continuous ([Chr91, Lemma 2.8]), so assuming continuity loses nothing.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- `μ` is *doubling with constant `C`*: `μ(D(z, 2r)) ≤ C μ(D(z, r))` for all `z ∈ ℂ` and
`r > 0`. -/
def IsDoublingWith (μ : Measure ℂ) (C : ℝ≥0) : Prop :=
  ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ (ball z (2 * r)) ≤ C * μ (ball z r)

/-- `μ` is *doubling*. -/
def IsDoubling (μ : Measure ℂ) : Prop :=
  ∃ C : ℝ≥0, IsDoublingWith μ C

/-- `φ` is a (nonharmonic) subharmonic function on `ℂ` whose Laplacian `μ = Δφ` is a doubling
measure.  "Nonharmonic" is `μ ≠ 0`. -/
structure IsDoublingWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  weight : IsSubharmonicWeight univ φ μ
  doubling : IsDoubling μ
  ne_zero : μ ≠ 0

/-- The measure `dσ = ρ⁻² dm`. -/
def sigmaMeasure (μ : Measure ℂ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹)

/-- The disc `D^r(z) = D(z, r ρ(z))`. -/
def rhoBall (μ : Measure ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  ball z (r * massRadius μ z)

/-- The measure `w dm` with density `w`. -/
def densityMeasure (w : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (w z)

/-- **Regular weights**: `φ` is a doubling weight whose Laplacian is `w dm` with a continuous
density `w ≃ ρ⁻²` that is locally Lipschitz at scale `ρ`, `|w(z) - w(ζ)| ≤ K |z - ζ| ρ(z)⁻³` for
`|z - ζ| ≤ ρ(z)`. -/
structure IsRegularWeight (φ : ℂ → ℝ) (w : ℂ → ℝ) (Cd : ℝ≥0) (K : ℝ) : Prop where
  doublingWeight : IsDoublingWeight φ (densityMeasure w)
  doublingWith : IsDoublingWith (densityMeasure w) Cd
  continuous : Continuous w
  one_le : 1 ≤ K
  le_density : ∀ z, K⁻¹ / massRadius (densityMeasure w) z ^ 2 ≤ w z
  density_le : ∀ z, w z ≤ K / massRadius (densityMeasure w) z ^ 2
  lipschitz : ∀ z ζ, dist z ζ ≤ massRadius (densityMeasure w) z →
    |w z - w ζ| ≤ K * dist z ζ / massRadius (densityMeasure w) z ^ 3

/-- A *doubling measure with constant `Cd`*: doubling with constant `Cd`, nonzero, and finite on
balls. -/
structure IsDoublingMeasure (μ : Measure ℂ) (Cd : ℝ≥0) : Prop where
  doublingWith : IsDoublingWith μ Cd
  ne_zero : μ ≠ 0
  measure_ball_lt_top : ∀ (z : ℂ) (r : ℝ), μ (ball z r) < ∞

/-- The quasi-distance `|z - ζ| / ρ(z)`. -/
def qdist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  dist z ζ / massRadius μ z

/-- The weights `(φ, μ)` and `(ψ, ν)` are *comparable* with constant `C`: `|φ - ψ| ≤ C` and
`C⁻¹ ρ_μ ≤ ρ_ν ≤ C ρ_μ`. -/
structure IsComparableWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (ψ : ℂ → ℝ) (ν : Measure ℂ)
    (C : ℝ) : Prop where
  one_le : 1 ≤ C
  abs_sub_le : ∀ z, |φ z - ψ z| ≤ C
  massRadius_le : ∀ z, massRadius ν z ≤ C * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ C * massRadius ν z

end MMO
