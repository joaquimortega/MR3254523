/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import MarcoMassanedaOrtega.Defs
public import AnalysisToolkit.Complex.Wirtinger.Defs

/-!
# The weighted Fock space, its Bergman kernel and the canonical solution operator

Definitions of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910.

The weight is a pair `(φ, μ)` with `MMO.IsDoublingWeight φ μ`: `φ` is continuous and subharmonic on
`ℂ`, `Δφ = μ` in the sense of distributions (`Δ` is the standard Laplacian) and `μ` is a nonzero
doubling measure.  The radius `ρ(z)`, with `μ(D(z, ρ(z))) = 1`, is `AnalysisToolkit.massRadius μ z`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `f` belongs to the Fock space `F^p_φ`: it is entire and `f e^{-φ} ∈ L^p(ℂ, dm)`,
`1 ≤ p ≤ ∞`. -/
def MemFock (φ : ℂ → ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume

/-- `K` is the Bergman kernel of `F²_φ`: for each `z` the function `K_z(ζ) = conj K(z, ζ)` belongs
to `F²_φ`, and `f(z) = ∫ f(ζ) K(z, ζ) e^{-2φ(ζ)} dm(ζ)` for all `f ∈ F²_φ` and `z ∈ ℂ`. -/
structure IsBergmanKernel (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) : Prop where
  memFock : ∀ z, MemFock φ 2 fun ζ ↦ conj (K z ζ)
  reproducing : ∀ f, MemFock φ 2 f → ∀ z,
    f z = ∫ ζ, f ζ * K z ζ * (Real.exp (-2 * φ ζ) : ℂ)

/-- The restriction of `γ` to `[0, 1]` is a piecewise `C¹` curve: it is continuous, and it is of
class `C¹` on every closed subinterval whose interior avoids a finite set. -/
structure IsPiecewiseC1 (γ : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  exists_finset : ∃ S : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Disjoint (Ioo a b) (S : Set ℝ) → ContDiffOn ℝ 1 γ (Icc a b)

/-- The length of the curve `γ : [0, 1] → ℂ` for the metric `ρ(z)⁻² dz ⊗ dz̄`. -/
def curveLength (μ : Measure ℂ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ / massRadius μ (γ t)

/-- The distance `d_φ(z, ζ)`: the infimum of the lengths, for the metric `ρ(z)⁻² dz ⊗ dz̄`, of the
piecewise `C¹` curves from `z` to `ζ`. -/
def phiDist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  sInf {l : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1 γ ∧ γ 0 = z ∧ γ 1 = ζ ∧ curveLength μ γ = l}

/-- `u` is the canonical solution of `∂̄u = f` in `L²(e^{-2φ})`: it solves the equation in the sense
of distributions, `u e^{-φ} ∈ L²`, and its norm is minimal among all solutions. -/
structure IsCanonicalSolution (φ : ℂ → ℝ) (f u : ℂ → ℂ) : Prop where
  isWeakDbarSol : IsWeakDbarSol univ u f
  memLp : MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume
  minimal : ∀ v : ℂ → ℂ, IsWeakDbarSol univ v f →
    eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
      eLpNorm (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume

/-- The operator with kernel `e^{φ(z) - φ(ζ)} G(z, ζ)`:
`f ↦ ∫ e^{φ(z) - φ(ζ)} G(z, ζ) f(ζ) dm(ζ)`. -/
def kernelOp (φ : ℂ → ℝ) (G : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ

/-- The estimate of Theorem 1.2 for a measurable kernel, with constants `C` and `ε`:
`|G(z, ζ)| ≤ C |z - ζ|⁻¹` for `0 < |z - ζ| ≤ ρ(z)` and
`|G(z, ζ)| ≤ C ρ(z)⁻¹ exp(-d_φ(z, ζ)^ε)` for `|z - ζ| ≥ ρ(z)`. -/
structure HasKernelBound (μ : Measure ℂ) (C ε : ℝ) (G : ℂ → ℂ → ℂ) : Prop where
  measurable : Measurable (Function.uncurry G)
  near : ∀ z ζ, z ≠ ζ → dist z ζ ≤ massRadius μ z → ‖G z ζ‖ ≤ C * (dist z ζ)⁻¹
  far : ∀ z ζ, massRadius μ z ≤ dist z ζ →
    ‖G z ζ‖ ≤ C * (massRadius μ z)⁻¹ * Real.exp (-phiDist μ z ζ ^ ε)

/-- The data to which the solution kernels apply: `f e^{-φ}` is integrable against some power
`(1 + |ζ|)^{-M}`.  It contains the `f` with `f e^{-φ} ∈ L^p` or `f e^{-φ} ρ ∈ L^p`, `1 ≤ p ≤ ∞`. -/
def IsAdmissible (φ : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, Integrable fun ζ ↦ f ζ * ((Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) : ℝ) : ℂ)

/-- The measure `e^{-2φ} dm`, so that `L²(e^{-2φ})` is `Lp ℂ 2 (fockMeasure φ)`. -/
def fockMeasure (φ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-2 * φ z))

/-- The measure `e^{-2φ} ρ² dm`, so that `L²(e^{-2φ} ρ²)` is `Lp ℂ 2 (rhoFockMeasure φ μ)`. -/
def rhoFockMeasure (φ : ℂ → ℝ) (μ : Measure ℂ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-2 * φ z) * massRadius μ z ^ 2)

/-- A doubling weight is continuous. -/
theorem _root_.MMO.IsDoublingWeight.continuous {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : MMO.IsDoublingWeight φ μ) : Continuous φ :=
  continuousOn_univ.1 hφ.weight.continuousOn

end WeightedFock
