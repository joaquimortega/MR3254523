/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import MarcoMassanedaOrtega.Defs
public import WeightedFock.Defs

/-!
# Generalized Fock spaces, Gaussian analytic functions and their zeros

Definitions of J. Buckley, X. Massaneda and J. Ortega-Cerdà, *Inhomogeneous random zero sets*,
Indiana Univ. Math. J. **63** (2014), 739–781.

The weight is a pair `(φ, μ)` with `MMO.IsDoublingWeight φ μ`: `φ` is continuous and subharmonic on
`ℂ`, `Δφ = μ` in the sense of distributions (`Δ` is the standard Laplacian) and `μ` is a nonzero
doubling measure.  The radius `ρ(z)`, with `μ(D(z, ρ(z))) = 1`, is `AnalysisToolkit.massRadius μ z`,
`MMO.sigmaMeasure μ` is `dm / ρ²` and `WeightedFock.phiDist μ` is the distance `d_μ`.

The weight of intensity `L > 0` is `(L φ, L μ)`, that is `(fun z ↦ L * φ z, scaled L μ)`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

@[expose] public noncomputable section

namespace RandomZeros

/-- The measure `L μ`, for a real number `L > 0`. -/
def scaled (L : ℝ) (μ : Measure ℂ) : Measure ℂ :=
  ENNReal.ofReal L • μ

/-- **Definition 2.2.**  The doubling measure `μ` is *locally flat*: `μ(D')⁻¹ ≃ (r(D)/r(D'))²` for
every disc `D` of mass one and every disc `D' ⊆ D`. -/
def IsLocallyFlat (μ : Measure ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z w : ℂ) (r s : ℝ), 0 < s → μ (ball z r) = 1 → ball w s ⊆ ball z r →
    C⁻¹ * (s / r) ^ 2 ≤ μ.real (ball w s) ∧ μ.real (ball w s) ≤ C * (s / r) ^ 2

/-! ### The Fock space -/

/-- `f` belongs to the Fock space `F²_φ`: it is entire and `∫ |f|² e^{-2φ} dm / ρ² < ∞`.  (The paper
first defines the space with `dμ` in place of `dm / ρ²`, and then uses the norm of `dm / ρ²`.) -/
def MemFockSpace (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 (sigmaMeasure μ)

/-- The inner product `⟨f, g⟩ = ∫ f ḡ e^{-2φ} dm / ρ²` of `F²_φ`, linear in `f`. -/
def fockInner (φ : ℂ → ℝ) (μ : Measure ℂ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z, f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ) ∂sigmaMeasure μ

/-- The square of the norm of `F²_φ`: `‖f‖² = ∫ |f|² e^{-2φ} dm / ρ²`. -/
def fockNormSq (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) : ℝ :=
  ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z) ∂sigmaMeasure μ

/-- `(eₙ)` is an orthonormal basis of the Hilbert space `F²_φ`: an orthonormal sequence such that
only `0` is orthogonal to all its elements. -/
structure IsFockBasis (φ : ℂ → ℝ) (μ : Measure ℂ) (e : ℕ → ℂ → ℂ) : Prop where
  memFockSpace : ∀ n, MemFockSpace φ μ (e n)
  orthonormal : ∀ m n, fockInner φ μ (e m) (e n) = if m = n then 1 else 0
  complete : ∀ f, MemFockSpace φ μ f → (∀ n, fockInner φ μ f (e n) = 0) → f = 0

/-- `K` is the reproducing kernel of `F²_φ`: `K(·, w) ∈ F²_φ` and `f(w) = ⟨f, K(·, w)⟩`. -/
structure IsFockKernel (φ : ℂ → ℝ) (μ : Measure ℂ) (K : ℂ → ℂ → ℂ) : Prop where
  memFockSpace : ∀ w, MemFockSpace φ μ fun z ↦ K z w
  reproducing : ∀ f, MemFockSpace φ μ f → ∀ w, f w = fockInner φ μ f fun z ↦ K z w

/-- The normalized reproducing kernel `k_ζ(z) = K(z, ζ) / K(ζ, ζ)^{1/2}`. -/
def normalizedKernel (K : ℂ → ℂ → ℂ) (ζ z : ℂ) : ℂ :=
  K z ζ / (√‖K ζ ζ‖ : ℂ)

/-- **Definition 2.10.**  The sequence `(p n)` is *sampling* for `F²_φ` with constant `C`:
`C⁻¹ ∑ |f(pₙ)|² e^{-2φ(pₙ)} ≤ ‖f‖² ≤ C ∑ |f(pₙ)|² e^{-2φ(pₙ)}` for all `f ∈ F²_φ`.  The sums are
taken in `[0, ∞]`, so the first inequality contains their convergence. -/
def IsSamplingWith (φ : ℂ → ℝ) (μ : Measure ℂ) (p : ℕ → ℂ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ f, MemFockSpace φ μ f →
    ∑' n, ENNReal.ofReal (‖f (p n)‖ ^ 2 * Real.exp (-2 * φ (p n))) ≤
        ENNReal.ofReal (C * fockNormSq φ μ f) ∧
      ENNReal.ofReal (fockNormSq φ μ f) ≤
        ENNReal.ofReal C * ∑' n, ENNReal.ofReal (‖f (p n)‖ ^ 2 * Real.exp (-2 * φ (p n)))

/-- `(uₙ)` is a frame of normalized reproducing kernels `k_{pₙ}` of `F²_φ`, where `(pₙ)` is a
sampling sequence with constant `C`. -/
def IsFockFrame (φ : ℂ → ℝ) (μ : Measure ℂ) (u : ℕ → ℂ → ℂ) (C : ℝ) : Prop :=
  ∃ (K : ℂ → ℂ → ℂ) (p : ℕ → ℂ), IsFockKernel φ μ K ∧ IsSamplingWith φ μ p C ∧
    ∀ n, u n = normalizedKernel K (p n)

/-- `(uₙ)` is one of the two systems of the paper: an orthonormal basis of `F²_φ`, or a frame of
normalized reproducing kernels with sampling constant `C`. -/
def IsFockSystem (φ : ℂ → ℝ) (μ : Measure ℂ) (u : ℕ → ℂ → ℂ) (C : ℝ) : Prop :=
  IsFockBasis φ μ u ∨ IsFockFrame φ μ u C

/-- The covariance kernel `K(z, w) = ∑ₙ uₙ(z) conj uₙ(w)` of the random function `∑ₙ aₙ uₙ`. -/
def covKernel (u : ℕ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  ∑' n, u n z * conj (u n w)

/-- **Definition 2.14.**  The kernels `K L` of the spaces `F²_{Lφ}` have *fast `L²` off-diagonal
decay*: for all `C, r > 0` and `z₀` there is `R` such that, for `L` large,
`e^{-2Lφ(z)} ∫_{ℂ ∖ D^R(z₀)} |K_L(z, ζ)|² e^{-2Lφ(ζ)} dm(ζ) / ρ_L(ζ)² ≤ e^{-CL}` for `z ∈ D^r(z₀)`.
In the paper `R` and the threshold for `L` do not depend on `z₀`; the condition here is weaker. -/
def HasFastDecay (φ : ℂ → ℝ) (μ : Measure ℂ) (K : ℝ → ℂ → ℂ → ℂ) : Prop :=
  ∀ C r : ℝ, 0 < C → 0 < r → ∀ z₀ : ℂ, ∃ R L₀ : ℝ, 0 < R ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ z ∈ rhoBall μ z₀ r,
      ENNReal.ofReal (Real.exp (-2 * (L * φ z))) *
          ∫⁻ ζ in (rhoBall μ z₀ R)ᶜ, ENNReal.ofReal (‖K L z ζ‖ ^ 2 * Real.exp (-2 * (L * φ ζ)))
            ∂sigmaMeasure (scaled L μ) ≤
        ENNReal.ofReal (Real.exp (-(C * L)))

/-! ### Gaussian analytic functions -/

/-- The standard complex Gaussian distribution `N_ℂ(0, 1)`, of density `π⁻¹ exp(-|z|²)`. -/
def stdComplexGaussian : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))

/-- `(aₙ)` is a sequence of independent random variables of distribution `N_ℂ(0, 1)`. -/
structure IsGaussianSeq {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → ℂ) (P : Measure Ω) :
    Prop where
  hasLaw : ∀ n, HasLaw (a n) stdComplexGaussian P
  iIndepFun : iIndepFun a P

/-- The random function `∑ₙ aₙ uₙ(z)`, the limit of the partial sums.  (For a general orthonormal
basis the series does not converge absolutely.) -/
def gaf {Ω : Type*} (u : ℕ → ℂ → ℂ) (a : ℕ → Ω → ℂ) (ω : Ω) (z : ℂ) : ℂ :=
  limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n ω * u n z

/-- The counting measure of the zeros of `f`, with multiplicities. -/
def zeroMeasure (f : ℂ → ℂ) : Measure ℂ :=
  Measure.sum fun z : ℂ ↦ (analyticOrderNatAt f z : ℝ≥0∞) • Measure.dirac z

/-- The linear statistic `n(ψ, L) = L⁻¹ ∫ ψ dn`, with `n` the counting measure of the zeros
of `f`. -/
def linStat (f : ℂ → ℂ) (L : ℝ) (ψ : ℂ → ℝ) : ℝ :=
  L⁻¹ * ∫ z, ψ z ∂zeroMeasure f

end RandomZeros

end
