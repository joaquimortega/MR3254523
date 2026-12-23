/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs

/-!
# Inhomogeneous random zero sets: the main theorems

The theorems of J. Buckley, X. Massaneda and J. Ortega-Cerdà, *Inhomogeneous random zero sets*,
Indiana Univ. Math. J. **63** (2014), 739–781.

The random functions are `gaf u a = ∑ₙ aₙ uₙ`, with `(uₙ)` an orthonormal basis of the Fock space of
the weight `L φ` or a frame of normalized reproducing kernels (`IsFockSystem`), and `(aₙ)`
independent standard complex Gaussian variables on an arbitrary probability space.  The constants
never depend on the system, except through the sampling constant `Cs` of a frame, nor on the
probability space.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- **Proposition 2.9.**  Estimates of the reproducing kernel of `F²_φ`. -/
theorem proposition2_9 (Cd : ℝ≥0) : ∃ C ε r : ℝ, 0 < C ∧ 0 < ε ∧ 0 < r ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K →
      (∀ z w, ‖K z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-phiDist μ z w ^ ε)) ∧
      (∀ z, C⁻¹ * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).re ≤ C * Real.exp (2 * φ z)) ∧
      (∀ z, C⁻¹ / massRadius μ z ^ 2 ≤ Δ (fun ζ ↦ Real.log (K ζ ζ).re) z ∧
        Δ (fun ζ ↦ Real.log (K ζ ζ).re) z ≤ C / massRadius μ z ^ 2) ∧
      ∀ z, ∀ w ∈ rhoBall μ z r, C⁻¹ * Real.exp (φ z + φ w) ≤ ‖K z w‖ := by
  sorry

/-- The reproducing kernel of `F²_φ` exists and is unique. -/
theorem existsUnique_isFockKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃! K : ℂ → ℂ → ℂ, IsFockKernel φ μ K := by
  sorry

/-- The space `F²_φ` has an orthonormal basis indexed by `ℕ`. -/
theorem exists_isFockBasis {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ e : ℕ → ℂ → ℂ, IsFockBasis φ μ e := by
  sorry

/-- **Remark 1 after Proposition 2.13.**  There are sampling sequences whose constant depends only
on the doubling constant; in particular the constant is uniform for the weights `L φ`, `L > 0`. -/
theorem exists_isSamplingWith (Cd : ℝ≥0) : ∃ Cs : ℝ, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
    IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∃ p : ℕ → ℂ, IsSamplingWith φ μ p Cs := by
  sorry

/-- **Proposition 2.13.**  The covariance kernel of a frame of normalized reproducing kernels (and
that of an orthonormal basis) satisfies the estimates of the reproducing kernel. -/
theorem proposition2_13 (Cd : ℝ≥0) (Cs : ℝ) : ∃ C c ε r : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ 0 < r ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs →
      (∀ z w, Summable fun n ↦ u n z * conj (u n w)) ∧
      (∀ z w, ‖covKernel u z w‖ ≤
        C * Real.exp (φ z + φ w) * Real.exp (-(c * phiDist μ z w ^ ε))) ∧
      (∀ z, C⁻¹ * Real.exp (2 * φ z) ≤ (covKernel u z z).re ∧
        (covKernel u z z).re ≤ C * Real.exp (2 * φ z)) ∧
      (∀ z, C⁻¹ / massRadius μ z ^ 2 ≤ Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ∧
        Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ≤ C / massRadius μ z ^ 2) ∧
      ∀ z, ∀ w ∈ rhoBall μ z r, C⁻¹ * Real.exp (φ z + φ w) ≤ ‖covKernel u z w‖ := by
  sorry

/-- The random function of a Fock system: almost surely the partial sums converge locally uniformly,
the limit is an entire function that is not identically zero, and all its zeros are simple. -/
theorem ae_gaf_entire {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Cs : ℝ}
    {u : ℕ → ℂ → ℂ} (hu : IsFockSystem φ μ u Cs) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun (N : ℕ) z ↦ ∑ n ∈ Finset.range N, a n ω * u n z)
        (gaf u a ω) atTop ∧
      Differentiable ℂ (gaf u a ω) ∧ gaf u a ω ≠ 0 ∧
      ∀ z, gaf u a ω z = 0 → deriv (gaf u a ω) z ≠ 0 := by
  sorry

/-- **Theorem 1.2 (a)** for bases and **Theorem 1.5 (a)** for frames. -/
theorem theorem1_2a (Cd : ℝ≥0) (Cs : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ L : ℝ, 0 < L → ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun ω ↦ linStat (gaf u a ω) L ψ) P ∧
      |∫ ω, linStat (gaf u a ω) L ψ ∂P - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ| ≤
        C / L * ∫ z, |Δ ψ z| := by
  sorry

/-- **Theorem 1.2 (b).**  Almost sure convergence along the integers `L = 1, 2, …`, for any coupling
of the random functions on one probability space. -/
theorem theorem1_2b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Cs : ℝ}
    {u : ℕ → ℕ → ℂ → ℂ}
    (hu : ∀ L : ℕ, 0 < L → IsFockSystem (fun z ↦ L * φ z) (scaled L μ) (u L) Cs)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → ℕ → Ω → ℂ}
    (ha : ∀ L : ℕ, 0 < L → IsGaussianSeq (a L) P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℕ ↦ linStat (gaf (u L) (a L) ω) L ψ) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ)) := by
  sorry

/-- **Theorem 1.3**, upper bound, for all `L > 0`. -/
theorem theorem1_3_upper (Cd : ℝ≥0) (Cs : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ L : ℝ, 0 < L → ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      MemLp (fun ω ↦ linStat (gaf u a ω) L ψ) 2 P ∧
      variance (fun ω ↦ linStat (gaf u a ω) L ψ) P ≤
        C / L ^ 2 * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 := by
  sorry

/-- **Theorem 1.3**, lower bound, for `L` large: the constant depends only on the doubling and
sampling constants, and the threshold on `φ` and `ψ`. -/
theorem theorem1_3_lower (Cd : ℝ≥0) (Cs : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      c / L ^ 2 * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ≤
        variance (fun ω ↦ linStat (gaf u a ω) L ψ) P := by
  sorry

/-- **Theorem 1.5 (b).**  Large deviations of the smooth linear statistics.  The condition
`∫ ψ dμ ≠ 0` is implicit in the paper.  The paper states the theorem for frames; it holds for bases
as well. -/
theorem theorem1_5b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψμ : ∫ z, ψ z ∂μ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |linStat (gaf u a ω) L ψ / ((2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ) - 1|} ≤
        ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  sorry

/-- **Corollary 1.6 (a).**  The condition `μ(∂U) = 0` is missing in the paper; without it the
statement is false. -/
theorem corollary1_6a {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      Integrable (fun ω ↦ (zeroMeasure (gaf u a ω)).real U) P ∧
      |∫ ω, L⁻¹ * (zeroMeasure (gaf u a ω)).real U ∂P - (2 * Real.pi)⁻¹ * μ.real U| ≤ δ := by
  sorry

/-- **Corollary 1.6 (b).**  See `corollary1_6a` for the condition `μ(∂U) = 0`. -/
theorem corollary1_6b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U / ((2 * Real.pi)⁻¹ * μ.real U) - 1|} ≤
        ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  sorry

/-- **Theorem 1.7.**  Asymptotic normality of the smooth linear statistics when `μ` is locally flat,
along any family of intensities `L i → ∞`. -/
theorem theorem1_7 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (hμ : IsLocallyFlat μ)
    {Cs : ℝ} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0)
    {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : ∀ i, 0 < L i) (hLl : Tendsto L l atTop)
    {u : ι → ℕ → ℂ → ℂ} (hu : ∀ i, IsFockSystem (fun z ↦ L i * φ z) (scaled (L i) μ) (u i) Cs)
    {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {a : ∀ i, ℕ → Ω i → ℂ} (ha : ∀ i, IsGaussianSeq (a i) (P i)) :
    TendstoInDistribution
      (fun i ω ↦ (linStat (gaf (u i) (a i) ω) (L i) ψ -
          ∫ ω', linStat (gaf (u i) (a i) ω') (L i) ψ ∂P i) /
        √(variance (fun ω' ↦ linStat (gaf (u i) (a i) ω') (L i) ψ) (P i)))
      l id P (gaussianReal 0 1) := by
  sorry

/-- **Theorem 1.8**, and the upper bound of **Theorem 1.9 (a)**: the hole probability is at most
`exp(-c L²)`. -/
theorem theorem1_8 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | zeroMeasure (gaf u a ω) U = 0} ≤ ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  sorry

/-- **Theorem 1.9 (a)**, lower bound: the exponent `τ` depends only on the doubling constant. -/
theorem theorem1_9a (Cd : ℝ≥0) : ∃ τ : ℝ, 2 ≤ τ ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (Cs : ℝ) (U : Set ℂ), Bornology.IsBounded U →
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ τ))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  sorry

/-- **Theorem 1.9 (b)**, lower bound: if the reproducing kernels have fast `L²` off-diagonal decay,
then the exponent is `2`. -/
theorem theorem1_9b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (Cs : ℝ) {U : Set ℂ} (hUb : Bornology.IsBounded U) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ 2))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  sorry

/-- **Appendix A.**  For `φ(z) = |z|^α / 2`, `α > 0`, the reproducing kernels have fast `L²`
off-diagonal decay. -/
theorem hasFastDecay_rpow {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {K : ℝ → ℂ → ℂ → ℂ}
    (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (K L)) :
    HasFastDecay (fun z ↦ ‖z‖ ^ α / 2) μ K := by
  sorry

/-- **Appendix A.**  For `φ(z) = |z|^α / 2`, `α > 0`, the functions `(L^{1/α} z)ⁿ / c_{αn}` are an
orthonormal basis of the Fock space of `L φ`, with `c_{αn} ≃ Γ(2n/α + 1)^{1/2}` independent
of `L`. -/
theorem isFockBasis_rpow {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, C⁻¹ * √(Real.Gamma (2 * n / α + 1)) ≤ c n ∧
        c n ≤ C * √(Real.Gamma (2 * n / α + 1))) ∧
      ∀ L : ℝ, 0 < L → IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
        fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n / (c n : ℂ) := by
  sorry

end RandomZeros
