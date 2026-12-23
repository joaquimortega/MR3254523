/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs
import MarcoMassanedaOrtega.Examples
import RandomZeros.HoleFrames
import RandomZeros.LargeDeviations
import RandomZeros.Normality
import RandomZeros.PowerWeights

/-!
# Inhomogeneous random zero sets: the main theorems

The theorems of J. Buckley, X. Massaneda and J. Ortega-Cerdà, *Inhomogeneous random zero sets*,
Indiana Univ. Math. J. **63** (2014), 739–781.

The random functions are `gaf u a = ∑ₙ aₙ uₙ`, with `(uₙ)` an orthonormal basis of the Fock space of
the weight `L φ` or a frame of normalized reproducing kernels (`IsFockSystem`), and `(aₙ)`
independent standard complex Gaussian variables on an arbitrary probability space.  The constants
never depend on the system, except through the sampling constant `Cs` of a frame, nor on the
probability space.  When the weight is `L φ`, the constant `Cs` must be the same for all `L`;
this is implicit in the paper.

Theorem 1.5 (a) of the paper is contained in `theorem1_2a`.  Theorem 4.1 is false as printed; the
corrected version is `tendstoInDistribution_integral_log`, in `RandomZeros.CLT`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-! ### Auxiliary results -/

private theorem integral_scaled {μ : Measure ℂ} {L : ℝ} (hL : 0 < L) (ψ : ℂ → ℝ) :
    ∫ z, ψ z ∂scaled L μ = L * ∫ z, ψ z ∂μ := by
  rw [scaled, integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul]

private theorem variance_linStat {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℂ → ℂ)
    (L : ℝ) (ψ : ℂ → ℝ) : variance (fun ω ↦ linStat (f ω) L ψ) P =
      (L ^ 2)⁻¹ * variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (f ω)) P := by
  simp only [linStat]
  rw [variance_const_mul, inv_pow]

/-- Almost sure convergence of centred variables with summable variances. -/
private theorem ae_tendsto_sub_integral {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P)
    (hs : Summable fun n ↦ variance (X n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω - ∫ ω', X n ω' ∂P) atTop (𝓝 0) := by
  have hm : ∀ n, AEMeasurable (fun ω ↦ ‖X n ω - ∫ ω', X n ω' ∂P‖ₑ ^ 2) P := fun n ↦
    ((hX n).aestronglyMeasurable.aemeasurable.sub_const _).eNorm.pow_const _
  have h1 : ∫⁻ ω, ∑' n, ‖X n ω - ∫ ω', X n ω' ∂P‖ₑ ^ 2 ∂P ≠ ∞ := by
    rw [lintegral_tsum hm]
    have : ∀ n, ∫⁻ ω, ‖X n ω - ∫ ω', X n ω' ∂P‖ₑ ^ 2 ∂P = ENNReal.ofReal (variance (X n) P) :=
      fun n ↦ ((hX n).ofReal_variance_eq).symm
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ variance_nonneg _ _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (by fun_prop) h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp h2
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  refine h3.congr fun n ↦ ?_
  rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem laplacian_ne_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) : ∃ z, Δ ψ z ≠ 0 := by
  by_contra! h
  refine hψ0 (funext fun z ↦ ?_)
  have := integral_log_norm_sub_mul_laplacian (hψ.of_le (by simp)) hψc z
  simp [h] at this
  simpa using this

/-- `∫ (Δψ)² ρ_L² ≃ 1 / L` for a locally flat measure, by (2.8). -/
private theorem integral_scaled_bounds {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (hμ : IsLocallyFlat μ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ L : ℝ, 1 ≤ L →
      m / L ≤ ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ∧
        ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ≤ M / L := by
  obtain ⟨Cd', hD⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨A, hA, h₄⟩ := massRadius_scaled_of_isLocallyFlat hD hμ
  have hΔ : Continuous (Δ ψ) := (hψ.of_le (by simp) : ContDiff ℝ 2 ψ).continuous_laplacian
  have hc : ∀ ν : Measure ℂ, Continuous fun z ↦ Δ ψ z ^ 2 * massRadius ν z ^ 2 := fun ν ↦
    (hΔ.pow 2).mul ((continuous_massRadius_any ν).pow 2)
  have hs : ∀ ν : Measure ℂ, HasCompactSupport fun z ↦ Δ ψ z ^ 2 * massRadius ν z ^ 2 := fun ν ↦
    (hψc.laplacian.comp_left (g := (· ^ 2)) (by simp)).mul_right
  have hi : ∀ ν : Measure ℂ, Integrable fun z ↦ Δ ψ z ^ 2 * massRadius ν z ^ 2 := fun ν ↦
    (hc ν).integrable_of_hasCompactSupport (hs ν)
  have : 0 < A := by linarith
  have hIpos : 0 < ∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2 := by
    obtain ⟨z, hz⟩ := laplacian_ne_zero hψ hψc hψ0
    have := massRadius_pos hφ z
    exact (hc μ).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hs μ)
      (fun _ ↦ by positivity) (x := z) (by positivity)
  refine ⟨(A⁻¹) ^ 2 * ∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2,
    A ^ 2 * ∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2, by positivity, by positivity, fun L hL1 ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have e : ∀ x z : ℝ, (x * z / √L) ^ 2 = x ^ 2 / L * z ^ 2 := fun x z ↦ by
    rw [div_pow, Real.sq_sqrt hL0.le]; ring
  constructor
  · rw [mul_div_right_comm, ← integral_const_mul]
    refine integral_mono ((hi μ).const_mul _) (hi _) fun z ↦ ?_
    have hρ := massRadius_pos hφ z
    calc _ = Δ ψ z ^ 2 * (A⁻¹ * massRadius μ z / √L) ^ 2 := by rw [e]; ring
      _ ≤ _ := by
        have := (h₄ L hL1 z).1
        gcongr
  · rw [mul_div_right_comm, ← integral_const_mul]
    refine integral_mono (hi _) ((hi μ).const_mul _) fun z ↦ ?_
    have hρL := massRadius_pos (hφ.scaled hL0) z
    calc _ ≤ Δ ψ z ^ 2 * (A * massRadius μ z / √L) ^ 2 := by
          have := (h₄ L hL1 z).2
          gcongr
      _ = _ := by rw [e]; ring

/-! ### The Fock space and its reproducing kernel -/

/-- The reproducing kernel of `F²_φ` exists and is unique. -/
theorem existsUnique_isFockKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃! K : ℂ → ℂ → ℂ, IsFockKernel φ μ K :=
  existsUnique_isFockKernel' hφ

/-- The space `F²_φ` has an orthonormal basis indexed by `ℕ`. -/
theorem exists_isFockBasis {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ e : ℕ → ℂ → ℂ, IsFockBasis φ μ e :=
  exists_isFockBasis' hφ

/-- The kernel `∑ₙ eₙ(z) conj eₙ(w)` of an orthonormal basis is the reproducing kernel; in
particular it does not depend on the basis. -/
theorem isFockKernel_covKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) : IsFockKernel φ μ (covKernel e) := by
  obtain ⟨K, hK, -⟩ := existsUnique_isFockKernel hφ
  rwa [he.covKernel_eq hφ hK]

/-- **Remark 1 after Proposition 2.13.**  There are sampling sequences whose constant depends only
on the doubling constant; in particular the constant is uniform for the weights `L φ`, `L > 0`. -/
theorem exists_isSamplingWith (Cd : ℝ≥0) : ∃ Cs : ℝ, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
    IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∃ p : ℕ → ℂ, IsSamplingWith φ μ p Cs :=
  exists_isSamplingWith' Cd

/-- **Proposition 2.12.**  Let `k n` be the normalized reproducing kernels at the points `p n` of a
sampling sequence, and `kt n` the canonical dual frame (`∑ₙ ⟨kt m, k n⟩ k n = k m`).  Then
`f = ∑ₙ ⟨f, kt n⟩ k n`, and `∑ₙ k n (z) conj (k n (w))` is the reproducing kernel for the inner
product `∑ₙ ⟨f, kt n⟩ conj ⟨g, kt n⟩`. -/
theorem proposition2_12 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsFockKernel φ μ K) {p : ℕ → ℂ} {Cs : ℝ} (hp : IsSamplingWith φ μ p Cs) :
    ∃ kt : ℕ → ℂ → ℂ, (∀ n, MemFockSpace φ μ (kt n)) ∧
      (∀ m z, HasSum (fun n ↦ fockInner φ μ (kt m) (normalizedKernel K (p n)) *
        normalizedKernel K (p n) z) (normalizedKernel K (p m) z)) ∧
      (∀ f, MemFockSpace φ μ f → ∀ z,
        HasSum (fun n ↦ fockInner φ μ f (kt n) * normalizedKernel K (p n) z) (f z)) ∧
      ∀ w, MemFockSpace φ μ (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) ∧
        ∀ f, MemFockSpace φ μ f →
          HasSum (fun n ↦ fockInner φ μ f (kt n) * conj (fockInner φ μ
            (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) (kt n))) (f w) :=
  exists_canonicalDual hφ hK hp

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
  obtain ⟨B, -, hS⟩ := IsFockSystem.isFockExpansion Cd Cs
  obtain ⟨C₁, c, ε, hC₁, hc, hε, h₁⟩ := norm_covKernel_le Cd Cs
  obtain ⟨C₂, hC₂, h₂⟩ := covKernel_self_bounds Cd B
  obtain ⟨C₃, hC₃, h₃⟩ := laplacian_log_covKernel_bounds Cd B
  obtain ⟨C₄, r, hC₄, hr, h₄⟩ := le_norm_covKernel Cd B
  have hC : 0 < C₁ + C₂ + C₃ + C₄ := by positivity
  refine ⟨C₁ + C₂ + C₃ + C₄, c, ε, r, hC, hc, hε, hr, fun φ μ hφ hμ u hu ↦ ?_⟩
  have hE := hS φ μ hφ hμ u hu
  have e2 : (C₁ + C₂ + C₃ + C₄)⁻¹ ≤ C₂⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have e3 : (C₁ + C₂ + C₃ + C₄)⁻¹ ≤ C₃⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have e4 : (C₁ + C₂ + C₃ + C₄)⁻¹ ≤ C₄⁻¹ := inv_anti₀ (by positivity) (by linarith)
  refine ⟨summable_mul_conj fun z ↦ (h₂ φ μ hφ hμ u hE z).1, fun z w ↦ ?_, fun z ↦ ⟨?_, ?_⟩,
    fun z ↦ ⟨?_, ?_⟩, fun z w hw ↦ ?_⟩
  · refine (h₁ φ μ hφ hμ u hu z w).trans ?_
    gcongr; linarith
  · exact le_trans (by gcongr) (h₂ φ μ hφ hμ u hE z).2.1
  · refine (h₂ φ μ hφ hμ u hE z).2.2.trans ?_
    gcongr; linarith
  · exact le_trans (by gcongr) (h₃ φ μ hφ hμ u hE z).1
  · refine (h₃ φ μ hφ hμ u hE z).2.trans ?_
    gcongr; linarith
  · exact le_trans (by gcongr) (h₄ φ μ hφ hμ u hE z w hw)

/-- **Proposition 2.9.**  Estimates of the reproducing kernel of `F²_φ`. -/
theorem proposition2_9 (Cd : ℝ≥0) : ∃ C ε r : ℝ, 0 < C ∧ 0 < ε ∧ 0 < r ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K →
      (∀ z w, ‖K z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-phiDist μ z w ^ ε)) ∧
      (∀ z, C⁻¹ * Real.exp (2 * φ z) ≤ (K z z).re ∧ (K z z).re ≤ C * Real.exp (2 * φ z)) ∧
      (∀ z, C⁻¹ / massRadius μ z ^ 2 ≤ Δ (fun ζ ↦ Real.log (K ζ ζ).re) z ∧
        Δ (fun ζ ↦ Real.log (K ζ ζ).re) z ≤ C / massRadius μ z ^ 2) ∧
      ∀ z, ∀ w ∈ rhoBall μ z r, C⁻¹ * Real.exp (φ z + φ w) ≤ ‖K z w‖ := by
  obtain ⟨C, c, ε, r, hC, -, -, hr, h⟩ := proposition2_13 Cd 1
  obtain ⟨C₁, ε₁, hC₁, hε₁, -, h₁⟩ := norm_fockKernel_le Cd
  refine ⟨C + C₁, ε₁, r, by positivity, hε₁, hr, fun φ μ hφ hμ K hK ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_isFockBasis' hφ
  obtain ⟨-, -, h2, h3, h4⟩ := h φ μ hφ hμ e (.inl he)
  rw [he.covKernel_eq hφ hK] at h2 h3 h4
  have e2 : (C + C₁)⁻¹ ≤ C⁻¹ := inv_anti₀ hC (by linarith)
  refine ⟨fun z w ↦ (h₁ φ μ hφ hμ K hK z w).trans (by gcongr; linarith), fun z ↦
    ⟨le_trans (by gcongr) (h2 z).1, (h2 z).2.trans (by gcongr; linarith)⟩, fun z ↦
    ⟨le_trans (by gcongr) (h3 z).1, (h3 z).2.trans (by gcongr; linarith)⟩, fun z w hw ↦
    le_trans (by gcongr) (h4 z w hw)⟩

/-- The random function of a Fock system: almost surely the partial sums converge locally uniformly,
the limit is an entire function that is not identically zero, and all its zeros are simple. -/
theorem ae_gaf_entire {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Cs : ℝ}
    {u : ℕ → ℂ → ℂ} (hu : IsFockSystem φ μ u Cs) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun (N : ℕ) z ↦ ∑ n ∈ Finset.range N, a n ω * u n z)
        (gaf u a ω) atTop ∧
      Differentiable ℂ (gaf u a ω) ∧ gaf u a ω ≠ 0 ∧
      ∀ z, gaf u a ω z = 0 → deriv (gaf u a ω) z ≠ 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have hE := h _ _ hφ hμ u hu
  have hG := hE.isGAFSystem hφ
  have hpos : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hE.one_le; positivity) (hE.le_diag z)
  filter_upwards [ae_tendstoLocallyUniformly_gaf hG ha, ae_differentiable_gaf hG ha,
    ae_gaf_ne_zero hG ha (hpos 0), ae_deriv_ne_zero hG hpos ha] with ω h1 h2 h3 h4
  exact ⟨h1, h2, fun h ↦ h3 (by rw [h]; rfl), h4⟩

/-- The covariance of the random function is `covKernel`: for a basis, the reproducing kernel. -/
theorem integral_gaf_mul_conj {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Cs : ℝ}
    {u : ℕ → ℂ → ℂ} (hu : IsFockSystem φ μ u Cs) {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P) (z w : ℂ) :
    ∫ ω, gaf u a ω z * conj (gaf u a ω w) ∂P = covKernel u z w := by
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have hG := (h _ _ hφ hμ u hu).isGAFSystem hφ
  have hl := hasLaw_gaf hG ha ![z, w]
  have h1 := hl.integral_comp (f := fun x : Fin 2 → ℂ ↦ x 0 * conj (x 1)) (by fun_prop)
  have h2 := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure (m := 0)
    (C := Matrix.of fun i j ↦ covKernel u (![z, w] i) (![z, w] j))
    (posSemidef_covKernel hG.summable _) 0 1
  simpa [Function.comp_def] using h1.trans (by simpa using h2)

/-- **Theorem 1.2 (a)** for bases and **Theorem 1.5 (a)** for frames. -/
theorem theorem1_2a (Cd : ℝ≥0) (Cs : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ L : ℝ, 0 < L → ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun ω ↦ linStat (gaf u a ω) L ψ) P ∧
      |∫ ω, linStat (gaf u a ω) L ψ ∂P - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ| ≤
        C / L * ∫ z, |Δ ψ z| := by
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  refine ⟨|Real.log C| + 1, by positivity, fun φ μ hφ hμ L hL u hu Ω _ P a ha ψ hψ hψc ↦ ?_⟩
  have hφL := hφ.scaled hL
  have hE := h _ _ hφL (hμ.scaled L) u hu
  have hpos : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hE.one_le; positivity) (hE.le_diag z)
  have := ha.isProbabilityMeasure
  have h1 := integral_integral_zeroMeasure (hE.isGAFSystem hφL) hpos ha hψ hψc
  have h2 := abs_integral_integral_zeroMeasure_sub_le hφL hE ha hψ hψc
  refine ⟨(h1.1.integrable (by norm_num)).const_mul _, ?_⟩
  rw [integral_scaled hL] at h2
  simp only [linStat]
  rw [integral_const_mul]
  calc _ = L⁻¹ * |∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P -
          (2 * Real.pi)⁻¹ * (L * ∫ z, ψ z ∂μ)| := by
        rw [← abs_of_pos (inv_pos.2 hL), ← abs_mul, abs_of_pos (inv_pos.2 hL)]
        congr 1; field_simp
    _ ≤ L⁻¹ * (Real.log C * ∫ z, |Δ ψ z|) := by gcongr
    _ ≤ L⁻¹ * ((|Real.log C| + 1) * ∫ z, |Δ ψ z|) := by
        gcongr; linarith [le_abs_self (Real.log C)]
    _ = _ := by ring

/-- **Theorem 1.3**, upper bound, for all `L > 0`. -/
theorem theorem1_3_upper (Cd : ℝ≥0) (Cs : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ L : ℝ, 0 < L → ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      MemLp (fun ω ↦ linStat (gaf u a ω) L ψ) 2 P ∧
      variance (fun ω ↦ linStat (gaf u a ω) L ψ) P ≤
        C / L ^ 2 * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 := by
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  obtain ⟨C', hC', h'⟩ := variance_integral_zeroMeasure_le.{v} Cd C c ε
  refine ⟨C', hC', fun φ μ hφ hμ L hL u hu Ω _ P a ha ψ hψ hψc ↦ ?_⟩
  have hφL := hφ.scaled hL
  have hE := h _ _ hφL (hμ.scaled L) u hu
  have hpos : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hE.one_le; positivity) (hE.le_diag z)
  refine ⟨(integral_integral_zeroMeasure (hE.isGAFSystem hφL) hpos ha hψ hψc).1.const_mul _, ?_⟩
  rw [variance_linStat, div_mul_eq_mul_div, div_eq_inv_mul]
  gcongr
  exact h' _ _ hφL (hμ.scaled L) u hE Ω P a ha ψ hψ hψc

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
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨Cd', hD⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₁, -, h₁⟩ := theorem1_2a.{v} Cd Cs
  obtain ⟨C₂, hC₂, h₂⟩ := theorem1_3_upper.{v} Cd Cs
  have := (ha 1 one_pos).isProbabilityMeasure
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n ↦ by positivity
  set X : ℕ → Ω → ℝ := fun n ω ↦ linStat (gaf (u (n + 1)) (a (n + 1)) ω) (n + 1 : ℕ) ψ with hX
  have hΔ : Continuous (Δ ψ) := (hψ.of_le (by simp) : ContDiff ℝ 2 ψ).continuous_laplacian
  have hΔc : HasCompactSupport (Δ ψ) := by
    have e : Δ ψ = fun z ↦ 4 * ddbar ψ z := funext fun z ↦ laplacian_eq_four_mul_ddbar ψ z
    rw [e]
    exact (hasCompactSupport_ddbar hψc).mul_left
  have hv : ∀ n, variance (X n) P ≤
      C₂ * (∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    refine (h₂ φ μ hφ hμ _ (hpos n) _ (hu (n + 1) n.succ_pos) Ω P _ (ha _ n.succ_pos)
      ψ hψ hψc).2.trans ?_
    rw [div_mul_eq_mul_div, div_eq_mul_one_div]
    gcongr ?_ * _
    gcongr C₂ * ?_
    have hle : ∀ z, massRadius (scaled ((n + 1 : ℕ) : ℝ) μ) z ≤ massRadius μ z := fun z ↦ by
      refine massRadius_antitone_measure (fun s ↦ ?_) ⟨massRadius μ z, hD.massRadius_pos z,
        (hD.measure_ball_massRadius z).ge⟩
      rw [scaled, smul_apply, smul_eq_mul]
      refine le_mul_of_one_le_left' ?_
      rw [ENNReal.one_le_ofReal]
      exact_mod_cast n.succ_pos
    have hi : ∀ ν : Measure ℂ, Continuous fun z ↦ Δ ψ z ^ 2 * massRadius ν z ^ 2 := fun ν ↦
      (hΔ.pow 2).mul ((continuous_massRadius_any ν).pow 2)
    have hc : ∀ ν : Measure ℂ, HasCompactSupport fun z ↦ Δ ψ z ^ 2 * massRadius ν z ^ 2 := fun ν ↦
      (hΔc.comp_left (g := (· ^ 2)) (by simp)).mul_right
    refine integral_mono ((hi _).integrable_of_hasCompactSupport (hc _))
      ((hi _).integrable_of_hasCompactSupport (hc _)) fun z ↦ ?_
    have : 0 ≤ massRadius (scaled ((n + 1 : ℕ) : ℝ) μ) z :=
      (massRadius_pos (hφ.scaled (hpos n)) z).le
    have := hle z
    dsimp only
    gcongr
  have hs : Summable fun n ↦ variance (X n) P := by
    refine Summable.of_nonneg_of_le (fun n ↦ variance_nonneg _ _) hv (Summable.mul_left _ ?_)
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hE : Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (h₁ φ μ hφ hμ _ (hpos n) _
      (hu (n + 1) n.succ_pos) Ω P _ (ha _ n.succ_pos) ψ hψ hψc).2) ?_
    have h3 : Tendsto (fun n : ℕ ↦ C₁ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat C₁).comp (tendsto_add_atTop_nat 1)
    simpa using h3.mul_const (∫ z, |Δ ψ z|)
  filter_upwards [ae_tendsto_sub_integral (fun n ↦ (h₂ φ μ hφ hμ _ (hpos n) _
    (hu (n + 1) n.succ_pos) Ω P _ (ha _ n.succ_pos) ψ hψ hψc).1) hs] with ω hω
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [hX] using hω.add hE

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
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  obtain ⟨c', hc', h'⟩ := le_variance_integral_zeroMeasure Cd C c ε
  refine ⟨(16 * Real.pi ^ 2)⁻¹ * c', by positivity, fun φ μ hφ hμ ψ hψ hψc ↦ ?_⟩
  obtain ⟨L₀, hL₀, h''⟩ := h' φ μ hφ hμ ψ hψ hψc
  refine ⟨L₀, hL₀, fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL0 : 0 < L := hL₀.trans_le hL
  have hφL := hφ.scaled hL0
  have hE := h _ _ hφL (hμ.scaled L) u hu
  have hpos : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hE.one_le; positivity) (hE.le_diag z)
  rw [variance_linStat, variance_integral_zeroMeasure (hE.isGAFSystem hφL) hpos ha hψ hψc]
  have := h'' L hL u hE
  calc _ = (L ^ 2)⁻¹ * ((16 * Real.pi ^ 2)⁻¹ *
        (c' * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2)) := by ring
    _ ≤ _ := by gcongr

/-- **Remark after Theorem 1.3.**  If `μ` is locally flat, the variance is of order `L⁻³`. -/
theorem variance_of_isLocallyFlat {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (hμ : IsLocallyFlat μ) (Cs : ℝ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      C⁻¹ / L ^ 3 ≤ variance (fun ω ↦ linStat (gaf u a ω) L ψ) P ∧
        variance (fun ω ↦ linStat (gaf u a ω) L ψ) P ≤ C / L ^ 3 := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C₁, hC₁, h₁⟩ := theorem1_3_upper.{v} Cd Cs
  obtain ⟨c₂, hc₂, h₂⟩ := theorem1_3_lower.{v} Cd Cs
  obtain ⟨L₀, hL₀, h₃⟩ := h₂ φ μ hφ hd ψ hψ hψc
  obtain ⟨m, M, hm, hM, hb⟩ := integral_scaled_bounds hφ hμ hψ hψc hψ0
  refine ⟨C₁ * M + (c₂ * m)⁻¹, max L₀ 1, by positivity, by positivity,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have h0 : 0 < C₁ * M := by positivity
  have h0' : 0 < (c₂ * m)⁻¹ := by positivity
  constructor
  · refine le_trans ?_ (h₃ L ((le_max_left _ _).trans hL) u hu Ω P a ha)
    calc _ ≤ (c₂ * m) / L ^ 3 := by
          gcongr
          exact inv_le_of_inv_le₀ (by positivity) (by linarith)
      _ = c₂ / L ^ 2 * (m / L) := by field_simp
      _ ≤ _ := by gcongr; exact (hb L hL1).1
  · refine (h₁ φ μ hφ hd L hL0 u hu Ω P a ha ψ hψ hψc).2.trans ?_
    calc _ ≤ C₁ / L ^ 2 * (M / L) := by gcongr; exact (hb L hL1).2
      _ = (C₁ * M) / L ^ 3 := by field_simp
      _ ≤ _ := by gcongr; linarith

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
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have hI : 0 < |(2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ| := by positivity
  obtain ⟨c', L₀, hc', hL₀, h'⟩ := measure_abs_integral_zeroMeasure_sub_gt_le.{v} hφ C c ε hψ hψc
    (mul_pos hδ hI)
  refine ⟨c', L₀, hc', hL₀, fun L hL u hu Ω _ P a ha ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans
    (h' L hL u (h _ _ (hφ.scaled (hL₀.trans_le hL)) (hμ.scaled L) u hu) Ω P a ha)
  simp only [mem_ofPred_eq] at hω ⊢
  rwa [div_sub_one (abs_pos.1 hI), abs_div, lt_div_iff₀ hI] at hω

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
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨Cd', hD⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₁, hC₁, h₁⟩ := theorem1_2a.{v} Cd Cs
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  obtain ⟨ψ₁, ψ₂, s₁, k₁, s₂, k₂, hψ, i₁, i₂⟩ := exists_smooth_approx
    (fun R ↦ hD.measure_ball_lt_top 0 R) hU hUb hUμ (mul_pos Real.pi_pos hδ)
  set A := C₁ * (∫ z, |Δ ψ₁ z|) + C₁ * (∫ z, |Δ ψ₂ z|)
  have hA1 : 0 ≤ C₁ * (∫ z, |Δ ψ₁ z|) := by positivity
  have hA2 : 0 ≤ C₁ * (∫ z, |Δ ψ₂ z|) := by positivity
  refine ⟨2 * A / δ + 1, by positivity, fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have := ha.isProbabilityMeasure
  have hφL := hφ.scaled hL0
  have hE := h _ _ hφL (hμ.scaled L) u hu
  have hG := hE.isGAFSystem hφL
  have hpos : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hE.one_le; positivity) (hE.le_diag z)
  have h1 := h₁ φ μ hφ hμ L hL0 u hu Ω P a ha ψ₁ s₁ k₁
  have h2 := h₁ φ μ hφ hμ L hL0 u hu Ω P a ha ψ₂ s₂ k₂
  have hb : ∀ᵐ ω ∂P, linStat (gaf u a ω) L ψ₁ ≤ L⁻¹ * (zeroMeasure (gaf u a ω)).real U ∧
      L⁻¹ * (zeroMeasure (gaf u a ω)).real U ≤ linStat (gaf u a ω) L ψ₂ := by
    filter_upwards [ae_differentiable_gaf hG ha, ae_gaf_ne_zero hG ha (hpos 0)] with ω d1 d2
    have hf0 : gaf u a ω ≠ 0 := fun h ↦ d2 (by rw [h]; rfl)
    have : IsFiniteMeasureOnCompacts (zeroMeasure (gaf u a ω)) :=
      ⟨fun K hK ↦ zeroMeasure_lt_top d1 hf0 hK.isBounded⟩
    have j1 := s₁.continuous.integrable_of_hasCompactSupport (μ := zeroMeasure (gaf u a ω)) k₁
    have j2 := s₂.continuous.integrable_of_hasCompactSupport (μ := zeroMeasure (gaf u a ω)) k₂
    have j : Integrable (U.indicator (1 : ℂ → ℝ)) (zeroMeasure (gaf u a ω)) :=
      (integrable_indicator_iff hU.measurableSet).2
        (integrableOn_const (zeroMeasure_lt_top d1 hf0 hUb).ne)
    rw [← integral_indicator_one hU.measurableSet]
    simp only [linStat]
    constructor
    · exact mul_le_mul_of_nonneg_left (integral_mono j1 j fun z ↦ (hψ z).2.1) (inv_pos.2 hL0).le
    · exact mul_le_mul_of_nonneg_left (integral_mono j j2 fun z ↦ (hψ z).2.2.1) (inv_pos.2 hL0).le
  have hint : Integrable (fun ω ↦ L⁻¹ * (zeroMeasure (gaf u a ω)).real U) P := by
    refine h2.1.mono'
      ((aemeasurable_zeroMeasure hG hpos ha hU hUb).ennreal_toReal.const_mul _).aestronglyMeasurable
      ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    exact hω.2
  refine ⟨by simpa [hL0.ne'] using hint.const_mul L, ?_⟩
  have e1 := integral_mono_ae h1.1 hint (hb.mono fun ω h ↦ h.1)
  have e2 := integral_mono_ae hint h2.1 (hb.mono fun ω h ↦ h.2)
  have hAL : A / L ≤ δ / 2 := by
    rw [div_le_iff₀ hL0]
    have : 2 * A / δ ≤ L := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  have f1 : C₁ / L * (∫ z, |Δ ψ₁ z|) ≤ δ / 2 := le_trans (by
    rw [div_mul_eq_mul_div]; gcongr; linarith) hAL
  have f2 : C₁ / L * (∫ z, |Δ ψ₂ z|) ≤ δ / 2 := le_trans (by
    rw [div_mul_eq_mul_div]; gcongr; linarith) hAL
  have g1 := abs_le.1 (h1.2.trans f1)
  have g2 := abs_le.1 (h2.2.trans f2)
  have hp : (2 * Real.pi)⁻¹ * (Real.pi * δ) = δ / 2 := by field_simp
  have m1 := mul_le_mul_of_nonneg_left i₁ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  have m2 := mul_le_mul_of_nonneg_left i₂ (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  rw [mul_sub, hp] at m1
  rw [mul_add, hp] at m2
  rw [abs_le]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

/-- **Corollary 1.6 (b).**  See `corollary1_6a` for the condition `μ(∂U) = 0`. -/
theorem corollary1_6b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U / ((2 * Real.pi)⁻¹ * μ.real U) - 1|} ≤
        ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨Cd', hD⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have hUpos : 0 < μ.real U := by
    obtain ⟨z, hz⟩ := hUn
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
    obtain ⟨R, hR⟩ := hUb.subset_ball z
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hrU)))
      ((measure_mono hR).trans_lt (hD.measure_ball_lt_top z R)).ne
    exact hD.measure_ball_pos z hr
  have hI : 0 < (2 * Real.pi)⁻¹ * μ.real U := by positivity
  obtain ⟨c', L₀, hc', hL₀, h'⟩ := measure_abs_zeroMeasure_sub_gt_le.{v} hφ C c ε hU hUb hUμ
    (mul_pos hδ hI)
  refine ⟨c', L₀, hc', hL₀, fun L hL u hu Ω _ P a ha ↦ ?_⟩
  refine (measure_mono fun ω hω ↦ ?_).trans
    (h' L hL u (h _ _ (hφ.scaled (hL₀.trans_le hL)) (hμ.scaled L) u hu) Ω P a ha)
  simp only [mem_ofPred_eq] at hω ⊢
  rwa [div_sub_one hI.ne', abs_div, abs_of_pos hI, lt_div_iff₀ hI] at hω

/-- **Remark after Corollary 1.6.**  Almost sure convergence of the normalized number of zeros
in `U` along the integers. -/
theorem ae_tendsto_zeroMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {Cs : ℝ}
    {u : ℕ → ℕ → ℂ → ℂ}
    (hu : ∀ L : ℕ, 0 < L → IsFockSystem (fun z ↦ L * φ z) (scaled L μ) (u L) Cs)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → ℕ → Ω → ℂ}
    (ha : ∀ L : ℕ, 0 < L → IsGaussianSeq (a L) P)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * (zeroMeasure (gaf (u L) (a L) ω)).real U) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * μ.real U)) := by
  obtain ⟨Cd, hμ⟩ := hφ.doubling
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop,
      |(L : ℝ)⁻¹ * (zeroMeasure (gaf (u L) (a L) ω)).real U - (2 * Real.pi)⁻¹ * μ.real U| ≤
        1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨c', L₀, hc', -, h'⟩ := measure_abs_zeroMeasure_sub_gt_le.{v} hφ C c ε hU hUb hUμ
      (δ := 1 / ((k : ℝ) + 1)) (by positivity)
    set N := ⌈L₀⌉₊ + 1
    have hN : ∀ n : ℕ, L₀ ≤ ((n + N : ℕ) : ℝ) ∧ 0 < n + N := fun n ↦ by
      refine ⟨(Nat.le_ceil L₀).trans ?_, by omega⟩
      exact_mod_cast (by omega : ⌈L₀⌉₊ ≤ n + N)
    have hs : ∑' n : ℕ, P {ω | 1 / ((k : ℝ) + 1) < |((n + N : ℕ) : ℝ)⁻¹ *
        (zeroMeasure (gaf (u (n + N)) (a (n + N)) ω)).real U -
          (2 * Real.pi)⁻¹ * μ.real U|} ≠ ∞ := by
      have hsum : Summable fun n : ℕ ↦ Real.exp (-(c' * ((n + N : ℕ) : ℝ) ^ 2)) := by
        have hg : Summable fun n : ℕ ↦ Real.exp (-c') ^ n :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using hc')
        refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hg
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have h1 : (n : ℝ) ≤ ((n + N : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (by nlinarith [(hN n).2, Nat.le_add_right n N] : n ≤ (n + N) ^ 2)
        nlinarith
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(c' * ((n + N : ℕ) : ℝ) ^ 2)))) ?_ (tsum_le_tsum fun n ↦ ?_)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum]
        exact ENNReal.ofReal_ne_top
      · exact h' _ (hN n).1 _ (h _ _ (hφ.scaled (by exact_mod_cast (hN n).2)) (hμ.scaled _) _
          (hu _ (hN n).2)) Ω P _ (ha _ (hN n).2)
    filter_upwards [ae_eventually_notMem hs] with ω hω
    rw [← map_add_atTop_eq_nat N, eventually_map]
    filter_upwards [hω] with n hn
    exact not_lt.1 hn
  filter_upwards [ae_all_iff.2 key] with ω hω
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω k] with L hL
  exact (Real.dist_eq _ _).trans_lt (hL.trans_lt hk)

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
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, c, ε, h⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  have := tendstoInDistribution_integral_zeroMeasure hφ hμ hψ hψc hψ0 hL hLl
    (fun i ↦ h _ _ (hφ.scaled (hL i)) (hd.scaled (L i)) (u i) (hu i)) ha
  convert this using 3 with i ω
  rw [variance_linStat, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (hL i).le]
  simp only [linStat]
  rw [integral_const_mul, ← mul_sub, mul_div_mul_left _ _ (inv_ne_zero (hL i).ne')]

/-- **Theorem 1.8**, and the upper bound of **Theorem 1.9 (a)**: the hole probability is at most
`exp(-c L²)`. -/
theorem theorem1_8 {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (Cs : ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ c L₀ : ℝ, 0 < c ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | zeroMeasure (gaf u a ω) U = 0} ≤ ENNReal.ofReal (Real.exp (-(c * L ^ 2))) := by
  obtain ⟨z, hz⟩ := hUn
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
  -- a disc whose boundary has measure zero
  obtain ⟨Cd, hD⟩ := hφ.exists_isDoublingMeasure
  have : SFinite μ := by
    have : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos,
      hD.measure_ball_lt_top x 1⟩⟩
    infer_instance
  obtain ⟨s, ⟨hs, hsr⟩, hsμ⟩ := exists_null_frontier_thickening μ {z} hr
  rw [thickening_singleton] at hsμ
  obtain ⟨c, L₀, hc, hL₀, h⟩ := corollary1_6b.{v} hφ Cs (U := ball z s) isOpen_ball isBounded_ball
    (nonempty_ball.2 hs) hsμ
    (δ := 1 / 2) (by norm_num)
  refine ⟨c, L₀, hc, hL₀, fun L hL u hu Ω _ P a ha ↦ (measure_mono fun ω hω ↦ ?_).trans
    (h L hL u hu Ω P a ha)⟩
  have h0 : zeroMeasure (gaf u a ω) (ball z s) = 0 :=
    measure_mono_null ((ball_subset_ball hsr.le).trans hrU) hω
  simp only [mem_ofPred_eq, measureReal_def, h0]
  norm_num

/-- **Theorem 1.9 (a)**, lower bound: the exponent `τ` depends only on the doubling constant. -/
theorem theorem1_9a (Cd : ℝ≥0) : ∃ τ : ℝ, 2 ≤ τ ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (Cs : ℝ) (U : Set ℂ), Bornology.IsBounded U →
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ τ))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} :=
  exists_exp_neg_rpow_le_measure_hole Cd

/-- **Theorem 1.9 (b)**, lower bound: if the reproducing kernels have fast `L²` off-diagonal decay,
then the exponent is `2`. -/
theorem theorem1_9b {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (Cs : ℝ) {U : Set ℂ} (hUb : Bornology.IsBounded U) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ 2))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} :=
  exists_exp_neg_sq_le_measure_hole hφ hK hfast Cs hUb

/-- The hypothesis of the two following theorems holds for an explicit measure. -/
theorem isDoublingWeight_rpow_div_two {α : ℝ} (hα : 0 < α) :
    IsDoublingWeight (fun z : ℂ ↦ ‖z‖ ^ α / 2)
      (ENNReal.ofReal (1 / 2) • densityMeasure fun z ↦ α ^ 2 * ‖z‖ ^ (α - 2)) := by
  have h := (isDoublingWeight_rpow hα).const_mul (c := 1 / 2) (by norm_num)
  have e : (fun z : ℂ ↦ ‖z‖ ^ α / 2) = fun z ↦ 1 / 2 * ‖z‖ ^ α := by ext z; ring
  rw [e]
  exact h

/-- **Appendix A.**  For `φ(z) = |z|^α / 2`, `α > 0`, the reproducing kernels have fast `L²`
off-diagonal decay.  Here `R` and `L₀` depend on `z₀`, as in the proof in the paper; the uniformity
in `z₀` asserted there is not proved. -/
theorem hasFastDecay_rpow {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {K : ℝ → ℂ → ℂ → ℂ}
    (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (K L)) :
    HasFastDecay (fun z ↦ ‖z‖ ^ α / 2) μ K :=
  hasFastDecay_rpow' hα hφ hK

/-- **Appendix A.**  For `φ(z) = |z|^α / 2`, `α > 0`, the functions `(L^{1/α} z)ⁿ / c_{αn}` are an
orthonormal basis of the Fock space of `L φ`, with `c_{αn} ≃ Γ(2n/α + 1)^{1/2}` independent
of `L`. -/
theorem isFockBasis_rpow {α : ℝ} (hα : 0 < α) {μ : Measure ℂ}
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, C⁻¹ * √(Real.Gamma (2 * n / α + 1)) ≤ c n ∧
        c n ≤ C * √(Real.Gamma (2 * n / α + 1))) ∧
      ∀ L : ℝ, 0 < L → IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
        fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n / (c n : ℂ) :=
  isFockBasis_rpow' hα hφ

end RandomZeros
