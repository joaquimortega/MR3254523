/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Basic
public import RandomZeros.System.Hilbert
public import RandomZeros.System.Vector

/-!
# Systems of functions that expand the Fock space, and their covariance kernel

An orthonormal basis and a frame of `F²_φ` have two properties in common: `‖∑ bₙ uₙ‖² ≤ B ∑ |bₙ|²`,
and every `f ∈ F²_φ` is `∑ bₙ uₙ` with `∑ |bₙ|² ≤ B ‖f‖²`.  Everything about the size of
`K(z, z) = ∑ |uₙ(z)|²` follows from them (Propositions 2.9 and 2.13, parts (b), (c), (d)).

The Hilbert space tools are in `RandomZeros.System.Vector` (`z ↦ (uₙ(z))ₙ ∈ ℓ²`) and
`RandomZeros.System.Hilbert` (`Δ log ‖A‖²` and the extremal problems).

The estimates used by the rest of the paper are collected in `HasKernelEstimates`.

## Implementation notes

* SIMPLIFICATION: the sum `∑ bₙ uₙ` of `IsFockExpansion.memFockSpace_tsum` is defined pointwise and
  is entire because `z ↦ (uₙ(z))ₙ` is holomorphic in `ℓ²`; Fatou's lemma gives the bound of its
  norm, and completeness of `F²_φ` is not used.
* The estimates of `one_sub_corr_bounds` and `laplacian_log_covKernel_bounds` that divide by a
  holomorphic `e^H` near `z` are both in the private lemma `exists_local_bound`.
* The test functions of those two lower bounds are built in the private lemmas
  `exists_zero_deriv_one` and `exists_zero_min_qdist`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Laplacian

public section

namespace RandomZeros

/-- `(uₙ)` expands `F²_φ` with constant `B`: `‖∑ bₙ uₙ‖² ≤ B ∑ |bₙ|²` for finite sums, and every
`f ∈ F²_φ` is a sum `∑ bₙ uₙ` with `∑ |bₙ|² ≤ B ‖f‖²`. -/
structure IsFockExpansion (φ : ℂ → ℝ) (μ : Measure ℂ) (u : ℕ → ℂ → ℂ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  memFockSpace : ∀ n, MemFockSpace φ μ (u n)
  fockNormSq_sum_le : ∀ (s : Finset ℕ) (b : ℕ → ℂ),
    fockNormSq φ μ (fun z ↦ ∑ n ∈ s, b n * u n z) ≤ B * ∑ n ∈ s, ‖b n‖ ^ 2
  exists_expansion : ∀ f, MemFockSpace φ μ f → ∃ b : ℕ → ℂ, Summable (fun n ↦ ‖b n‖ ^ 2) ∧
    ∑' n, ‖b n‖ ^ 2 ≤ B * fockNormSq φ μ f ∧ ∀ z, HasSum (fun n ↦ b n * u n z) (f z)

/-- The hypotheses under which `∑ aₙ uₙ` is a Gaussian analytic function: the `uₙ` are entire and
`∑ |uₙ|²` is bounded on compact sets. -/
structure IsGAFSystem (u : ℕ → ℂ → ℂ) : Prop where
  differentiable : ∀ n, Differentiable ℂ (u n)
  exists_bound : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M

/-- The normalized covariance `θ(z, w) = K(z, w) / (K(z, z) K(w, w))^{1/2}`. -/
@[expose] noncomputable def corr (u : ℕ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  covKernel u z w / (√((covKernel u z z).re * (covKernel u w w).re) : ℂ)

/-- The estimates of the covariance kernel that the proofs about zeros use, with constants `C`, `c`,
`ε`: size on the diagonal, off-diagonal decay, and `1 - |θ(z, w)|² ≃ min(1, |z - w| / ρ(z))²`. -/
structure HasKernelEstimates (φ : ℂ → ℝ) (μ : Measure ℂ) (u : ℕ → ℂ → ℂ) (C c ε : ℝ) :
    Prop where
  one_le : 1 ≤ C
  pos_c : 0 < c
  pos_ε : 0 < ε
  differentiable : ∀ n, Differentiable ℂ (u n)
  summable : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2
  le_diag : ∀ z, C⁻¹ * Real.exp (2 * φ z) ≤ (covKernel u z z).re
  diag_le : ∀ z, (covKernel u z z).re ≤ C * Real.exp (2 * φ z)
  norm_corr_le : ∀ z w, ‖corr u z w‖ ≤ C * Real.exp (-(c * phiDist μ z w ^ ε))
  le_one_sub : ∀ z w, C⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2
  one_sub_le : ∀ z w, 1 - ‖corr u z w‖ ^ 2 ≤ C * qdist μ z w ^ 2

section Algebra

variable {u : ℕ → ℂ → ℂ}

/-- For a system of this kind `∑ |uₙ(z)|²` converges at every point. -/
theorem IsGAFSystem.summable (hu : IsGAFSystem u) (z : ℂ) : Summable fun n ↦ ‖u n z‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hu.exists_bound ‖z‖
  exact summable_of_sum_le (fun _ ↦ by positivity) (hM z (by simp))

/-- `z ↦ (uₙ(z))ₙ` is holomorphic with values in `ℓ²`. -/
private theorem IsGAFSystem.differentiable_kernelVec (hu : IsGAFSystem u) :
    Differentiable ℂ (kernelVec hu.summable) :=
  RandomZeros.differentiable_kernelVec hu.differentiable hu.exists_bound hu.summable

/-- `∑ bₙ uₙ` with `b ∈ ℓ²` can be differentiated term by term. -/
private theorem IsGAFSystem.hasDerivAt_tsum_mul (hu : IsGAFSystem u) {b : ℕ → ℂ}
    (hb : Summable fun n ↦ ‖b n‖ ^ 2) (z : ℂ) :
    HasDerivAt (fun ζ ↦ ∑' n, b n * u n ζ)
        (inner ℂ (conjVec hb) (deriv (kernelVec hu.summable) z)) z ∧
      inner ℂ (conjVec hb) (deriv (kernelVec hu.summable) z) = ∑' n, b n * deriv (u n) z :=
  RandomZeros.hasDerivAt_tsum_mul hu.differentiable hu.exists_bound hu.summable hb z

/-- The covariance kernel is continuous. -/
theorem IsGAFSystem.continuous_covKernel (hu : IsGAFSystem u) :
    Continuous fun p : ℂ × ℂ ↦ covKernel u p.1 p.2 := by
  simp only [covKernel_eq_inner hu.summable]
  have := hu.differentiable_kernelVec.continuous
  fun_prop

/-- The series `∑ uₙ(z) conj uₙ(w)` converges. -/
theorem summable_mul_conj (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    Summable fun n ↦ u n z * conj (u n w) := by
  refine Summable.of_norm_bounded (((hu z).add (hu w)).div_const 2) fun n ↦ ?_
  rw [norm_mul, RCLike.norm_conj]
  linarith [two_mul_le_add_sq ‖u n z‖ ‖u n w‖]

/-- `K(z, z) = ∑ |uₙ(z)|²`. -/
theorem covKernel_self (z : ℂ) : covKernel u z z = ((∑' n, ‖u n z‖ ^ 2 : ℝ) : ℂ) := by
  rw [covKernel, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by
    rw [Complex.mul_conj']
    push_cast
    rfl

/-- The covariance kernel of a system with the kernel estimates is a Gaussian analytic
function system. -/
theorem HasKernelEstimates.isGAFSystem {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {C c ε : ℝ}
    (hφ : IsDoublingWeight φ μ) (hu : HasKernelEstimates φ μ u C c ε) : IsGAFSystem u := by
  refine ⟨hu.differentiable, fun R ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hφ.continuous.continuousOn
  refine ⟨C * Real.exp (2 * M), fun z hz s ↦ ?_⟩
  have h1 : (covKernel u z z).re = ∑' n, ‖u n z‖ ^ 2 := by
    rw [covKernel_self, Complex.ofReal_re]
  have h2 : φ z ≤ M := hM (mem_image_of_mem _ hz)
  have := zero_le_one.trans hu.one_le
  calc ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ (covKernel u z z).re :=
        h1 ▸ (hu.summable z).sum_le_tsum s fun _ _ ↦ sq_nonneg _
    _ ≤ C * Real.exp (2 * φ z) := hu.diag_le z
    _ ≤ C * Real.exp (2 * M) := by gcongr

/-- The kernel estimates imply that the covariance kernel is positive on the diagonal. -/
theorem HasKernelEstimates.covKernel_self_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ}
    {C c ε : ℝ} (hu : HasKernelEstimates φ μ u C c ε) (z : ℂ) : 0 < (covKernel u z z).re :=
  lt_of_lt_of_le (by have := hu.one_le; positivity) (hu.le_diag z)

/-- The covariance kernel is Hermitian. -/
theorem conj_covKernel (z w : ℂ) : conj (covKernel u z w) = covKernel u w z := by
  rw [covKernel, covKernel, Complex.conj_tsum]
  exact tsum_congr fun n ↦ by simp [mul_comm]

/-- `|θ(z, w)| ≤ 1`. -/
theorem norm_corr_le_one (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    ‖corr u z w‖ ≤ 1 := by
  rw [corr, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    re_covKernel_self hu, re_covKernel_self hu, covKernel_eq_inner hu, ← mul_pow,
    Real.sqrt_sq (by positivity)]
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [mul_comm]
  exact norm_inner_le_norm _ _

/-- `θ(z, z) = 1` where `K(z, z) > 0`. -/
theorem corr_self {z : ℂ} (hz : 0 < (covKernel u z z).re) : corr u z z = 1 := by
  rw [corr, Real.sqrt_mul_self hz.le]
  rw [covKernel_self, Complex.ofReal_re] at hz ⊢
  exact div_self (Complex.ofReal_ne_zero.2 hz.ne')

/-- The matrix `(θ(zᵢ, zⱼ))` is positive semidefinite. -/
theorem posSemidef_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {ι : Type*}
    (z : ι → ℂ) : (Matrix.of fun i j ↦ corr u (z i) (z j)).PosSemidef := by
  have h := (Matrix.posSemidef_gram ℂ fun i ↦
    ((‖kernelVec hu (z i)‖⁻¹ : ℝ) : ℂ) • kernelVec hu (z i)).transpose
  convert h using 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.gram_apply, inner_smul_left, inner_smul_right, conj_ofReal,
    ← covKernel_eq_inner hu, Matrix.of_apply, corr, re_covKernel_self hu, re_covKernel_self hu,
    ← mul_pow, Real.sqrt_sq (by positivity)]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The matrix `(K(zᵢ, zⱼ))` is positive semidefinite. -/
theorem posSemidef_covKernel (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {ι : Type*}
    (z : ι → ℂ) : (Matrix.of fun i j ↦ covKernel u (z i) (z j)).PosSemidef := by
  convert (Matrix.posSemidef_gram ℂ fun i ↦ kernelVec hu (z i)).transpose using 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.gram_apply, ← covKernel_eq_inner hu, Matrix.of_apply]

/-- The kernel is analytic in the first variable. -/
theorem differentiable_covKernel (hu : IsGAFSystem u) (w : ℂ) :
    Differentiable ℂ fun z ↦ covKernel u z w := by
  simp only [covKernel_eq_inner hu.summable]
  exact (innerSL ℂ (kernelVec hu.summable w)).differentiable.comp hu.differentiable_kernelVec

/-- `K(z, z) (1 - |θ(z, w)|²)` is the squared distance of `(uₙ(z))ₙ` to the line spanned by
`(uₙ(w))ₙ`. -/
private theorem mul_one_sub_norm_corr_sq (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    (covKernel u z z).re * (1 - ‖corr u z w‖ ^ 2) =
      ‖kernelVec hu z‖ ^ 2 -
        ‖(inner ℂ (kernelVec hu w) (kernelVec hu z) : ℂ)‖ ^ 2 / ‖kernelVec hu w‖ ^ 2 := by
  have e : ‖corr u z w‖ ^ 2 = ‖(inner ℂ (kernelVec hu w) (kernelVec hu z) : ℂ)‖ ^ 2 /
      (‖kernelVec hu z‖ ^ 2 * ‖kernelVec hu w‖ ^ 2) := by
    rw [corr, norm_div, div_pow, ← covKernel_eq_inner hu, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, re_covKernel_self hu, re_covKernel_self hu, Real.sq_sqrt (by positivity)]
  rw [e, re_covKernel_self hu]
  rcases eq_or_ne (kernelVec hu z) 0 with h | h
  · simp [h]
  · have : ‖kernelVec hu z‖ ≠ 0 := norm_ne_zero_iff.2 h
    rcases eq_or_ne (kernelVec hu w) 0 with h' | h'
    · simp [h']
    · have : ‖kernelVec hu w‖ ≠ 0 := norm_ne_zero_iff.2 h'
      field_simp

/-- The two extremal characterizations: `K(z, z) (1 - |θ(z, w)|²)` is at least `|f(z)|²` for every
`f = ∑ bₙ uₙ` with `f(w) = 0` and `∑ |bₙ|² ≤ 1`. -/
theorem norm_sq_le_mul_one_sub_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {b : ℕ → ℂ}
    (hb : Summable fun n ↦ ‖b n‖ ^ 2) {z w : ℂ} (hw : ∑' n, b n * u n w = 0) :
    ‖∑' n, b n * u n z‖ ^ 2 ≤
      (∑' n, ‖b n‖ ^ 2) * ((covKernel u z z).re * (1 - ‖corr u z w‖ ^ 2)) := by
  rw [mul_one_sub_norm_corr_sq hu, ← norm_conjVec hb]
  have h := extremal_le (kernelVec hu w) (kernelVec hu z) (conjVec hb) (by
    rw [inner_conjVec]
    exact hw)
  rwa [inner_conjVec] at h

/-- The extremal value `K(z, z) (1 - |θ(z, w)|²)` is attained. -/
theorem exists_mul_one_sub_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    ∃ b : ℕ → ℂ, (Summable fun n ↦ ‖b n‖ ^ 2) ∧ ∑' n, ‖b n‖ ^ 2 ≤ 1 ∧
      ∑' n, b n * u n w = 0 ∧
      ‖∑' n, b n * u n z‖ ^ 2 = (covKernel u z z).re * (1 - ‖corr u z w‖ ^ 2) := by
  obtain ⟨c, h1, h2, h3⟩ := extremal_exists (kernelVec hu w) (kernelVec hu z)
  obtain ⟨b, hb, rfl⟩ := exists_conjVec c
  rw [inner_conjVec] at h2 h3
  refine ⟨b, hb, ?_, h2, ?_⟩
  · rw [← norm_conjVec hb]
    exact pow_le_one₀ (norm_nonneg _) h1
  · rw [mul_one_sub_norm_corr_sq hu, ← h3]
    rfl

/-- The Laplacian of `log K(z, z)` as an extremal problem:
`Δ log K(z, z) = 4 max {|f'(z)|² : f(z) = 0} / K(z, z)`. -/
theorem laplacian_log_covKernel (hu : IsGAFSystem u) {z : ℂ} (hz : 0 < (covKernel u z z).re) :
    IsGreatest {x : ℝ | ∃ b : ℕ → ℂ, (Summable fun n ↦ ‖b n‖ ^ 2) ∧ ∑' n, ‖b n‖ ^ 2 ≤ 1 ∧
        ∑' n, b n * u n z = 0 ∧
        x = 4 * ‖∑' n, b n * deriv (u n) z‖ ^ 2 / (covKernel u z z).re}
      (Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z) := by
  have hK : ∀ ζ, (covKernel u ζ ζ).re = ‖kernelVec hu.summable ζ‖ ^ 2 :=
    re_covKernel_self hu.summable
  simp only [hK] at hz ⊢
  set U := kernelVec hu.summable
  have h0 : U z ≠ 0 := fun h ↦ by simp [h] at hz
  have hn : ‖U z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have e : Δ (fun ζ ↦ Real.log (‖U ζ‖ ^ 2)) z = 4 * (‖deriv U z‖ ^ 2 -
      ‖(inner ℂ (U z) (deriv U z) : ℂ)‖ ^ 2 / ‖U z‖ ^ 2) / ‖U z‖ ^ 2 := by
    have hd : Differentiable ℂ U := hu.differentiable_kernelVec
    rw [laplacian_log_norm_sq hd h0]
    field_simp
  have hi : ∀ {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2),
      inner ℂ (conjVec hb) (deriv U z) = ∑' n, b n * deriv (u n) z := fun hb ↦
    (hu.hasDerivAt_tsum_mul hb z).2
  have hv : ∀ {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2),
      inner ℂ (conjVec hb) (U z) = ∑' n, b n * u n z := fun hb ↦ inner_conjVec hb _
  rw [e]
  constructor
  · obtain ⟨c, h1, h2, h3⟩ := extremal_exists (U z) (deriv U z)
    obtain ⟨b, hb, rfl⟩ := exists_conjVec c
    rw [hi] at h3
    rw [hv] at h2
    refine ⟨b, hb, ?_, h2, by rw [h3]⟩
    rw [← norm_conjVec hb]
    exact pow_le_one₀ (norm_nonneg _) h1
  · rintro x ⟨b, hb, h1, h2, rfl⟩
    have h := extremal_le (U z) (deriv U z) (conjVec hb) (by rw [hv]; exact h2)
    rw [hi, norm_conjVec, ← norm_orth_sq] at h
    rw [← norm_orth_sq]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
    exact h.trans (mul_le_of_le_one_left (sq_nonneg _) h1)

end Algebra

section Estimates

variable (Cd : ℝ≥0) (B : ℝ)

/-- A uniform constant for the point evaluations bounds `∑ |uₙ(z)|²`. -/
private theorem sum_sq_le_of_eval {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {B C₀ : ℝ}
    (hu : IsFockExpansion φ μ u B) (hC₀ : 0 ≤ C₀)
    (heval : ∀ f, MemFockSpace φ μ f → ∀ z,
      ‖f z‖ ^ 2 ≤ C₀ * Real.exp (2 * φ z) * fockNormSq φ μ f)
    (z : ℂ) (s : Finset ℕ) : ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ C₀ * B * Real.exp (2 * φ z) := by
  set S := ∑ n ∈ s, ‖u n z‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := zero_le_one.trans hu.one_le
  have hF : MemFockSpace φ μ fun ζ ↦ ∑ n ∈ s, conj (u n z) * u n ζ :=
    MemFockSpace.sum s fun n _ ↦ (hu.memFockSpace n).const_mul _
  have hFz : ∑ n ∈ s, conj (u n z) * u n z = (S : ℂ) := by
    rw [hS]
    push_cast
    exact Finset.sum_congr rfl fun n _ ↦ Complex.conj_mul' _
  have h1 := heval _ hF z
  rw [hFz, Complex.norm_real, Real.norm_of_nonneg hS0] at h1
  have h2 := hu.fockNormSq_sum_le s fun n ↦ conj (u n z)
  simp only [RCLike.norm_conj, ← hS] at h2
  have h3 : S * S ≤ (C₀ * B * Real.exp (2 * φ z)) * S := by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ C₀ * Real.exp (2 * φ z) * (B * S) := h1.trans (by gcongr)
      _ = _ := by ring
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right h3 h

/-- A system that expands `F²_φ` satisfies the hypotheses of a Gaussian analytic function. -/
private theorem IsFockExpansion.isGAFSystem {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {B : ℝ}
    (hφ : IsDoublingWeight φ μ) (hu : IsFockExpansion φ μ u B) : IsGAFSystem u := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C₀, hC₀, heval⟩ := norm_sq_le_fockNormSq Cd
  refine ⟨fun n ↦ (hu.memFockSpace n).1, fun R ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hφ.continuous.continuousOn
  refine ⟨C₀ * B * Real.exp (2 * M), fun z hz s ↦ ?_⟩
  have h2 : φ z ≤ M := hM (mem_image_of_mem _ hz)
  have hB : 0 ≤ B := zero_le_one.trans hu.one_le
  exact (sum_sq_le_of_eval hu hC₀.le (heval φ μ hφ hd) z s).trans (by gcongr)

/-- An infinite sum `∑ bₙ uₙ` with `∑ |bₙ|² ≤ 1` is in the Fock space, with norm at most `B`. -/
theorem IsFockExpansion.memFockSpace_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {B : ℝ}
    (hφ : IsDoublingWeight φ μ) (hu : IsFockExpansion φ μ u B) {b : ℕ → ℂ}
    (hb : Summable fun n ↦ ‖b n‖ ^ 2) :
    (∀ z, Summable fun n ↦ b n * u n z) ∧ MemFockSpace φ μ (fun z ↦ ∑' n, b n * u n z) ∧
      fockNormSq φ μ (fun z ↦ ∑' n, b n * u n z) ≤ B * ∑' n, ‖b n‖ ^ 2 := by
  have hg := hu.isGAFSystem hφ
  have hsum : ∀ z, Summable fun n ↦ b n * u n z := fun z ↦ by
    refine Summable.of_norm_bounded ((hb.add (hg.summable z)).div_const 2) fun n ↦ ?_
    rw [norm_mul]
    linarith [two_mul_le_add_sq ‖b n‖ ‖u n z‖]
  set g := fun z ↦ ∑' n, b n * u n z
  have hgd : Differentiable ℂ g := fun z ↦ (hg.hasDerivAt_tsum_mul hb z).1.differentiableAt
  set S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, b n * u n z
  have hSmem : ∀ N, MemFockSpace φ μ (S N) := fun N ↦
    MemFockSpace.sum _ fun n _ ↦ (hu.memFockSpace n).const_mul _
  set I := B * ∑' n, ‖b n‖ ^ 2
  have hI0 : 0 ≤ I :=
    mul_nonneg (zero_le_one.trans hu.one_le) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hφc := hφ.continuous
  have hbound : ∀ N, fockNormSq φ μ (S N) ≤ I := fun N ↦
    (hu.fockNormSq_sum_le _ _).trans (mul_le_mul_of_nonneg_left
      (hb.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (zero_le_one.trans hu.one_le))
  have hFatou : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) ∂sigmaMeasure μ ≤
      ENNReal.ofReal I := by
    have hlim : ∀ z, liminf (fun N ↦ ENNReal.ofReal (‖S N z‖ ^ 2 * Real.exp (-2 * φ z))) atTop =
        ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-2 * φ z)) := fun z ↦
      (ENNReal.tendsto_ofReal
        (((hsum z).hasSum.tendsto_sum_nat.norm.pow 2).mul_const _)).liminf_eq
    simp only [← hlim]
    refine (lintegral_liminf_le fun N ↦ ?_).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun N ↦ ?_))
    · have := (hSmem N).1.continuous
      exact (by fun_prop :
        Continuous fun z ↦ ‖S N z‖ ^ 2 * Real.exp (-2 * φ z)).measurable.ennreal_ofReal
    · rw [(hSmem N).lintegral_eq hφc]
      exact ENNReal.ofReal_le_ofReal (hbound N)
  obtain ⟨hmem, hn⟩ := memFockSpace_of_lintegral_le hφc hgd hI0 hFatou
  exact ⟨hsum, hmem, hn⟩

/-- **Proposition 2.13 (b).** -/
theorem covKernel_self_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z, (Summable fun n ↦ ‖u n z‖ ^ 2) ∧
      C⁻¹ * Real.exp (2 * φ z) ≤ (covKernel u z z).re ∧
        (covKernel u z z).re ≤ C * Real.exp (2 * φ z) := by
  obtain ⟨C₀, hC₀, heval⟩ := norm_sq_le_fockNormSq Cd
  obtain ⟨M, C₂, _, _, hdecay⟩ := memFockSpace_of_decay Cd
  obtain ⟨Cp, _, hpeak⟩ := appendix_peak Cd M
  set C := max 1 (max (C₀ * B) (B * (C₂ * Cp ^ 2)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have : 0 < C := one_pos.trans_le hC1
  refine ⟨C, hC1, fun φ μ hφ hd u hu z ↦ ?_⟩
  have hg := hu.isGAFSystem hφ
  have hB : 0 < B := one_pos.trans_le hu.one_le
  have hK : (covKernel u z z).re = ‖kernelVec hg.summable z‖ ^ 2 := re_covKernel_self hg.summable z
  refine ⟨hg.summable z, ?_, ?_⟩
  swap
  · rw [covKernel_self, Complex.ofReal_re]
    refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    refine (sum_sq_le_of_eval hu hC₀.le (heval φ μ hφ hd) z s).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨P, hPd, hP1, hPb⟩ := hpeak φ μ hφ hd z
  obtain ⟨hPmem, hPn⟩ := hdecay φ μ hφ hd P z (Cp * Real.exp (-φ z)) hPd fun ζ ↦ by
    refine (hPb ζ).trans_eq ?_
    rw [qdist, dist_comm z ζ, sub_eq_add_neg, Real.exp_add]
    ring
  obtain ⟨b, hb, hbn, hbs⟩ := hu.exists_expansion P hPmem
  have h1 : 1 ≤ (∑' n, ‖b n‖ ^ 2) * (covKernel u z z).re := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (conjVec hb) (kernelVec hg.summable z)
    rw [inner_conjVec] at h
    change ‖∑' n, b n * u n z‖ ≤ _ at h
    rw [(hbs z).tsum_eq, hP1, norm_one] at h
    have h2 := pow_le_pow_left₀ zero_le_one h 2
    rwa [one_pow, mul_pow, norm_conjVec, ← hK] at h2
  have h2 : ∑' n, ‖b n‖ ^ 2 ≤ C * Real.exp (-φ z) ^ 2 := by
    calc ∑' n, ‖b n‖ ^ 2 ≤ B * fockNormSq φ μ P := hbn
      _ ≤ B * (C₂ * (Cp * Real.exp (-φ z)) ^ 2) := by gcongr
      _ = B * (C₂ * Cp ^ 2) * Real.exp (-φ z) ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)
  have h3 : 1 ≤ C * Real.exp (-φ z) ^ 2 * (covKernel u z z).re :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (hK ▸ sq_nonneg _))
  have e : C⁻¹ * Real.exp (2 * φ z) * (C * Real.exp (-φ z) ^ 2) = 1 := by
    rw [two_mul, Real.exp_add, Real.exp_neg]
    field_simp
  refine le_of_mul_le_mul_right ?_ (show 0 < C * Real.exp (-φ z) ^ 2 by positivity)
  rw [e, mul_comm (covKernel u z z).re]
  exact h3

/-- Functions of the unit ball of `F²_φ` (of radius `√B`) at the scale `ρ`: a Lipschitz estimate at
a zero, and a bound for the derivative at a zero. -/
private theorem exists_local_bound (Cd : ℝ≥0) (B : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ f, MemFockSpace φ μ f → fockNormSq φ μ f ≤ B → ∀ z,
      (∀ w, f w = 0 → dist z w < massRadius μ z / 2 →
        ‖f z‖ ≤ C * Real.exp (φ z) * dist z w / massRadius μ z) ∧
      (f z = 0 → ‖deriv f z‖ ≤ C * Real.exp (φ z) / massRadius μ z) := by
  obtain ⟨C₀, hC₀, heval⟩ := norm_sq_le_fockNormSq Cd
  obtain ⟨A, -, hH⟩ := lemma13_holomorphic Cd 1
  set M := √(C₀ * max B 1) * Real.exp A with hMdef
  have hM : 0 < M := by positivity
  refine ⟨2 * M, by positivity, fun φ μ hφ hd f hf hfn z ↦ ?_⟩
  have hρ : 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos z
  set ρ := massRadius μ z with hρdef
  obtain ⟨H, hHd, hH0, hHA⟩ := hH φ μ hφ hd z
  rw [rhoBall, one_mul, ← hρdef] at hHd hHA
  set g := fun ζ ↦ f ζ * Complex.exp (-H ζ) with hg
  have hgd : DifferentiableOn ℂ g (ball z ρ) := hf.1.differentiableOn.mul hHd.neg.cexp
  have hgb : ∀ ζ ∈ ball z ρ, ‖g ζ‖ ≤ M * Real.exp (φ z) := by
    intro ζ hζ
    have h1 : ‖f ζ‖ ≤ √(C₀ * max B 1) * Real.exp (φ ζ) := by
      have e : (√(C₀ * max B 1) * Real.exp (φ ζ)) ^ 2 =
          C₀ * Real.exp (2 * φ ζ) * max B 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), two_mul, Real.exp_add]
        ring
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [e]
      exact (heval φ μ hφ hd f hf ζ).trans (by
        gcongr
        exact hfn.trans (le_max_left _ _))
    have h2 := (abs_le.1 (hHA ζ hζ)).2
    rw [hg]
    simp only [norm_mul, Complex.norm_exp, neg_re]
    calc ‖f ζ‖ * Real.exp (-(H ζ).re)
        ≤ √(C₀ * max B 1) * Real.exp (φ ζ) * Real.exp (-(H ζ).re) := by gcongr
      _ = √(C₀ * max B 1) * Real.exp (φ ζ + -(H ζ).re) := by rw [Real.exp_add]; ring
      _ ≤ √(C₀ * max B 1) * Real.exp (A + φ z) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.sqrt_nonneg _)
      _ = M * Real.exp (φ z) := by rw [Real.exp_add, hMdef]; ring
  have hsub : ∀ x ∈ ball z (ρ / 2), closedBall x (ρ / 2) ⊆ ball z ρ := fun x hx ↦
    closedBall_subset_ball' (by rw [mem_ball] at hx; linarith)
  have hder : ∀ x ∈ ball z (ρ / 2), ‖deriv g x‖ ≤ 2 * M * Real.exp (φ z) / ρ := by
    intro x hx
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := x) (half_pos hρ)
      (hgd.diffContOnCl_ball (hsub x hx)) (C := M * Real.exp (φ z))
      (fun y hy ↦ hgb y (hsub x hx (sphere_subset_closedBall hy)))
    exact h.trans_eq (by field_simp)
  have hgat : ∀ x ∈ ball z (ρ / 2), DifferentiableAt ℂ g x := fun x hx ↦
    hgd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
  have hz : z ∈ ball z (ρ / 2) := mem_ball_self (half_pos hρ)
  have hgz : g z = f z := by simp [hg, hH0]
  constructor
  · intro w hfw hw
    have hwb : w ∈ ball z (ρ / 2) := by rwa [mem_ball, dist_comm]
    have h := (convex_ball z (ρ / 2)).norm_image_sub_le_of_norm_deriv_le hgat hder hwb hz
    have hgw : g w = 0 := by simp [hg, hfw]
    rw [hgw, sub_zero, hgz, ← dist_eq_norm] at h
    exact h.trans_eq (by ring)
  · intro hfz
    have hHz : DifferentiableAt ℂ H z :=
      hHd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have e : deriv g z = deriv f z := by
      have h := (hf.1 z).hasDerivAt.mul hHz.hasDerivAt.neg.cexp
      simp only [Pi.neg_apply, hfz, hH0, neg_zero, Complex.exp_zero, mul_one, zero_mul,
        add_zero] at h
      exact h.deriv
    exact e ▸ hder z hz

/-- A function of `F²_φ` with `f(z) = 0`, `f'(z) = 1` and `‖f‖ ≤ C ρ(z) e^{-φ(z)}`. -/
private theorem exists_zero_deriv_one (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ z,
      ∃ f, MemFockSpace φ μ f ∧ f z = 0 ∧ deriv f z = 1 ∧
        fockNormSq φ μ f ≤ C * (massRadius μ z * Real.exp (-φ z)) ^ 2 := by
  obtain ⟨M, C₂, _, _, hdecay⟩ := memFockSpace_of_decay Cd
  obtain ⟨A, δ, γ, hA, -, -, _, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨Ca, hCa, hclaim⟩ := appendix_claim Cd (M + γ)
  have : 0 < A := one_pos.trans_le hA
  refine ⟨C₂ * (Ca * A) ^ 2, by positivity, fun φ μ hφ hd z ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ : 0 < massRadius μ z := hμ.massRadius_pos z
  obtain ⟨f, hfd, hf0, hf1, hfb⟩ := hclaim φ μ hφ hd z
  set ρ := massRadius μ z with hρdef
  have hdec : ∀ ζ, ‖f ζ‖ ≤ Ca * A * ρ * Real.exp (-φ z) * Real.exp (φ ζ) *
      (1 + qdist μ z ζ) ^ (-M) := by
    intro ζ
    have hρζ : 0 < massRadius μ ζ := hμ.massRadius_pos ζ
    have hq : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρ.le
    set T := 1 + qdist μ z ζ with hT
    have hT0 : 0 < T := by linarith
    have h1 : ρ ^ 2 / massRadius μ ζ ≤ A * ρ * T ^ γ := by
      rw [div_le_iff₀ hρζ, sq]
      have := mul_le_mul_of_nonneg_left (hcomp μ hμ z ζ).2 hρ.le
      rw [← hρdef, ← hT] at this
      linarith
    have h2 : 1 + dist ζ z / ρ = T := by rw [hT, qdist, dist_comm, ← hρdef]
    have h3 := hfb ζ
    rw [h2] at h3
    refine h3.trans ?_
    calc Ca * Real.exp (φ ζ - φ z) * (ρ ^ 2 / massRadius μ ζ) * T ^ (-(M + γ))
        ≤ Ca * Real.exp (φ ζ - φ z) * (A * ρ * T ^ γ) * T ^ (-(M + γ)) := by gcongr
      _ = Ca * A * ρ * Real.exp (-φ z) * Real.exp (φ ζ) * (T ^ γ * T ^ (-(M + γ))) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ = _ := by
          rw [← Real.rpow_add hT0]
          ring_nf
  obtain ⟨hfmem, hfn⟩ := hdecay φ μ hφ hd f z _ hfd hdec
  exact ⟨f, hfmem, hf0, hf1, hfn.trans_eq (by ring)⟩

/-- **Proposition 2.13 (c).** -/
theorem laplacian_log_covKernel_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z,
      C⁻¹ / massRadius μ z ^ 2 ≤ Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ∧
        Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ≤ C / massRadius μ z ^ 2 := by
  obtain ⟨Ck, hCk, hker⟩ := covKernel_self_bounds Cd B
  obtain ⟨Cl, hCl, hloc⟩ := exists_local_bound Cd B
  obtain ⟨C₂, hC₂, hzero⟩ := exists_zero_deriv_one Cd
  set Clow := B * C₂ * Ck with hClow
  set C := max 1 (max (4 * Cl ^ 2 * Ck) (Clow / 4))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC1, fun φ μ hφ hd u hu z ↦ ?_⟩
  have hg := hu.isGAFSystem hφ
  have hμ := hφ.isDoublingMeasure hd
  have hB : 0 < B := one_pos.trans_le hu.one_le
  have hρ : 0 < massRadius μ z := hμ.massRadius_pos z
  have : 0 < Ck := one_pos.trans_le hCk
  obtain ⟨-, hlo, hup⟩ := hker φ μ hφ hd u hu z
  have hKpos : 0 < (covKernel u z z).re := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨⟨b, hb, hb1, hbz, hmax⟩, hge⟩ := laplacian_log_covKernel hg hKpos
  constructor
  · obtain ⟨f, hfmem, hf0, hf1, hfn⟩ := hzero φ μ hφ hd z
    set ρ := massRadius μ z
    obtain ⟨c, hc, hcn, hcs⟩ := hu.exists_expansion f hfmem
    set N := B * (C₂ * (ρ * Real.exp (-φ z)) ^ 2) with hN
    have hN0 : 0 < N := by positivity
    have hcN : ∑' n, ‖c n‖ ^ 2 ≤ N := hcn.trans (mul_le_mul_of_nonneg_left hfn hB.le)
    have hcz : ∑' n, c n * u n z = 0 := (hcs z).tsum_eq.trans hf0
    have hcd : ∑' n, c n * deriv (u n) z = 1 := by
      have h := hg.hasDerivAt_tsum_mul hc z
      have e : (fun ζ ↦ ∑' n, c n * u n ζ) = f := funext fun ζ ↦ (hcs ζ).tsum_eq
      rw [← h.2, ← hf1, ← e]
      exact h.1.deriv.symm
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (((√N)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hsn : ‖s‖ ^ 2 = N⁻¹ := by
      rw [hs, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hN0.le]
    have hmul : ∀ v : ℕ → ℂ, ∑' n, s * c n * v n = s * ∑' n, c n * v n := fun v ↦ by
      rw [← tsum_mul_left]
      simp only [mul_assoc]
    have hnorm : ∀ n, ‖s * c n‖ ^ 2 = N⁻¹ * ‖c n‖ ^ 2 := fun n ↦ by
      rw [norm_mul, mul_pow, hsn]
    have hx := hge ⟨fun n ↦ s * c n, by simpa only [hnorm] using hc.mul_left _, by
      simp only [hnorm, tsum_mul_left]
      rwa [inv_mul_le_one₀ hN0], by rw [hmul, hcz, mul_zero], rfl⟩
    rw [hmul, hcd, mul_one, hsn] at hx
    refine le_trans ?_ hx
    have h1 : Clow / 4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : N * (covKernel u z z).re ≤ Clow * ρ ^ 2 := by
      calc N * (covKernel u z z).re ≤ N * (Ck * Real.exp (2 * φ z)) := by gcongr
        _ = Clow * ρ ^ 2 := by
            rw [hN, hClow, two_mul, Real.exp_add, Real.exp_neg]
            field_simp
    have h3 : N * (covKernel u z z).re ≤ 4 * C * ρ ^ 2 :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have : 0 < C := one_pos.trans_le hC1
    rw [show 4 * N⁻¹ / (covKernel u z z).re = 4 / (N * (covKernel u z z).re) by
      field_simp, show C⁻¹ / ρ ^ 2 = 4 / (4 * C * ρ ^ 2) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hN0 hKpos) h3
  · obtain ⟨-, hfmem, hfn⟩ := hu.memFockSpace_tsum hφ hb
    have hfn' : fockNormSq φ μ (fun ζ ↦ ∑' n, b n * u n ζ) ≤ B :=
      hfn.trans (mul_le_of_le_one_right hB.le hb1)
    have h := (hloc φ μ hφ hd _ hfmem hfn' z).2 hbz
    have hder : deriv (fun ζ ↦ ∑' n, b n * u n ζ) z = ∑' n, b n * deriv (u n) z :=
      (hg.hasDerivAt_tsum_mul hb z).1.deriv.trans (hg.hasDerivAt_tsum_mul hb z).2
    rw [hder] at h
    rw [hmax]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc 4 * ‖∑' n, b n * deriv (u n) z‖ ^ 2 / (covKernel u z z).re
        ≤ 4 * (Cl * Real.exp (φ z) / massRadius μ z) ^ 2 / (Ck⁻¹ * Real.exp (2 * φ z)) := by
          gcongr
      _ = 4 * Cl ^ 2 * Ck / massRadius μ z ^ 2 := by
          rw [two_mul (φ z), Real.exp_add]
          field_simp
      _ ≤ C / massRadius μ z ^ 2 := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)

/-- A function of `F²_φ` with `f(w) = 0`, `|f(z)| = min(1, |z - w| / ρ(z))` and
`‖f‖ ≤ C e^{-φ(z)}`. -/
private theorem exists_zero_min_qdist (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ z w,
      ∃ f, MemFockSpace φ μ f ∧ f w = 0 ∧ ‖f z‖ = min 1 (qdist μ z w) ∧
        fockNormSq φ μ f ≤ C * Real.exp (-φ z) ^ 2 := by
  obtain ⟨M, C₂, _, hC₂, hdecay⟩ := memFockSpace_of_decay Cd
  obtain ⟨Cp, _, hpeak⟩ := appendix_peak Cd (M + 1)
  refine ⟨C₂ * Cp ^ 2, by positivity, fun φ μ hφ hd z w ↦ ?_⟩
  have hρ : 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos z
  obtain ⟨P, hPd, hP1, hPb⟩ := hpeak φ μ hφ hd z
  set ρ := massRadius μ z with hρdef
  set m := max ρ (dist z w) with hm
  have hm0 : 0 < m := lt_of_lt_of_le hρ (le_max_left _ _)
  set f := fun ζ ↦ P ζ * ((ζ - w) / (m : ℂ)) with hf
  have hfd : Differentiable ℂ f := hPd.mul ((differentiable_id.sub_const w).div_const _)
  have hnorm : ∀ ζ, ‖f ζ‖ = ‖P ζ‖ * (dist ζ w / m) := fun ζ ↦ by
    rw [hf]
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le, dist_eq_norm]
  have hdec : ∀ ζ, ‖f ζ‖ ≤ Cp * Real.exp (-φ z) * Real.exp (φ ζ) *
      (1 + qdist μ z ζ) ^ (-M) := by
    intro ζ
    have hq' : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρ.le
    set T := 1 + qdist μ z ζ with hT
    have hT0 : 0 < T := by linarith
    have h1 : dist ζ w / m ≤ T := by
      rw [div_le_iff₀ hm0]
      have h2 : dist ζ z ≤ qdist μ z ζ * m := by
        have : qdist μ z ζ * ρ = dist ζ z := by
          rw [qdist, ← hρdef, dist_comm ζ z]
          field_simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hq'
      have h3 : dist z w ≤ m := le_max_right _ _
      rw [hT]
      linarith [dist_triangle ζ z w]
    have h2 : 1 + dist ζ z / ρ = T := by rw [hT, qdist, dist_comm, ← hρdef]
    have h3 := hPb ζ
    rw [h2] at h3
    rw [hnorm]
    calc ‖P ζ‖ * (dist ζ w / m)
        ≤ Cp * Real.exp (φ ζ - φ z) * T ^ (-(M + 1)) * T := by gcongr
      _ = Cp * Real.exp (-φ z) * Real.exp (φ ζ) * (T ^ (-(M + 1)) * T ^ (1 : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.rpow_one]
          ring
      _ = _ := by
          rw [← Real.rpow_add hT0]
          ring_nf
  obtain ⟨hfmem, hfn⟩ := hdecay φ μ hφ hd f z _ hfd hdec
  refine ⟨f, hfmem, by simp [hf], ?_, hfn.trans_eq (by ring)⟩
  rw [hnorm, hP1, norm_one, one_mul, qdist, ← hρdef]
  rcases le_total (dist z w) ρ with hle | hle
  · rw [hm, max_eq_left hle, min_eq_right ((div_le_one hρ).2 hle)]
  · rw [hm, max_eq_right hle, min_eq_left ((one_le_div hρ).2 hle), div_self (hρ.trans_le hle).ne']

/-- `1 - |θ(z, w)|² ≃ min(1, |z - w| / ρ(z))²`. -/
theorem one_sub_corr_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z w,
      C⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2 ∧
        1 - ‖corr u z w‖ ^ 2 ≤ C * qdist μ z w ^ 2 := by
  obtain ⟨Ck, hCk, hker⟩ := covKernel_self_bounds Cd B
  obtain ⟨Cl, hCl, hloc⟩ := exists_local_bound Cd B
  obtain ⟨C₂, hC₂, hzero⟩ := exists_zero_min_qdist Cd
  set Clow := B * C₂ * Ck with hClow
  set C := max 4 (max (Cl ^ 2 * Ck) Clow)
  have hC4 : 4 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC4
  have : 0 < C := one_pos.trans_le hC1
  refine ⟨C, hC1, fun φ μ hφ hd u hu z w ↦ ?_⟩
  have hg := hu.isGAFSystem hφ
  have hμ := hφ.isDoublingMeasure hd
  have hB : 0 < B := one_pos.trans_le hu.one_le
  have hρ : 0 < massRadius μ z := hμ.massRadius_pos z
  have : 0 < Ck := one_pos.trans_le hCk
  obtain ⟨-, hlo, hup⟩ := hker φ μ hφ hd u hu z
  have hKpos : 0 < (covKernel u z z).re := lt_of_lt_of_le (by positivity) hlo
  have hq : 0 ≤ qdist μ z w := div_nonneg dist_nonneg hρ.le
  set t := 1 - ‖corr u z w‖ ^ 2 with ht
  have ht0 : 0 ≤ t := by
    have := norm_corr_le_one hg.summable z w
    rw [ht, sub_nonneg]
    exact pow_le_one₀ (norm_nonneg _) this
  constructor
  · obtain ⟨f, hfmem, hfw0, hfz, hfn⟩ := hzero φ μ hφ hd z w
    obtain ⟨b, hb, hbn, hbs⟩ := hu.exists_expansion f hfmem
    have hfw : ∑' n, b n * u n w = 0 := (hbs w).tsum_eq.trans hfw0
    have h := norm_sq_le_mul_one_sub_corr hg.summable hb (z := z) hfw
    rw [(hbs z).tsum_eq, ← ht, hfz] at h
    have hN : ∑' n, ‖b n‖ ^ 2 ≤ B * (C₂ * Real.exp (-φ z) ^ 2) :=
      hbn.trans (mul_le_mul_of_nonneg_left hfn hB.le)
    have h2 : min 1 (qdist μ z w) ^ 2 ≤ Clow * t := by
      calc min 1 (qdist μ z w) ^ 2
          ≤ B * (C₂ * Real.exp (-φ z) ^ 2) * (Ck * Real.exp (2 * φ z) * t) :=
            h.trans (mul_le_mul hN (mul_le_mul_of_nonneg_right hup ht0)
              (mul_nonneg hKpos.le ht0) (by positivity))
        _ = Clow * t := by
            rw [hClow, two_mul, Real.exp_add, Real.exp_neg]
            field_simp
    rw [inv_mul_le_iff₀ (one_pos.trans_le hC1)]
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) ht0)
  · rcases le_or_gt (1 / 2) (qdist μ z w) with h | h
    · have h1 : t ≤ 1 := by
        rw [ht]
        linarith [sq_nonneg ‖corr u z w‖]
      have h2 : 1 ≤ 4 * qdist μ z w ^ 2 := by nlinarith
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hC4 (sq_nonneg _)))
    obtain ⟨b, hb, hb1, hbw, hbz⟩ := exists_mul_one_sub_corr hg.summable z w
    obtain ⟨-, hfmem, hfn⟩ := hu.memFockSpace_tsum hφ hb
    have hfn' : fockNormSq φ μ (fun ζ ↦ ∑' n, b n * u n ζ) ≤ B :=
      hfn.trans (mul_le_of_le_one_right hB.le hb1)
    have hd' : dist z w < massRadius μ z / 2 := by
      rw [qdist, div_lt_iff₀ hρ] at h
      linarith
    have h1 := (hloc φ μ hφ hd _ hfmem hfn' z).1 w hbw hd'
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hbz, ← ht] at h2
    have h3 : Ck⁻¹ * Real.exp (2 * φ z) * t ≤
        Ck⁻¹ * Real.exp (2 * φ z) * (Cl ^ 2 * Ck * qdist μ z w ^ 2) := by
      refine (mul_le_mul_of_nonneg_right hlo ht0).trans (h2.trans_eq ?_)
      rw [qdist, two_mul, Real.exp_add]
      field_simp
    exact (le_of_mul_le_mul_left h3 (by positivity)).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))

/-- **Proposition 2.13 (d).** -/
theorem le_norm_covKernel : ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z, ∀ w ∈ rhoBall μ z r,
      C⁻¹ * Real.exp (φ z + φ w) ≤ ‖covKernel u z w‖ := by
  obtain ⟨Ck, hCk, hker⟩ := covKernel_self_bounds Cd B
  obtain ⟨C₁, hC₁, hone⟩ := one_sub_corr_bounds Cd B
  have : 0 < Ck := one_pos.trans_le hCk
  have : 0 < C₁ := one_pos.trans_le hC₁
  set r := √(2 * C₁)⁻¹ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * Ck, r, by linarith, hr0, fun φ μ hφ hd u hu z w hw ↦ ?_⟩
  have hρ : 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos z
  obtain ⟨-, hlo, -⟩ := hker φ μ hφ hd u hu z
  obtain ⟨-, hlow, -⟩ := hker φ μ hφ hd u hu w
  have hKz : 0 < (covKernel u z z).re := lt_of_lt_of_le (by positivity) hlo
  have hKw : 0 < (covKernel u w w).re := lt_of_lt_of_le (by positivity) hlow
  have hq : qdist μ z w ≤ r := by
    rw [rhoBall, mem_ball, dist_comm] at hw
    rw [qdist, div_le_iff₀ hρ]
    exact hw.le
  have hq0 : 0 ≤ qdist μ z w := div_nonneg dist_nonneg hρ.le
  have h1 : 1 - ‖corr u z w‖ ^ 2 ≤ 1 / 2 := by
    calc 1 - ‖corr u z w‖ ^ 2 ≤ C₁ * qdist μ z w ^ 2 := (hone φ μ hφ hd u hu z w).2
      _ ≤ C₁ * r ^ 2 := by gcongr
      _ = 1 / 2 := by
          rw [hr, Real.sq_sqrt (by positivity)]
          field_simp
  have h2 : 1 / 2 ≤ ‖corr u z w‖ := by
    nlinarith [norm_nonneg (corr u z w)]
  set s := √((covKernel u z z).re * (covKernel u w w).re) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hKz hKw)
  have h3 : Ck⁻¹ * (Real.exp (φ z) * Real.exp (φ w)) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_of_eq_of_le ?_ (mul_le_mul hlo hlow (by positivity) hKz.le)
    rw [two_mul, two_mul, Real.exp_add, Real.exp_add]
    ring
  have h4 : ‖covKernel u z w‖ = ‖corr u z w‖ * s := by
    rw [corr, ← hs, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      div_mul_cancel₀ _ hs0.ne']
  rw [h4, Real.exp_add]
  calc (2 * Ck)⁻¹ * (Real.exp (φ z) * Real.exp (φ w))
      = 1 / 2 * (Ck⁻¹ * (Real.exp (φ z) * Real.exp (φ w))) := by
        rw [mul_inv]
        ring
    _ ≤ ‖corr u z w‖ * s := mul_le_mul h2 h3 (by positivity) (norm_nonneg _)

end Estimates

end RandomZeros
