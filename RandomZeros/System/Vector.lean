/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs

/-!
# The vector `(uₙ(z))ₙ ∈ ℓ²`

If the `uₙ` are entire and `∑ |uₙ|²` is bounded on compact sets, then `z ↦ (uₙ(z))ₙ` is holomorphic
with values in `ℓ²`, and the covariance kernel `∑ uₙ(z) conj uₙ(w)` is an inner product of its
values.  Written by the referee rv2.
-/

open Metric Set Complex Filter Topology
open scoped ComplexConjugate

public section

namespace RandomZeros

variable {u : ℕ → ℂ → ℂ}

/-- The Hilbert space `ℓ²(ℕ)`. -/
noncomputable abbrev ell2 := lp (fun _ : ℕ ↦ ℂ) 2

/-- The vector `(uₙ(z))ₙ ∈ ℓ²`. -/
@[expose] noncomputable def kernelVec (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : ℂ) : ell2 :=
  ⟨fun n ↦ u n z, memℓp_gen (by simpa using hu z)⟩

/-- The partial sums of `z ↦ (uₙ(z))ₙ`. -/
@[expose] noncomputable def partialKernelVec (u : ℕ → ℂ → ℂ) (N : ℕ) (z : ℂ) : ell2 :=
  ∑ n ∈ Finset.range N, u n z • lp.single 2 n (1 : ℂ)

/-- The coordinates of the partial sums. -/
theorem partialKernelVec_apply (N : ℕ) (z : ℂ) (n : ℕ) :
    partialKernelVec u N z n = if n < N then u n z else 0 := by
  rw [partialKernelVec, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, smul_eq_mul]
  simp [Pi.single_apply]

/-- The partial sums are holomorphic. -/
theorem differentiable_partialKernelVec (hd : ∀ n, Differentiable ℂ (u n)) (N : ℕ) :
    Differentiable ℂ (partialKernelVec u N) := by
  unfold partialKernelVec
  exact Differentiable.fun_sum fun n _ ↦ (hd n).smul_const _

/-- The norm of `ℓ²`. -/
theorem norm_sq_ell2 (f : ell2) : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using this

/-- The partial sums are locally uniformly bounded. -/
theorem exists_norm_partialKernelVec_le
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) R, ∀ N, ‖partialKernelVec u N z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hbd R
  refine ⟨√M, Real.sqrt_nonneg _, fun z hz N ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sq_ell2, tsum_eq_sum (s := Finset.range N)]
  · refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) (hM z hz (Finset.range N))
    rw [partialKernelVec_apply, ite_eq_left (Finset.mem_range.1 hn)]
  · intro n hn
    rw [partialKernelVec_apply, ite_eq_right (by simpa using hn)]
    simp

/-- The partial sums converge pointwise. -/
theorem tendsto_partialKernelVec (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : ℂ) :
    Tendsto (fun N ↦ partialKernelVec u N z) atTop (𝓝 (kernelVec hu z)) := by
  have h := (lp.hasSum_single (p := 2) (by simp) (kernelVec hu z)).tendsto_sum_nat
  refine h.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← lp.single_smul]
  simp [kernelVec]

/-- Equicontinuity and pointwise convergence of the partial sums. -/
theorem tendstoLocallyUniformly_partialKernelVec (hd : ∀ n, Differentiable ℂ (u n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) :
    TendstoLocallyUniformly (partialKernelVec u) (kernelVec hs) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z₀
  obtain ⟨M, hM0, hM⟩ := exists_norm_partialKernelVec_le hbd (‖z₀‖ + 2)
  have hball : ∀ x ∈ ball z₀ 1, ∀ N, ‖deriv (partialKernelVec u N) x‖ ≤ M := by
    intro x hx N
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (f := partialKernelVec u N) (c := x)
      one_pos
      (differentiable_partialKernelVec hd N).diffContOnCl (C := M) (fun w hw ↦ hM w ?_ N)
    · simpa using h
    · rw [mem_closedBall_zero_iff]
      have h1 := norm_sub_norm_le w z₀
      have h2 := dist_triangle w x z₀
      rw [mem_sphere] at hw
      rw [mem_ball] at hx
      rw [← dist_eq_norm] at h1
      linarith
  have hlip : ∀ N, ∀ x ∈ ball z₀ 1,
      dist (partialKernelVec u N x) (partialKernelVec u N z₀) ≤ M * dist x z₀ := by
    intro N x hx
    simpa [dist_eq_norm] using (convex_ball z₀ 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ (differentiable_partialKernelVec hd N) y) (fun y hy ↦ hball y hy N)
      (mem_ball_self one_pos) hx
  have hlipU : ∀ x ∈ ball z₀ 1,
      dist (kernelVec hs x) (kernelVec hs z₀) ≤ M * dist x z₀ := fun x hx ↦
    le_of_tendsto ((tendsto_partialKernelVec hs x).dist (tendsto_partialKernelVec hs z₀))
      (Eventually.of_forall fun N ↦ hlip N x hx)
  set δ := min 1 (ε / (3 * (M + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨ball z₀ δ, ball_mem_nhds _ hδ, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (tendsto_partialKernelVec hs z₀)) (ε / 3)
    (by positivity)] with N hN x hx
  have hx1 : x ∈ ball z₀ 1 := ball_subset_ball (min_le_left _ _) hx
  have hd : M * dist x z₀ < ε / 3 := by
    have h1 : dist x z₀ < ε / (3 * (M + 1)) := (mem_ball.1 hx).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [dist_nonneg (x := x) (y := z₀)]
  have h1 := hlip N x hx1
  have h2 := hlipU x hx1
  have h3 := dist_triangle4 (kernelVec hs x) (kernelVec hs z₀) (partialKernelVec u N z₀)
    (partialKernelVec u N x)
  rw [dist_comm (kernelVec hs z₀) (partialKernelVec u N z₀),
    dist_comm (partialKernelVec u N z₀) (partialKernelVec u N x)] at h3
  linarith

/-- `z ↦ (uₙ(z))ₙ` is holomorphic with values in `ℓ²`. -/
theorem differentiable_kernelVec (hd : ∀ n, Differentiable ℂ (u n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) :
    Differentiable ℂ (kernelVec hs) := by
  rw [← differentiableOn_univ]
  have h := tendstoLocallyUniformly_partialKernelVec hd hbd hs
  exact (tendstoLocallyUniformlyOn_univ.2 h).differentiableOn
    (Eventually.of_forall fun N ↦ (differentiable_partialKernelVec hd N).differentiableOn)
    isOpen_univ

/-- `K(z, w) = ⟪U w, U z⟫` with `U z = (uₙ(z))ₙ`. -/
theorem covKernel_eq_inner (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    covKernel u z w = inner ℂ (kernelVec hu w) (kernelVec hu z) := by
  rw [lp.inner_eq_tsum, covKernel]
  simp [kernelVec, RCLike.inner_apply]

/-- `K(z, z) = ‖U z‖²`. -/
theorem re_covKernel_self (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z : ℂ) :
    (covKernel u z z).re = ‖kernelVec hu z‖ ^ 2 := by
  rw [covKernel_eq_inner hu, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The vector `(conj bₙ)ₙ ∈ ℓ²`. -/
@[expose] noncomputable def conjVec {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2) : ell2 :=
  ⟨fun n ↦ conj (b n), memℓp_gen (by simpa using hb)⟩

/-- The norm of `conjVec`. -/
theorem norm_conjVec {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2) :
    ‖conjVec hb‖ ^ 2 = ∑' n, ‖b n‖ ^ 2 := by
  rw [norm_sq_ell2]
  simp [conjVec]

/-- Pairing with `conjVec` is `∑ bₙ xₙ`. -/
theorem inner_conjVec {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2) (x : ell2) :
    inner ℂ (conjVec hb) x = ∑' n, b n * x n := by
  rw [lp.inner_eq_tsum]
  simp [conjVec, RCLike.inner_apply, mul_comm]

/-- Every vector of `ℓ²` is a `conjVec`. -/
theorem exists_conjVec (c : ell2) :
    ∃ (b : ℕ → ℂ) (hb : Summable fun n ↦ ‖b n‖ ^ 2), conjVec hb = c := by
  have h := (lp.memℓp c).summable (by norm_num)
  refine ⟨fun n ↦ conj (c n), by simpa using h, ?_⟩
  ext n
  simp [conjVec]

/-- `∑ bₙ uₙ` with `b ∈ ℓ²` can be differentiated term by term. -/
theorem hasDerivAt_tsum_mul (hd : ∀ n, Differentiable ℂ (u n))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : Finset ℕ,
    ∑ n ∈ s, ‖u n z‖ ^ 2 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2)
    {b : ℕ → ℂ} (hb : Summable fun n ↦ ‖b n‖ ^ 2) (z : ℂ) :
    HasDerivAt (fun ζ ↦ ∑' n, b n * u n ζ) (inner ℂ (conjVec hb) (deriv (kernelVec hs) z)) z ∧
      inner ℂ (conjVec hb) (deriv (kernelVec hs) z) = ∑' n, b n * deriv (u n) z := by
  have hcoord : ∀ n, deriv (kernelVec hs) z n = deriv (u n) z := fun n ↦
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).hasFDerivAt.comp_hasDerivAt z
      (differentiable_kernelVec hd hbd hs z).hasDerivAt).deriv.symm
  refine ⟨?_, by rw [inner_conjVec]; exact tsum_congr fun n ↦ by rw [hcoord]⟩
  have e : (fun ζ ↦ ∑' n, b n * u n ζ) =
      fun ζ ↦ innerSL ℂ (conjVec hb) (kernelVec hs ζ) := by
    funext ζ
    rw [innerSL_apply_apply, inner_conjVec]
    rfl
  rw [e]
  exact (innerSL ℂ (conjVec hb)).hasFDerivAt.comp_hasDerivAt z
    (differentiable_kernelVec hd hbd hs z).hasDerivAt

end RandomZeros
