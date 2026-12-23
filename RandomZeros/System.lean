/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Basic
public import MarcoMassanedaOrtega.Appendix

/-!
# Systems of functions that expand the Fock space, and their covariance kernel

An orthonormal basis and a frame of `F²_φ` have two properties in common: `‖∑ bₙ uₙ‖² ≤ B ∑ |bₙ|²`,
and every `f ∈ F²_φ` is `∑ bₙ uₙ` with `∑ |bₙ|² ≤ B ‖f‖²`.  Everything about the size of
`K(z, z) = ∑ |uₙ(z)|²` follows from them (Propositions 2.9 and 2.13, parts (b), (c), (d)).

The estimates used by the rest of the paper are collected in `HasKernelEstimates`.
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

theorem HasKernelEstimates.isGAFSystem {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {C c ε : ℝ}
    (hφ : IsDoublingWeight φ μ) (hu : HasKernelEstimates φ μ u C c ε) : IsGAFSystem u := by
  sorry

section Algebra

variable {u : ℕ → ℂ → ℂ}

theorem IsGAFSystem.summable (hu : IsGAFSystem u) (z : ℂ) : Summable fun n ↦ ‖u n z‖ ^ 2 := by
  sorry

theorem IsGAFSystem.continuous_covKernel (hu : IsGAFSystem u) :
    Continuous fun p : ℂ × ℂ ↦ covKernel u p.1 p.2 := by
  sorry

theorem summable_mul_conj (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    Summable fun n ↦ u n z * conj (u n w) := by
  sorry

theorem covKernel_self (z : ℂ) : covKernel u z z = ((∑' n, ‖u n z‖ ^ 2 : ℝ) : ℂ) := by
  sorry

theorem conj_covKernel (z w : ℂ) : conj (covKernel u z w) = covKernel u w z := by
  sorry

theorem norm_corr_le_one (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    ‖corr u z w‖ ≤ 1 := by
  sorry

theorem corr_self {z : ℂ} (hz : 0 < (covKernel u z z).re) : corr u z z = 1 := by
  sorry

/-- The matrix `(θ(zᵢ, zⱼ))` is positive semidefinite. -/
theorem posSemidef_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {ι : Type*}
    (z : ι → ℂ) : (Matrix.of fun i j ↦ corr u (z i) (z j)).PosSemidef := by
  sorry

/-- The matrix `(K(zᵢ, zⱼ))` is positive semidefinite. -/
theorem posSemidef_covKernel (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {ι : Type*}
    (z : ι → ℂ) : (Matrix.of fun i j ↦ covKernel u (z i) (z j)).PosSemidef := by
  sorry

/-- The kernel is analytic in the first variable. -/
theorem differentiable_covKernel (hu : IsGAFSystem u) (w : ℂ) :
    Differentiable ℂ fun z ↦ covKernel u z w := by
  sorry

/-- The two extremal characterizations: `K(z, z) (1 - |θ(z, w)|²)` is at least `|f(z)|²` for every
`f = ∑ bₙ uₙ` with `f(w) = 0` and `∑ |bₙ|² ≤ 1`. -/
theorem norm_sq_le_mul_one_sub_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) {b : ℕ → ℂ}
    (hb : Summable fun n ↦ ‖b n‖ ^ 2) {z w : ℂ} (hw : ∑' n, b n * u n w = 0) :
    ‖∑' n, b n * u n z‖ ^ 2 ≤
      (∑' n, ‖b n‖ ^ 2) * ((covKernel u z z).re * (1 - ‖corr u z w‖ ^ 2)) := by
  sorry

/-- The extremal value `K(z, z) (1 - |θ(z, w)|²)` is attained. -/
theorem exists_mul_one_sub_corr (hu : ∀ z, Summable fun n ↦ ‖u n z‖ ^ 2) (z w : ℂ) :
    ∃ b : ℕ → ℂ, (Summable fun n ↦ ‖b n‖ ^ 2) ∧ ∑' n, ‖b n‖ ^ 2 ≤ 1 ∧
      ∑' n, b n * u n w = 0 ∧
      ‖∑' n, b n * u n z‖ ^ 2 = (covKernel u z z).re * (1 - ‖corr u z w‖ ^ 2) := by
  sorry

/-- The Laplacian of `log K(z, z)` as an extremal problem:
`Δ log K(z, z) = 4 max {|f'(z)|² : f(z) = 0} / K(z, z)`. -/
theorem laplacian_log_covKernel (hu : IsGAFSystem u) {z : ℂ} (hz : 0 < (covKernel u z z).re) :
    IsGreatest {x : ℝ | ∃ b : ℕ → ℂ, (Summable fun n ↦ ‖b n‖ ^ 2) ∧ ∑' n, ‖b n‖ ^ 2 ≤ 1 ∧
        ∑' n, b n * u n z = 0 ∧
        x = 4 * ‖∑' n, b n * deriv (u n) z‖ ^ 2 / (covKernel u z z).re}
      (Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z) := by
  sorry

end Algebra

section Estimates

variable (Cd : ℝ≥0) (B : ℝ)

/-- An infinite sum `∑ bₙ uₙ` with `∑ |bₙ|² ≤ 1` is in the Fock space, with norm at most `B`. -/
theorem IsFockExpansion.memFockSpace_tsum {φ : ℂ → ℝ} {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {B : ℝ}
    (hφ : IsDoublingWeight φ μ) (hu : IsFockExpansion φ μ u B) {b : ℕ → ℂ}
    (hb : Summable fun n ↦ ‖b n‖ ^ 2) :
    (∀ z, Summable fun n ↦ b n * u n z) ∧ MemFockSpace φ μ (fun z ↦ ∑' n, b n * u n z) ∧
      fockNormSq φ μ (fun z ↦ ∑' n, b n * u n z) ≤ B * ∑' n, ‖b n‖ ^ 2 := by
  sorry

/-- **Proposition 2.13 (b).** -/
theorem covKernel_self_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z, (Summable fun n ↦ ‖u n z‖ ^ 2) ∧
      C⁻¹ * Real.exp (2 * φ z) ≤ (covKernel u z z).re ∧
        (covKernel u z z).re ≤ C * Real.exp (2 * φ z) := by
  sorry

/-- **Proposition 2.13 (c).** -/
theorem laplacian_log_covKernel_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z,
      C⁻¹ / massRadius μ z ^ 2 ≤ Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ∧
        Δ (fun ζ ↦ Real.log (covKernel u ζ ζ).re) z ≤ C / massRadius μ z ^ 2 := by
  sorry

/-- `1 - |θ(z, w)|² ≃ min(1, |z - w| / ρ(z))²`. -/
theorem one_sub_corr_bounds : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z w,
      C⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2 ∧
        1 - ‖corr u z w‖ ^ 2 ≤ C * qdist μ z w ^ 2 := by
  sorry

/-- **Proposition 2.13 (d).** -/
theorem le_norm_covKernel : ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockExpansion φ μ u B → ∀ z, ∀ w ∈ rhoBall μ z r,
      C⁻¹ * Real.exp (φ z + φ w) ≤ ‖covKernel u z w‖ := by
  sorry

end Estimates

end RandomZeros
