/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.System
public import RandomZeros.Kernel.Decay
public import WeightedFock.Integrability

/-!
# Bases and frames of the Fock space

Proposition 2.13 of the paper and the existence of sampling sequences with uniform constants.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

section Counting

/-- A family of points with at most `N` terms in each disc `D^1(ζ)`. -/
@[expose] noncomputable def HasBoundedCount {ι : Type} (μ : Measure ℂ) (p : ι → ℂ) (N : ℕ) : Prop :=
  ∀ ζ : ℂ, {n | p n ∈ rhoBall μ ζ 1}.encard ≤ N

/-- **Lemma 2.7 for sums**: the version of `WeightedFock.lemma2_7` for a sequence with bounded
count. -/
theorem tsum_exp_phiDist_le (Cd : ℝ≥0) {ε c k : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N → ∀ ζ : ℂ,
        ∑' n, ENNReal.ofReal (dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε))) ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  sorry

/-- The part of the sum of Lemma 2.7 outside a large disc is small. -/
theorem tsum_exp_phiDist_tail_le (Cd : ℝ≥0) {ε c k η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (hη : 0 < η) (N : ℕ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N → ∀ ζ : ℂ,
        ∑' n, (rhoBall μ ζ R)ᶜ.indicator (fun w ↦ ENNReal.ofReal
            (dist w ζ ^ k * Real.exp (-(c * phiDist μ w ζ ^ ε)))) (p n) ≤
          ENNReal.ofReal (η * massRadius μ ζ ^ k) := by
  sorry

/-- The number of terms in a disc `D(ζ, R)` with `R ≥ ρ(ζ)` is at most `C μ(D(ζ, R))`. -/
theorem encard_mem_ball_le (Cd : ℝ≥0) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
    IsDoublingMeasure μ Cd → ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N →
    ∀ (ζ : ℂ) (R : ℝ),
      massRadius μ ζ ≤ R → {n | p n ∈ ball ζ R}.Finite ∧
        ({n | p n ∈ ball ζ R}.ncard : ℝ) ≤ C * μ.real (ball ζ R) := by
  sorry

/-- Maximal separated sequences: discs `D^{δ/4}(pₙ)` pairwise disjoint and discs `D^δ(pₙ)` covering
the plane. -/
theorem exists_separated_covering (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, (N : ℝ) ≤ C / δ ^ 2 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∃ p : ℕ → ℂ,
      Pairwise (fun m n ↦ Disjoint (rhoBall μ (p m) (δ / 4)) (rhoBall μ (p n) (δ / 4))) ∧
        (⋃ n, rhoBall μ (p n) δ) = univ ∧ HasBoundedCount μ p N := by
  sorry

end Counting

theorem IsFockBasis.isFockExpansion {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) : IsFockExpansion φ μ e 1 := by
  sorry

/-- The reproducing kernel is the covariance kernel of any orthonormal basis. -/
theorem IsFockBasis.covKernel_eq {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) {K : ℂ → ℂ → ℂ} (hK : IsFockKernel φ μ K) :
    covKernel e = K := by
  sorry

/-- A sampling sequence has a bounded number of points in each disc `D^1(ζ)`. -/
theorem IsSamplingWith.hasBoundedCount (Cd : ℝ≥0) (Cs : ℝ) : ∃ N : ℕ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ p : ℕ → ℂ, IsSamplingWith φ μ p Cs → HasBoundedCount μ p N := by
  sorry

theorem IsFockFrame.isFockExpansion (Cd : ℝ≥0) (Cs : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame φ μ u Cs → IsFockExpansion φ μ u B := by
  sorry

/-- Proposition 2.12: the canonical dual frame `kt n = S⁻¹ (k n)`, with `S f = ∑ₙ ⟨f, k n⟩ k n`. -/
theorem exists_canonicalDual {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsFockKernel φ μ K) {p : ℕ → ℂ} {Cs : ℝ} (hp : IsSamplingWith φ μ p Cs) :
    ∃ kt : ℕ → ℂ → ℂ, (∀ n, MemFockSpace φ μ (kt n)) ∧
      (∀ m z, HasSum (fun n ↦ fockInner φ μ (kt m) (normalizedKernel K (p n)) *
        normalizedKernel K (p n) z) (normalizedKernel K (p m) z)) ∧
      (∀ f, MemFockSpace φ μ f → ∀ z,
        HasSum (fun n ↦ fockInner φ μ f (kt n) * normalizedKernel K (p n) z) (f z)) ∧
      ∀ w, MemFockSpace φ μ (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) ∧
        ∀ f, MemFockSpace φ μ f →
          HasSum (fun n ↦ fockInner φ μ f (kt n) * conj (fockInner φ μ
            (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) (kt n))) (f w) := by
  sorry

/-- The size of the elements of a frame: `|k_{pₙ}(z)| ≤ C e^{φ(z)} e^{-d(z, pₙ)^ε}`. -/
theorem norm_normalizedKernel_le (Cd : ℝ≥0) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K → ∀ ζ z,
      ‖normalizedKernel K ζ z‖ ≤ C * Real.exp (φ z) * Real.exp (-phiDist μ z ζ ^ ε) := by
  sorry

theorem IsFockSystem.isFockExpansion (Cd : ℝ≥0) (Cs : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → IsFockExpansion φ μ u B := by
  sorry

/-- **Proposition 2.13 (a).** -/
theorem norm_covKernel_le (Cd : ℝ≥0) (Cs : ℝ) : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → ∀ z w,
      ‖covKernel u z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-(c * phiDist μ z w ^ ε)) := by
  sorry

/-- The covariance kernel of a basis or a frame satisfies all the estimates, with constants that
depend only on the doubling and sampling constants. -/
theorem IsFockSystem.hasKernelEstimates (Cd : ℝ≥0) (Cs : ℝ) : ∃ C c ε : ℝ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → HasKernelEstimates φ μ u C c ε := by
  sorry

/-- **Remark 1 after Proposition 2.13.** -/
theorem exists_isSamplingWith' (Cd : ℝ≥0) : ∃ Cs : ℝ, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
    IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∃ p : ℕ → ℂ, IsSamplingWith φ μ p Cs := by
  sorry

end RandomZeros
