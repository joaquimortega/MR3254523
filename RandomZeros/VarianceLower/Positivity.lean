/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.System
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positivity of the terms of the variance series

For `n ≥ 1` the quadratic form `∬ h(z) h(w) |θ(z, w)|^{2n}` is nonnegative.

## Implementation notes

* SIMPLIFICATION: the positivity is obtained by integrating the quadratic form of the matrix
  `(|θ(zᵢ, zⱼ)|^{2n})` over independent points, instead of an `ℓ²` expansion.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- A bounded kernel all of whose finite quadratic forms (with all coefficients `1`) are nonnegative
has a nonnegative integral against a probability measure: average over independent points. -/
private theorem integral_prod_nonneg_of_sum_nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (f : X → X → ℝ) (hf : Measurable (Function.uncurry f)) (B : ℝ)
    (hB : ∀ x y, ‖f x y‖ ≤ B)
    (hpos : ∀ (N : ℕ) (t : Fin N → X), 0 ≤ ∑ i, ∑ j, f (t i) (t j)) :
    0 ≤ ∫ p, f p.1 p.2 ∂ν.prod ν := by
  set I := ∫ p, f p.1 p.2 ∂ν.prod ν with hI
  have key (N : ℕ) : 0 ≤ (N : ℝ) * B + N * (N - 1) * I := by
    set P : Measure (Fin N → X) := Measure.pi fun _ ↦ ν
    have hm (i j : Fin N) : Measurable fun t : Fin N → X ↦ f (t i) (t j) :=
      Measurable.comp (g := Function.uncurry f) (f := fun t : Fin N → X ↦ (t i, t j)) hf
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hint (i j : Fin N) : Integrable (fun t : Fin N → X ↦ f (t i) (t j)) P :=
      .of_bound (hm i j).aestronglyMeasurable B (.of_forall fun t ↦ hB _ _)
    have hind : iIndepFun (fun (i : Fin N) (t : Fin N → X) ↦ t i) P :=
      iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have hdiff (i j : Fin N) (hij : i ≠ j) : ∫ t, f (t i) (t j) ∂P = I := by
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 (hind.indepFun hij)
      have h2 (k : Fin N) : P.map (fun t ↦ t k) = ν :=
        (measurePreserving_eval (fun _ : Fin N ↦ ν) k).map_eq
      rw [h2, h2] at h1
      rw [hI, ← h1, integral_map]
      · exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      · exact hf.aestronglyMeasurable
    have hle (i j : Fin N) : ∫ t, f (t i) (t j) ∂P ≤ I + if i = j then B - I else 0 := by
      split_ifs with hij
      · have h1 : ∫ t, f (t i) (t j) ∂P ≤ ∫ _, B ∂P :=
          integral_mono (hint i j) (integrable_const _) fun t ↦ (Real.le_norm_self _).trans (hB _ _)
        simpa using h1
      · rw [hdiff i j hij, add_zero]
    have h0 : 0 ≤ ∑ i, ∑ j, ∫ t, f (t i) (t j) ∂P := by
      have h1 : 0 ≤ ∫ t, ∑ i, ∑ j, f (t i) (t j) ∂P := integral_nonneg fun t ↦ hpos N t
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j] at h1
      simpa only [integral_finsetSum _ fun j _ ↦ hint _ j] using h1
    refine h0.trans ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hle i j).trans_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (-I) + 1)
  have hB0 : 0 ≤ B := by
    have := nonempty_of_isProbabilityMeasure ν
    exact (norm_nonneg _).trans (hB (Classical.arbitrary X) (Classical.arbitrary X))
  have h1 : 1 < (N : ℝ) :=
    lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg hB0 (neg_pos.2 hcon).le)) hN
  have h2 : B < ((N : ℝ) - 1) * (-I) := (div_lt_iff₀ (neg_pos.2 hcon)).1 (by linarith)
  nlinarith [key N, mul_lt_mul_of_pos_left h2 (one_pos.trans h1)]

/-- The finite quadratic forms of `|θ|^{2n}` with real coefficients are nonnegative (Schur). -/
private theorem sum_mul_corr_pow_nonneg {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) {ι : Type*}
    [Fintype ι] (x : ι → ℝ) (t : ι → ℂ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, x i * x j * ‖corr u (t i) (t j)‖ ^ (2 * n) := by
  open scoped ComplexOrder in
  have hθ := posSemidef_corr hu.summable t
  open scoped ComplexOrder in
  have hθn : (Matrix.of fun i j ↦ corr u (t i) (t j) ^ n).PosSemidef :=
    Matrix.PosSemidef.hadamard_pow hθ n
  have hsymm (i j : ι) : corr u (t j) (t i) = conj (corr u (t i) (t j)) := by
    rw [corr, corr, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]
  open scoped ComplexOrder in
  have hA : (Matrix.of fun i j ↦ (x i : ℂ) * x j * corr u (t i) (t j) ^ n).PosSemidef := by
    have h1 := Matrix.posSemidef_vecMulVec_self_star fun i ↦ (x i : ℂ)
    have h2 := h1.hadamard hθn
    convert h2 using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal]
  open scoped ComplexOrder in
  have h3 := hA.sum_sum_mul_nonneg hθn.transpose
  have e : ∑ i, ∑ j, (x i : ℂ) * x j * corr u (t i) (t j) ^ n * corr u (t j) (t i) ^ n =
      ((∑ i, ∑ j, x i * x j * ‖corr u (t i) (t j)‖ ^ (2 * n) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j, mul_assoc, ← mul_pow, Complex.mul_conj', ← pow_mul]
  simp only [Matrix.transpose_apply, Matrix.of_apply] at h3
  rw [e] at h3
  open scoped ComplexOrder in
  exact_mod_cast h3

/-- One term of the series of the variance: for `n ≥ 1` the quadratic form of `|θ|^{2n}` is
nonnegative. -/
theorem integral_mul_corr_pow_nonneg {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) {h : ℂ → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) (n : ℕ) :
    0 ≤ ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) := by
  obtain ⟨R, hR⟩ := hhc.isBounded.subset_closedBall (0 : ℂ)
  set S : Set ℂ := closedBall 0 (max R 1)
  have hRS : tsupport h ⊆ S := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hS0 : volume S ≠ 0 :=
    (measure_closedBall_pos volume (0 : ℂ) (lt_max_of_lt_right one_pos)).ne'
  have hStop : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  set ν : Measure ℂ := (volume S)⁻¹ • volume.restrict S with hν
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS0 hStop]
  have h0 (z : ℂ) (hz : z ∉ S) : h z = 0 := image_eq_zero_of_notMem_tsupport fun hz' ↦ hz (hRS hz')
  set f : ℂ → ℂ → ℝ := fun z w ↦ h z * h w * ‖corr u z w‖ ^ (2 * n) with hf
  have hfm : Measurable (Function.uncurry f) := by
    have hc := hu.continuous_covKernel
    have hd : Measurable fun z ↦ (covKernel u z z).re :=
      (Complex.continuous_re.comp (hc.comp (continuous_id.prodMk continuous_id))).measurable
    have hθ : Measurable fun p : ℂ × ℂ ↦ corr u p.1 p.2 :=
      hc.measurable.div (Complex.measurable_ofReal.comp
        (((hd.comp measurable_fst).mul (hd.comp measurable_snd)).sqrt))
    exact ((hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)).mul
      (hθ.norm.pow_const _)
  obtain ⟨B, hB⟩ := hh.bounded_above_of_compact_support hhc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hfb (z w : ℂ) : ‖f z w‖ ≤ B * B := by
    have h1 : ‖corr u z w‖ ^ (2 * n) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_corr_le_one hu.summable z w)
    rw [hf]
    simp only [norm_mul, norm_pow, norm_norm]
    refine (mul_le_mul (mul_le_mul (hB z) (hB w) (norm_nonneg _) hB0) h1
      (by positivity) (mul_nonneg hB0 hB0)).trans_eq (mul_one _)
  have hkey := integral_prod_nonneg_of_sum_nonneg ν f hfm (B * B) hfb
    fun N t ↦ sum_mul_corr_pow_nonneg hu (fun i ↦ h (t i)) t n
  have hprod : ν.prod ν =
      ((volume S)⁻¹ * (volume S)⁻¹) • (volume.prod volume).restrict (S ×ˢ S) := by
    rw [hν, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul]
  have hfi : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S ×ˢ S) ?_ fun p hp ↦ ?_
    · refine IntegrableOn.of_bound ?_ hfm.aestronglyMeasurable (B * B)
        (.of_forall fun p ↦ hfb p.1 p.2)
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top hStop.lt_top hStop.lt_top
    · rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp <;> simp [Function.uncurry, hf, h0 _ hp]
  rw [hprod, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_prod (fun p ↦ f p.1 p.2) hfi] at hkey
  · refine nonneg_of_mul_nonneg_right hkey ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    have : 0 < (volume S).toReal := ENNReal.toReal_pos hS0 hStop
    positivity
  · intro p hp
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp <;> simp [hf, h0 _ hp]

end RandomZeros
