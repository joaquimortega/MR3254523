/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.Gaussian

/-!
# The even powers of the modulus of a positive semidefinite kernel

`∬ |Ξ(t,s)|^{2n} Θ(t) Θ(s) dν dν ≥ 0`: the finite quadratic forms are nonnegative (Schur product
theorem), and they are averaged over independent random points.
-/

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] {Θ : T → ℝ}

/-- The quadratic form of the even powers of the modulus of a positive semidefinite matrix is
nonnegative: the matrix `(|Aᵢⱼ|^{2n})` is a Hadamard product of positive semidefinite ones. -/
private lemma sum_mul_norm_pow_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (n : ℕ) (x : Fin N → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * ‖A i j‖ ^ (2 * n) := by
  have hB : ∀ m : ℕ, (Matrix.of fun i j ↦ ((‖A i j‖ ^ (2 * m) : ℝ) : ℂ)).PosSemidef := by
    intro m
    induction m with
    | zero =>
      have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin N ↦ (1 : ℂ))
      convert h using 1
      ext i j
      simp [Matrix.vecMulVec_apply]
    | succ m ih =>
      have h := ih.hadamard (hA.hadamard hA.transpose)
      convert h using 1
      ext i j
      have e : A j i = conj (A i j) := (hA.isHermitian.apply j i).symm
      simp only [Matrix.hadamard_apply, Matrix.of_apply, Matrix.transpose_apply, e,
        Complex.mul_conj']
      push_cast
      ring
  have h := (hB n).dotProduct_mulVec_nonneg (fun i ↦ (x i : ℂ))
  have e : star (fun i ↦ (x i : ℂ)) ⬝ᵥ
      (Matrix.of fun i j ↦ ((‖A i j‖ ^ (2 * n) : ℝ) : ℂ)).mulVec (fun i ↦ (x i : ℂ)) =
      ((∑ i, ∑ j, x i * x j * ‖A i j‖ ^ (2 * n) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [e] at h
  exact Complex.zero_le_real.1 h

/-- The mean of `∑ᵢ ∑ⱼ K(xᵢ, xⱼ)` for `N` independent points of law `π`: the diagonal gives
`N ∫ K(t, t)` and the other terms `N (N - 1) ∬ K`. -/
private lemma integral_pi_sum_sum {π : Measure T} [IsProbabilityMeasure π] {K : T → T → ℝ}
    (hKm : Measurable (Function.uncurry K)) {B : ℝ} (hKb : ∀ t s, ‖K t s‖ ≤ B) (N : ℕ) :
    ∫ x : Fin N → T, ∑ i, ∑ j, K (x i) (x j) ∂Measure.pi (fun _ ↦ π) =
      (N : ℝ) * (∫ t, K t t ∂π) + (N : ℝ) * ((N : ℝ) - 1) * ∫ t, ∫ s, K t s ∂π ∂π := by
  set I := ∫ t, ∫ s, K t s ∂π ∂π
  set D := ∫ t, K t t ∂π with hD
  set Q : Measure (Fin N → T) := Measure.pi fun _ ↦ π
  have hint : ∀ i j : Fin N, Integrable (fun x : Fin N → T ↦ K (x i) (x j)) Q := by
    intro i j
    have hm' : Measurable fun x : Fin N → T ↦ K (x i) (x j) :=
      hKm.comp (f := fun x : Fin N → T ↦ (x i, x j)) (by fun_prop)
    exact Integrable.of_bound hm'.aestronglyMeasurable B (ae_of_all _ fun x ↦ hKb _ _)
  have hval : ∀ i j : Fin N, ∫ x, K (x i) (x j) ∂Q = if i = j then D else I := by
    intro i j
    have hev : ∀ k : Fin N, MeasurePreserving (fun x : Fin N → T ↦ x k) Q π := fun k ↦
      measurePreserving_eval _ k
    split_ifs with hij
    · subst hij
      rw [hD, ← (hev i).map_eq, integral_map (hev i).measurable.aemeasurable]
      exact (hKm.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
    · have hind : iIndepFun (fun (k : Fin N) (x : Fin N → T) ↦ x k) Q :=
        iIndepFun_pi (μ := fun _ : Fin N ↦ π) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
      have h2 := (hind.indepFun hij)
      rw [indepFun_iff_map_prod_eq_prod_map_map (hev i).measurable.aemeasurable
        (hev j).measurable.aemeasurable, (hev i).map_eq, (hev j).map_eq] at h2
      have h3 : ∫ x, K (x i) (x j) ∂Q = ∫ p, Function.uncurry K p ∂(π.prod π) := by
        rw [← h2, integral_map ((hev i).measurable.prodMk (hev j).measurable).aemeasurable
          hKm.aestronglyMeasurable]
        rfl
      rw [h3, integral_prod]
      · rfl
      exact Integrable.of_bound hKm.aestronglyMeasurable B (ae_of_all _ fun p ↦ hKb _ _)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, hval]
  have e : ∀ i : Fin N, (∑ j : Fin N, if i = j then D else I) = D + ((N : ℝ) - 1) * I := by
    intro i
    have : ∀ j : Fin N, (if i = j then D else I) = I + if i = j then D - I else 0 := by
      intro j
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mem_univ, ite_true]
    ring
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- If `N D + N (N - 1) I` is nonnegative for every natural number `N`, then `I` is
nonnegative. -/
private lemma nonneg_of_forall_nat {D I : ℝ}
    (h : ∀ N : ℕ, 0 ≤ (N : ℝ) * D + (N : ℝ) * ((N : ℝ) - 1) * I) : 0 ≤ I := by
  by_contra hneg
  push Not at hneg
  obtain ⟨N, hN⟩ := exists_nat_gt (max (D / (-I) + 1) 1)
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have h2 : D / (-I) < (N : ℝ) - 1 := by
    have := lt_of_le_of_lt (le_max_left _ _) hN
    linarith
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := h N
  have h4 : (N : ℝ) * (D + ((N : ℝ) - 1) * I) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- The even powers of the modulus of a positive semidefinite kernel give nonnegative quadratic
forms. -/
theorem integral_mul_norm_pow_nonneg {Ξ : T → T → ℂ}
    (hm : Measurable (Function.uncurry Ξ))
    (hp : ∀ (n : ℕ) (t : Fin n → T), (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef)
    (h1 : ∀ t, Ξ t t = 1) (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M) (n : ℕ) :
    0 ≤ ∫ t, ∫ s, ‖Ξ t s‖ ^ (2 * n) * Θ t * Θ s ∂ν ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  set c : ℝ := ν.real univ with hc
  have hc0 : 0 < c := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    simpa using hν
  set π : Measure T := (ν univ)⁻¹ • ν with hπ
  have : NeZero ν := ⟨hν⟩
  have : IsProbabilityMeasure π := by
    rw [hπ]
    infer_instance
  have hνπ : ν = (ν univ) • π := by
    rw [hπ, smul_smul, ENNReal.mul_inv_cancel (by simpa using hν) (measure_ne_top _ _), one_smul]
  set K : T → T → ℝ := fun t s ↦ ‖Ξ t s‖ ^ (2 * n) * Θ t * Θ s with hK
  have hKm : Measurable (Function.uncurry K) := by
    have h2 : Measurable fun p : T × T ↦ ‖Ξ p.1 p.2‖ ^ (2 * n) := (hm.norm).pow_const _
    exact (h2.mul (hΘ.comp measurable_fst)).mul (hΘ.comp measurable_snd)
  have hKb : ∀ t s, ‖K t s‖ ≤ M * M := by
    intro t s
    have hM : 0 ≤ M := (abs_nonneg _).trans (hΘM t)
    rw [hK, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_norm]
    have h3 : ‖Ξ t s‖ ^ (2 * n) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_le_one_of_posSemidef h1 hp t s)
    calc _ ≤ 1 * M * M := by
          gcongr
          exacts [hΘM t, hΘM s]
      _ = M * M := by ring
  have hgoal : ∫ t, ∫ s, K t s ∂ν ∂ν = c * (c * ∫ t, ∫ s, K t s ∂π ∂π) := by
    have e : ∀ g : T → ℝ, ∫ t, g t ∂ν = c * ∫ t, g t ∂π := fun g ↦ by
      conv_lhs => rw [hνπ]
      rw [integral_smul_measure, smul_eq_mul, hc, measureReal_def]
    simp_rw [e]
    rw [integral_const_mul]
  change 0 ≤ ∫ t, ∫ s, K t s ∂ν ∂ν
  rw [hgoal]
  refine mul_nonneg hc0.le (mul_nonneg hc0.le ?_)
  refine nonneg_of_forall_nat (D := ∫ t, K t t ∂π) fun N ↦ ?_
  rw [← integral_pi_sum_sum hKm hKb N]
  refine integral_nonneg fun x ↦ ?_
  have h := sum_mul_norm_pow_nonneg (hp N x) n fun i ↦ Θ (x i)
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [hK, Matrix.of_apply]
  ring

end RandomZeros
