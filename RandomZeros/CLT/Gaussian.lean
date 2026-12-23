/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.LogCovariance

/-!
# Facts on proper complex Gaussian vectors used in the central limit theorem

Sums of independent Gaussian vectors, one-coordinate marginals, independence for a block diagonal
covariance, moments, and positivity and measurability of the covariance kernel of a Gaussian
family.
-/

open MeasureTheory ProbabilityTheory Complex
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The standard complex Gaussian is a probability measure. -/
instance isProbabilityMeasure_stdComplexGaussian : IsProbabilityMeasure stdComplexGaussian := by
  rw [stdComplexGaussian_eq]
  infer_instance

/-- A positive semidefinite matrix is of the form `L Lᴴ`. -/
theorem exists_mul_conjTranspose_eq {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) : ∃ L : Matrix ι ι ℂ, L * Lᴴ = C := by
  classical
  open scoped MatrixOrder in
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 hC.nonneg
  exact ⟨L, hL.symm⟩

/-- Linear images of centred proper complex Gaussians. -/
theorem map_mulVec_gaussian {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (L : Matrix κ ι ℂ) :
    (properComplexGaussianMeasure 0 C).map (fun z ↦ L.mulVec z) =
      properComplexGaussianMeasure 0 (L * C * Lᴴ) := by
  simpa using map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC L 0

/-- The sum of two independent centred proper complex Gaussian vectors. -/
theorem map_add_prod_gaussian {C₁ C₂ : Matrix ι ι ℂ} (h₁ : C₁.PosSemidef) (h₂ : C₂.PosSemidef) :
    ((properComplexGaussianMeasure 0 C₁).prod (properComplexGaussianMeasure 0 C₂)).map
        (fun p ↦ p.1 + p.2) = properComplexGaussianMeasure 0 (C₁ + C₂) := by
  obtain ⟨L₁, hL₁⟩ := exists_mul_conjTranspose_eq h₁
  obtain ⟨L₂, hL₂⟩ := exists_mul_conjTranspose_eq h₂
  set γ : Measure (ι → ℂ) := Measure.pi fun _ : ι ↦ properComplexGaussianScalar with hγ
  have e₁ : properComplexGaussianMeasure 0 C₁ = γ.map (fun z ↦ L₁.mulVec z) := by
    rw [hγ, map_mulVec_pi_properComplexGaussianScalar, hL₁]
  have e₂ : properComplexGaussianMeasure 0 C₂ = γ.map (fun z ↦ L₂.mulVec z) := by
    rw [hγ, map_mulVec_pi_properComplexGaussianScalar, hL₂]
  have hsum := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ ι ↦ ℂ)
    (fun _ ↦ properComplexGaussianScalar)
  have hm₁ : Measurable fun z : ι → ℂ ↦ L₁.mulVec z := by fun_prop
  have hm₂ : Measurable fun z : ι → ℂ ↦ L₂.mulVec z := by fun_prop
  rw [e₁, e₂, Measure.map_prod_map _ _ hm₁ hm₂, Measure.map_map (by fun_prop) (by fun_prop),
    hγ, ← hsum.map_eq, Measure.map_map (by fun_prop) hsum.measurable]
  have : (((fun p : (ι → ℂ) × (ι → ℂ) ↦ p.1 + p.2) ∘
        Prod.map (fun z ↦ L₁.mulVec z) (fun z ↦ L₂.mulVec z)) ∘
        MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι ↦ ℂ) =
      fun w ↦ (Matrix.fromCols L₁ L₂).mulVec w := by
    funext w
    rw [Matrix.fromCols_mulVec]
    rfl
  rw [this, map_mulVec_pi_properComplexGaussianScalar,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, hL₁, hL₂]

/-- One coordinate of a centred proper complex Gaussian is a multiple of a standard Gaussian. -/
theorem map_eval_gaussian {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    (properComplexGaussianMeasure 0 C).map (fun z ↦ z i) =
      stdComplexGaussian.map (fun w ↦ (√(C i i).re : ℂ) * w) := by
  have hd : 0 ≤ C i i := hC.diag_nonneg
  have hre : 0 ≤ (C i i).re := (Complex.nonneg_iff.1 hd).1
  have hC1 : C i i = ((C i i).re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 hd).2.symm)
  have h1 := map_comp_properComplexGaussianMeasure (0 : ι → ℂ) hC (fun _ : Unit ↦ i)
  have h2 := map_mulVec_gaussian (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef)
    ((√(C i i).re : ℂ) • (1 : Matrix Unit Unit ℂ))
  have h3 : (√(C i i).re : ℂ) • (1 : Matrix Unit Unit ℂ) * 1 *
      ((√(C i i).re : ℂ) • (1 : Matrix Unit Unit ℂ))ᴴ = C.submatrix (fun _ ↦ i) (fun _ ↦ i) := by
    ext a b
    simp only [mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      one_mul, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.submatrix_apply,
      smul_eq_mul, Subsingleton.elim b a, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre, ← hC1]
  rw [h3] at h2
  have h4 : (0 : ι → ℂ) ∘ (fun _ : Unit ↦ i) = 0 := rfl
  rw [h4, ← h2] at h1
  have h5 := congrArg (Measure.map fun z : Unit → ℂ ↦ z ()) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    at h5
  have h6 : (fun w : ℂ ↦ (√(C i i).re : ℂ) * w) ∘ (fun z : Unit → ℂ ↦ z ()) =
      (fun z : Unit → ℂ ↦ z ()) ∘
        fun z ↦ ((√(C i i).re : ℂ) • (1 : Matrix Unit Unit ℂ)).mulVec z := by
    funext z
    simp [Matrix.smul_mulVec]
  rw [stdComplexGaussian_eq, properComplexGaussianScalar_def,
    Measure.map_map (by fun_prop) (by fun_prop), h6]
  exact h5

/-- A coordinate of variance one is a standard complex Gaussian. -/
theorem hasLaw_eval_gaussian {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {i : ι} (hi : C i i = 1) :
    HasLaw (fun z ↦ z i) stdComplexGaussian (properComplexGaussianMeasure 0 C) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [map_eval_gaussian hC, hi]
  simp

/-- Moments of the standard complex Gaussian. -/
theorem integrable_norm_pow_stdComplexGaussian (n : ℕ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ n) stdComplexGaussian := by
  rw [stdComplexGaussian_eq]
  exact (memLp_id_properComplexGaussianScalar n (by simp)).integrable_norm_pow'

/-- Coordinates of a Gaussian vector have all moments. -/
theorem integrable_norm_eval_pow (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) (n : ℕ) :
    Integrable (fun z ↦ ‖z i‖ ^ n) (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i n (by simp)).integrable_norm_pow'

/-- The moments of one coordinate of a centred Gaussian vector. -/
theorem integral_norm_eval_pow {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) (n : ℕ) :
    ∫ z, ‖z i‖ ^ n ∂properComplexGaussianMeasure 0 C =
      √(C i i).re ^ n * ∫ w, ‖w‖ ^ n ∂stdComplexGaussian := by
  have hi : Measurable fun z : ι → ℂ ↦ z i := measurable_pi_apply i
  rw [← integral_map (φ := fun z : ι → ℂ ↦ z i) (f := fun w ↦ ‖w‖ ^ n) hi.aemeasurable
    (by fun_prop), map_eval_gaussian hC, integral_map (by fun_prop) (by fun_prop),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp [mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `E |g|² = 1`. -/
theorem integral_norm_sq_stdComplexGaussian : ∫ w, ‖w‖ ^ 2 ∂stdComplexGaussian = 1 := by
  rw [stdComplexGaussian_eq, integral_norm_sq_properComplexGaussianScalar]

/-- `E |g| ≤ 1`. -/
theorem integral_norm_stdComplexGaussian_le : ∫ w, ‖w‖ ∂stdComplexGaussian ≤ 1 := by
  have h1 : Integrable (fun w : ℂ ↦ ‖w‖) stdComplexGaussian := by
    simpa using integrable_norm_pow_stdComplexGaussian 1
  have h2 := integrable_norm_pow_stdComplexGaussian 2
  have h3 : ∫ w, ‖w‖ ∂stdComplexGaussian ≤ ∫ w, (‖w‖ ^ 2 + 1) / 2 ∂stdComplexGaussian := by
    refine integral_mono h1 ((h2.add (integrable_const 1)).div_const 2) fun w ↦ ?_
    nlinarith [sq_nonneg (‖w‖ - 1)]
  rw [integral_div, integral_add h2 (integrable_const 1), integral_norm_sq_stdComplexGaussian]
    at h3
  norm_num at h3
  exact h3

/-- A block diagonal covariance gives independence of the first coordinate from the others. -/
theorem indepFun_zero_succ_gaussian {n : ℕ} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hC : C.PosSemidef) (h0 : ∀ j : Fin n, C 0 j.succ = 0) (h0' : ∀ j : Fin n, C j.succ 0 = 0) :
    IndepFun (fun z ↦ z 0) (fun z (j : Fin n) ↦ z j.succ) (properComplexGaussianMeasure 0 C) := by
  set μ := properComplexGaussianMeasure 0 C
  let D₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun j ↦ if j = 0 then 1 else 0
  let D₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal fun j ↦ if j = 0 then 0 else 1
  have hD₁ : D₁ᴴ = D₁ := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  have hD₂ : D₂ᴴ = D₂ := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  have hsum : D₁ * C * D₁ᴴ + D₂ * C * D₂ᴴ = C := by
    rw [hD₁, hD₂]
    ext i j
    simp only [D₁, D₂, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
      simp [Fin.succ_ne_zero, h0, h0']
  have hPSD (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : (D * C * Dᴴ).PosSemidef :=
    hC.mul_mul_conjTranspose_same D
  have hmap : ((μ.prod μ).map fun p ↦ D₁.mulVec p.1 + D₂.mulVec p.2) = μ := by
    have h := map_add_prod_gaussian (hPSD D₁) (hPSD D₂)
    rw [hsum, ← map_mulVec_gaussian hC D₁, ← map_mulVec_gaussian hC D₂,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h
  have hf : Measurable fun z : Fin (n + 1) → ℂ ↦ z 0 := by fun_prop
  have hg : Measurable fun (z : Fin (n + 1) → ℂ) (j : Fin n) ↦ z j.succ := by fun_prop
  have hpair : μ.map (fun z ↦ (z 0, fun j : Fin n ↦ z j.succ)) =
      (μ.map fun z ↦ z 0).prod (μ.map fun z (j : Fin n) ↦ z j.succ) := by
    conv_lhs => rw [← hmap]
    rw [Measure.map_prod_map _ _ hf hg, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [D₁, D₂, Matrix.mulVec_diagonal]
    · simp [D₁, D₂, Matrix.mulVec_diagonal, Fin.succ_ne_zero]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).2 hpair

section Family

variable {T : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → T → ℂ}
  {Ξ : T → T → ℂ}

/-- The covariance matrices of a normalized Gaussian family are positive semidefinite. -/
theorem posSemidef_of_hasLaw (hΞ : ∀ t, Ξ t t = 1) (hlaw : ∀ (n : ℕ) (t : Fin n → T),
      HasLaw (fun ω j ↦ F ω (t j))
        (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)
    (n : ℕ) (t : Fin n → T) : (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef := by
  by_contra hC
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hC (by
      rw [Subsingleton.elim (Matrix.of fun j k : Fin 0 ↦ Ξ (t j) (t k)) 0]
      exact Matrix.PosSemidef.zero)
  let j : Fin n := ⟨0, hn⟩
  have h1 : (Matrix.of fun _ _ : Fin 1 ↦ Ξ (t j) (t j)) = 1 := by
    ext a b
    simp [hΞ, Matrix.one_apply, Subsingleton.elim a b]
  have h2 : HasLaw (fun ω ↦ F ω (t j)) stdComplexGaussian P := by
    have h := hlaw 1 fun _ ↦ t j
    rw [h1] at h
    exact (hasLaw_eval_gaussian Matrix.PosSemidef.one (i := (0 : Fin 1)) (by simp)).comp h
  have h3 : HasLaw (fun ω ↦ F ω (t j)) (Measure.dirac 0) P := by
    have h := hlaw n t
    rw [properComplexGaussianMeasure_of_not_posSemidef _ hC] at h
    have hd : HasLaw (fun z : Fin n → ℂ ↦ z j) (Measure.dirac 0) (Measure.dirac 0) := by
      refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
      rw [Measure.map_dirac' (measurable_pi_apply j)]
      rfl
    exact hd.comp h
  have h4 := h2.map_eq.symm.trans h3.map_eq
  have h5 : stdComplexGaussian {0} = 0 := by
    rw [stdComplexGaussian, withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_singleton]
    simp
  rw [h4] at h5
  simp at h5

/-- A normalized positive semidefinite kernel is bounded by one. -/
theorem norm_le_one_of_posSemidef (h1 : ∀ t, Ξ t t = 1)
    (hp : ∀ (n : ℕ) (t : Fin n → T), (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef)
    (t s : T) : ‖Ξ t s‖ ≤ 1 := by
  have h := hp 2 ![t, s]
  have hherm : Ξ s t = conj (Ξ t s) := by
    have := h.isHermitian.apply 1 0
    simpa using this.symm
  have hdet := h.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h1, mul_one, hherm, Complex.mul_conj] at hdet
  rw [sub_nonneg, ← Complex.ofReal_one, Complex.real_le_real, Complex.normSq_eq_norm_sq] at hdet
  nlinarith [norm_nonneg (Ξ t s)]

/-- A positive semidefinite kernel is Hermitian. -/
theorem conj_of_posSemidef
    (hp : ∀ (n : ℕ) (t : Fin n → T), (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef)
    (t s : T) : Ξ s t = conj (Ξ t s) := by
  have := (hp 2 ![t, s]).isHermitian.apply 1 0
  simpa using this.symm

end Family

variable {T : Type*} [MeasurableSpace T]

/-- The covariance function of a jointly measurable Gaussian family is measurable. -/
theorem measurable_covariance_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → T → ℂ} {Ξ : T → T → ℂ} (hF : Measurable (Function.uncurry F))
    (hΞ : ∀ t, Ξ t t = 1) (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P) :
    Measurable (Function.uncurry Ξ) := by
  have : IsProbabilityMeasure P := (hlaw 0 Fin.elim0).isProbabilityMeasure_iff.2 inferInstance
  have key : Function.uncurry Ξ = fun p : T × T ↦ ∫ ω, F ω p.1 * conj (F ω p.2) ∂P := by
    funext ⟨t, s⟩
    have h := hlaw 2 ![t, s]
    have hp := posSemidef_of_hasLaw hΞ hlaw 2 ![t, s]
    have h2 := h.integral_comp (f := fun z : Fin 2 → ℂ ↦ z 0 * conj (z 1))
      (by exact (by fun_prop : Measurable fun z : Fin 2 → ℂ ↦
        z 0 * conj (z 1)).aestronglyMeasurable)
    have h3 := integral_mul_conj_sub_properComplexGaussianMeasure 0 hp 0 1
    simp only [Pi.zero_apply, sub_zero, Complex.star_def] at h3
    rw [h3] at h2
    simpa [Function.comp_def] using h2.symm
  rw [key]
  have hm : Measurable fun q : (T × T) × Ω ↦ F q.2 q.1.1 * conj (F q.2 q.1.2) := by
    have h1 : Measurable fun q : (T × T) × Ω ↦ F q.2 q.1.1 :=
      hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun q : (T × T) × Ω ↦ F q.2 q.1.2 :=
      hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h1.mul (Complex.continuous_conj.measurable.comp h2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable


end RandomZeros
