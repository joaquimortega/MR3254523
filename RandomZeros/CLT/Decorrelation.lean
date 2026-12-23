/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.Gaussian

/-!
# Decorrelation of two almost independent pairs of Gaussian variables

First the effect of a small independent Gaussian perturbation on `E[G(x₀, x₁) H(x₂, x₃)]`, by
the Cauchy–Schwarz inequality.  Then `abs_covariance_le_sqrt`: if the covariances between the two
pairs are at most `κ`, both the law and its block diagonal part are `O(√κ)` away from their common
perturbation by covariance `2κ`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

universe v

/-- A function of `(x, y) ∈ ℂ²` with the growth used in `abs_covariance_le_sqrt` is
continuous. -/
theorem continuous_of_growth {G : ℂ × ℂ → ℝ}
    (hG : ∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Tendsto (fun y ↦ (1 + ‖y‖ + ‖x‖) ^ 2 * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous fun y : ℂ × ℂ ↦ (1 + ‖y‖ + ‖x‖) ^ 2 * ‖y - x‖ := by fun_prop
    simpa using hc.tendsto x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) h)
  exact hG y x

/-- The size of a function with the growth used in `abs_covariance_le_sqrt`. -/
theorem abs_le_of_growth {G : ℂ × ℂ → ℝ}
    (hG : ∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (h0 : |G 0| ≤ 1) (p : ℂ × ℂ) :
    |G p| ≤ (1 + ‖p‖) ^ 3 := by
  have h := hG p 0
  simp only [norm_zero, add_zero, sub_zero] at h
  have h1 := abs_sub_abs_le_abs_sub (G p) (G 0)
  have h2 := norm_nonneg p
  nlinarith [mul_nonneg h2 h2]

/-- A pair of coordinates of a vector is at most as long as the vector. -/
private lemma norm_pair_le {ι : Type*} [Fintype ι] (z : ι → ℂ) (i j : ι) : ‖(z i, z j)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact max_le (norm_le_pi_norm z i) (norm_le_pi_norm z j)

/-- The increment of the product `G(x₀, x₁) H(x₂, x₃)` under a perturbation of `x`. -/
private lemma abs_prod_growth_sub_le {G H : ℂ × ℂ → ℝ}
    (hG : ∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (hG0 : |G 0| ≤ 1)
    (hH : ∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (hH0 : |H 0| ≤ 1)
    (x n : Fin 4 → ℂ) :
    |G ((x + n) 0, (x + n) 1) * H ((x + n) 2, (x + n) 3) - G (x 0, x 1) * H (x 2, x 3)| ≤
      8 * ((1 + ‖x‖ + ‖n‖) ^ 5 * ‖n‖) := by
  set a := ‖x‖
  set b := ‖n‖
  have : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hxn : ‖x + n‖ ≤ a + b := norm_add_le _ _
  have key : ∀ (K : ℂ × ℂ → ℝ),
      (∀ x y, |K x - K y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |K 0| ≤ 1 → ∀ i j : Fin 4,
        |K ((x + n) i, (x + n) j) - K (x i, x j)| ≤ 4 * (1 + a + b) ^ 2 * b ∧
        |K ((x + n) i, (x + n) j)| ≤ (1 + a + b) ^ 3 ∧ |K (x i, x j)| ≤ (1 + a + b) ^ 3 := by
    intro K hK hK0 i j
    have h1 : ‖((x + n) i, (x + n) j)‖ ≤ a + b := (norm_pair_le _ i j).trans hxn
    have h2 : ‖(x i, x j)‖ ≤ a := norm_pair_le _ i j
    have h3 : ‖((x + n) i, (x + n) j) - (x i, x j)‖ ≤ b := by
      have : ((x + n) i, (x + n) j) - (x i, x j) = (n i, n j) := by
        ext <;> simp
      rw [this]
      exact norm_pair_le _ i j
    refine ⟨(hK _ _).trans ?_, (abs_le_of_growth hK hK0 _).trans ?_,
      (abs_le_of_growth hK hK0 _).trans ?_⟩
    · have h4 : 1 + ‖((x + n) i, (x + n) j)‖ + ‖(x i, x j)‖ ≤ 2 * (1 + a + b) := by linarith
      calc _ ≤ (2 * (1 + a + b)) ^ 2 * b := by gcongr
        _ = _ := by ring
    · gcongr ?_ ^ 3
      linarith
    · gcongr ?_ ^ 3
      linarith
  obtain ⟨g1, g2, g3⟩ := key G hG hG0 0 1
  obtain ⟨k1, k2, k3⟩ := key H hH hH0 2 3
  set g' := G ((x + n) 0, (x + n) 1)
  set g := G (x 0, x 1)
  set k' := H ((x + n) 2, (x + n) 3)
  set k := H (x 2, x 3)
  have e : g' * k' - g * k = (g' - g) * k' + g * (k' - k) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ (4 * (1 + a + b) ^ 2 * b) * (1 + a + b) ^ 3 +
        (1 + a + b) ^ 3 * (4 * (1 + a + b) ^ 2 * b) := by
        gcongr
    _ = _ := by ring

/-- The `10`th and `2`nd moments of a Gaussian vector of `ℂ⁴` with variances at most `3`. -/
private lemma sum_moment_le {C : Matrix (Fin 4) (Fin 4) ℂ} (hC : C.PosSemidef)
    (h3 : ∀ i, (C i i).re ≤ 3) :
    ∫ z, ∑ i, ‖z i‖ ^ 10 ∂properComplexGaussianMeasure 0 C ≤
      4 * (3 ^ 5 * ∫ w, ‖w‖ ^ 10 ∂stdComplexGaussian) := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_norm_eval_pow 0 C i 10]
  have : ∀ i : Fin 4, ∫ z, ‖z i‖ ^ 10 ∂properComplexGaussianMeasure 0 C ≤
      3 ^ 5 * ∫ w, ‖w‖ ^ 10 ∂stdComplexGaussian := by
    intro i
    rw [integral_norm_eval_pow hC]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ by positivity)
    have h0 : 0 ≤ (C i i).re := (Complex.nonneg_iff.1 hC.diag_nonneg).1
    calc √(C i i).re ^ 10 = (√(C i i).re ^ 2) ^ 5 := by ring
      _ = (C i i).re ^ 5 := by rw [Real.sq_sqrt h0]
      _ ≤ 3 ^ 5 := by gcongr; exact h3 i
  refine (Finset.sum_le_sum fun i _ ↦ this i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- The sup norm on `ℂ⁴` is at most the sum of the norms. -/
private lemma norm_le_sum_norm (x : Fin 4 → ℂ) : ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- A power of the norms is bounded by the sum of the powers of the coordinates. -/
theorem one_add_norm_pow_le (x n : Fin 4 → ℂ) :
    (1 + ‖x‖ + ‖n‖) ^ 10 ≤ 9 ^ 9 * (1 + (∑ i, ‖x i‖ ^ 10) + ∑ i, ‖n i‖ ^ 10) := by
  set f : Option (Fin 4 ⊕ Fin 4) → ℝ := fun o ↦
    o.elim 1 (Sum.elim (fun i ↦ ‖x i‖) (fun i ↦ ‖n i‖)) with hf
  have hf0 : ∀ o ∈ Finset.univ, 0 ≤ f o := by
    rintro (_ | i | i) _ <;> simp [hf]
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) hf0 9
  have e1 : ∑ o, f o = 1 + (∑ i, ‖x i‖) + ∑ i, ‖n i‖ := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp [hf, add_assoc]
  have e2 : ∑ o, f o ^ (9 + 1) = 1 + (∑ i, ‖x i‖ ^ 10) + ∑ i, ‖n i‖ ^ 10 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp [hf, add_assoc]
  rw [e1, e2] at h
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at h
  refine le_trans ?_ (h.trans_eq (by norm_num))
  gcongr <;> exact norm_le_sum_norm _

/-- The product `G(z₀, z₁) H(z₂, z₃)` of two functions with the growth of
`abs_covariance_le_sqrt` grows at most like `(1 + ‖z‖)⁶`. -/
private lemma abs_prod_growth_le {G H : ℂ × ℂ → ℝ}
    (hG : ∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (hG0 : |G 0| ≤ 1)
    (hH : ∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (hH0 : |H 0| ≤ 1)
    (z : Fin 4 → ℂ) : |G (z 0, z 1) * H (z 2, z 3)| ≤ (1 + ‖z‖) ^ 6 := by
  have h1 := abs_le_of_growth hG hG0 (z 0, z 1)
  have h2 := abs_le_of_growth hH hH0 (z 2, z 3)
  rw [abs_mul]
  calc _ ≤ (1 + ‖z‖) ^ 3 * (1 + ‖z‖) ^ 3 := by
        refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (abs_nonneg _) (by positivity)
        · gcongr; exact norm_pair_le z 0 1
        · gcongr; exact norm_pair_le z 2 3
    _ = _ := by ring

/-- For independent Gaussian vectors with variances at most `3`, `(1 + ‖x‖ + ‖n‖)⁵` is square
integrable, with a universal bound on the second moment. -/
private lemma memLp_one_add_norm_pow {C D : Matrix (Fin 4) (Fin 4) ℂ} (hC : C.PosSemidef)
    (hD : D.PosSemidef) (h3 : ∀ i, (C i i).re ≤ 3) (h3' : ∀ i, (D i i).re ≤ 3) :
    let μ := (properComplexGaussianMeasure 0 C).prod (properComplexGaussianMeasure 0 D)
    let U : (Fin 4 → ℂ) × (Fin 4 → ℂ) → ℝ := fun p ↦ (1 + ‖p.1‖ + ‖p.2‖) ^ 5
    MemLp U 2 μ ∧ ∫ p, U p ^ 2 ∂μ ≤ 9 ^ 9 * (1 +
      4 * (3 ^ 5 * ∫ w, ‖w‖ ^ 10 ∂stdComplexGaussian) +
      4 * (3 ^ 5 * ∫ w, ‖w‖ ^ 10 ∂stdComplexGaussian)) := by
  intro μ U
  have hUm : Continuous U := by fun_prop
  have hmom : ∀ (C' : Matrix (Fin 4) (Fin 4) ℂ),
      Integrable (fun z ↦ ∑ i, ‖z i‖ ^ 10) (properComplexGaussianMeasure 0 C') := fun C' ↦
    integrable_finsetSum _ fun i _ ↦ integrable_norm_eval_pow 0 C' i 10
  have i1 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ ∑ i, ‖p.1 i‖ ^ 10) μ :=
    (hmom C).comp_fst _
  have i2 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ ∑ i, ‖p.2 i‖ ^ 10) μ :=
    (hmom D).comp_snd _
  have i01 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ 1 + ∑ i, ‖p.1 i‖ ^ 10) μ :=
    (integrable_const 1).add i1
  have i0 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦
      9 ^ 9 * (1 + (∑ i, ‖p.1 i‖ ^ 10) + ∑ i, ‖p.2 i‖ ^ 10)) μ := (i01.add i2).const_mul _
  have hle : ∀ p, U p ^ 2 ≤ 9 ^ 9 * (1 + (∑ i, ‖p.1 i‖ ^ 10) + ∑ i, ‖p.2 i‖ ^ 10) := fun p ↦ by
    simp only [U, ← pow_mul]
    exact one_add_norm_pow_le _ _
  have hU2i : Integrable (fun p ↦ U p ^ 2) μ := by
    refine i0.mono' (hUm.pow 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle p
  refine ⟨(memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).2 hU2i,
    (integral_mono hU2i i0 hle).trans ?_⟩
  rw [integral_const_mul, integral_add i01 i2, integral_add (integrable_const 1) i1,
    show μ = (properComplexGaussianMeasure 0 C).prod (properComplexGaussianMeasure 0 D) from rfl,
    integral_fun_fst (μ := properComplexGaussianMeasure 0 C)
      (ν := properComplexGaussianMeasure 0 D) (fun z ↦ ∑ i, ‖z i‖ ^ 10),
    integral_fun_snd (μ := properComplexGaussianMeasure 0 C)
      (ν := properComplexGaussianMeasure 0 D) (fun z ↦ ∑ i, ‖z i‖ ^ 10)]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr
  · exact sum_moment_le hC h3
  · exact sum_moment_le hD h3'

/-- The second moment of the norm of a Gaussian vector of `ℂ⁴` with all variances `k`, seen as the
second factor of a product space. -/
private lemma memLp_norm_snd {D : Matrix (Fin 4) (Fin 4) ℂ} (hD : D.PosSemidef) {k : ℝ}
    (hk0 : 0 ≤ k) (hDk : ∀ i, (D i i).re = k) (μ : Measure (Fin 4 → ℂ)) [IsProbabilityMeasure μ] :
    let V : (Fin 4 → ℂ) × (Fin 4 → ℂ) → ℝ := fun p ↦ ‖p.2‖
    MemLp V 2 (μ.prod (properComplexGaussianMeasure 0 D)) ∧
      ∫ p, V p ^ 2 ∂μ.prod (properComplexGaussianMeasure 0 D) ≤ 4 * k := by
  intro V
  have hVm : Continuous V := by fun_prop
  have hV2le : ∀ p, V p ^ 2 ≤ ∑ i, ‖p.2 i‖ ^ 2 := by
    intro p
    have h : ‖p.2‖ ≤ √(∑ i, ‖p.2 i‖ ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i ↦ ‖p.2 i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 h
  have i3 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ ∑ i, ‖p.2 i‖ ^ 2)
      (μ.prod (properComplexGaussianMeasure 0 D)) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_norm_eval_pow 0 D i 2).comp_snd μ
  have hV2i : Integrable (fun p ↦ V p ^ 2) (μ.prod (properComplexGaussianMeasure 0 D)) := by
    refine i3.mono' (hVm.pow 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hV2le p
  refine ⟨(memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).2 hV2i,
    (integral_mono hV2i i3 hV2le).trans_eq ?_⟩
  rw [integral_fun_snd (μ := μ) (ν := properComplexGaussianMeasure 0 D)
    (fun z ↦ ∑ i, ‖z i‖ ^ 2)]
  simp only [probReal_univ, one_smul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_norm_eval_pow 0 D i 2]
  have : ∀ i : Fin 4, ∫ z, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure 0 D = k := by
    intro i
    rw [integral_norm_eval_pow hD, integral_norm_sq_stdComplexGaussian, mul_one, hDk i,
      Real.sq_sqrt hk0]
  rw [Finset.sum_congr rfl fun i _ ↦ this i]
  simp

/-- The effect of an independent Gaussian perturbation on `E[G(x₀,x₁) H(x₂,x₃)]`. -/
theorem abs_integral_prod_sub_le : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (C D : Matrix (Fin 4) (Fin 4) ℂ), C.PosSemidef → D.PosSemidef →
    (∀ i, (C i i).re ≤ 3) → ∀ k : ℝ, 0 ≤ k → k ≤ 2 → (∀ i, (D i i).re = k) →
    ∀ G H : ℂ × ℂ → ℝ,
      (∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |G 0| ≤ 1 →
      (∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |H 0| ≤ 1 →
      |(∫ z, G (z 0, z 1) * H (z 2, z 3) ∂properComplexGaussianMeasure 0 (C + D)) -
        ∫ z, G (z 0, z 1) * H (z 2, z 3) ∂properComplexGaussianMeasure 0 C| ≤ A * √k := by
  set m := ∫ w, ‖w‖ ^ 10 ∂stdComplexGaussian
  have : 0 ≤ m := integral_nonneg fun _ ↦ by positivity
  set B : ℝ := 9 ^ 9 * (1 + 4 * (3 ^ 5 * m) + 4 * (3 ^ 5 * m))
  have : 0 ≤ B := by positivity
  refine ⟨16 * √B, by positivity, fun C D hC hD h3 k hk0 hk2 hDk G H hG hG0 hH hH0 ↦ ?_⟩
  set μ := properComplexGaussianMeasure 0 C
  set ν := properComplexGaussianMeasure 0 D
  set F : (Fin 4 → ℂ) → ℝ := fun z ↦ G (z 0, z 1) * H (z 2, z 3)
  have hFc : Continuous F := by
    have h1 := continuous_of_growth hG
    have h2 := continuous_of_growth hH
    exact (h1.comp (by fun_prop)).mul (h2.comp (by fun_prop))
  -- the two factors of the Cauchy–Schwarz inequality
  set U : (Fin 4 → ℂ) × (Fin 4 → ℂ) → ℝ := fun p ↦ (1 + ‖p.1‖ + ‖p.2‖) ^ 5 with hU
  set V : (Fin 4 → ℂ) × (Fin 4 → ℂ) → ℝ := fun p ↦ ‖p.2‖
  obtain ⟨hUL, hUB⟩ := memLp_one_add_norm_pow hC hD h3 fun i ↦ by rw [hDk i]; linarith
  change MemLp U 2 (μ.prod ν) at hUL
  change ∫ p, U p ^ 2 ∂μ.prod ν ≤ B at hUB
  obtain ⟨hVL, hVB⟩ := memLp_norm_snd hD hk0 hDk μ
  change MemLp V 2 (μ.prod ν) at hVL
  change ∫ p, V p ^ 2 ∂μ.prod ν ≤ 4 * k at hVB
  have hCS : ∫ p, U p * V p ∂μ.prod ν ≤ √B * √(4 * k) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.prod ν) Real.HolderConjugate.two_two
      (f := U) (g := V) (ae_of_all _ fun p ↦ by positivity)
      (ae_of_all _ fun p ↦ norm_nonneg _) (by simpa using hUL) (by simpa using hVL)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hUB) (Real.sqrt_le_sqrt hVB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hFb : ∀ z, |F z| ≤ (1 + ‖z‖) ^ 6 := abs_prod_growth_le hG hG0 hH hH0
  have i0 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ U p ^ 2) (μ.prod ν) :=
    hUL.integrable_sq
  have hF1 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ F p.1) (μ.prod ν) := by
    refine i0.mono' (hFc.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, hU]
    simp only [← pow_mul]
    refine (hFb _).trans ?_
    have h1 : 1 ≤ 1 + ‖p.1‖ := le_add_of_nonneg_right (norm_nonneg _)
    exact (pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 5 * 2)).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (norm_nonneg _)) _)
  have hF2 : Integrable (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) ↦ F (p.1 + p.2)) (μ.prod ν) := by
    refine i0.mono' (hFc.comp continuous_add).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, hU]
    simp only [← pow_mul]
    refine (hFb _).trans ?_
    have h1 : 1 ≤ 1 + ‖p.1‖ + ‖p.2‖ := by linarith [norm_nonneg p.1, norm_nonneg p.2]
    have h2 : 1 + ‖p.1 + p.2‖ ≤ 1 + ‖p.1‖ + ‖p.2‖ := by linarith [norm_add_le p.1 p.2]
    exact (pow_le_pow_left₀ (by positivity) h2 6).trans
      (pow_le_pow_right₀ h1 (by norm_num : 6 ≤ 5 * 2))
  have e1 : ∫ z, F z ∂properComplexGaussianMeasure 0 (C + D) = ∫ p, F (p.1 + p.2) ∂μ.prod ν := by
    rw [← map_add_prod_gaussian hC hD, integral_map (by fun_prop) hFc.aestronglyMeasurable]
  have e2 : ∫ z, F z ∂μ = ∫ p, F p.1 ∂μ.prod ν := by
    rw [integral_fun_fst (μ := μ) (ν := ν) F]
    simp
  change |(∫ z, F z ∂properComplexGaussianMeasure 0 (C + D)) - ∫ z, F z ∂μ| ≤ _
  rw [e1, e2, ← integral_sub hF2 hF1, ← Real.norm_eq_abs]
  have hUV : Integrable (fun p ↦ 8 * (U p * V p)) (μ.prod ν) := (hUL.integrable_mul hVL).const_mul 8
  refine (norm_integral_le_of_norm_le hUV (ae_of_all _ fun p ↦ ?_)).trans ?_
  · exact abs_prod_growth_sub_le hG hG0 hH hH0 p.1 p.2
  rw [integral_const_mul]
  have e4 : √(4 * k) = 2 * √k := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e4] at hCS
  linarith

/-- The covariance matrix of `(X 0, X 1, X 2, X 3)` with the covariances between the two pairs
removed. -/
private def blockPart (S : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i.val < 2 ↔ j.val < 2) then S i j else 0

/-- The projection of `ℂ⁴` onto the first two coordinates. -/
private def proj₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, 0, 0]

/-- The projection of `ℂ⁴` onto the last two coordinates. -/
private def proj₂ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![0, 0, 1, 1]

/-- The block diagonal part is the sum of the two compressions of `S`. -/
private lemma blockPart_eq (S : Matrix (Fin 4) (Fin 4) ℂ) :
    blockPart S = proj₁ * S * proj₁ᴴ + proj₂ * S * proj₂ᴴ := by
  have h₁ : proj₁ᴴ = proj₁ := by
    rw [proj₁, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  have h₂ : proj₂ᴴ = proj₂ := by
    rw [proj₂, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  ext i j
  rw [h₁, h₂, proj₁, proj₂]
  simp only [blockPart, Matrix.of_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- The block diagonal part of a positive semidefinite matrix is positive semidefinite. -/
private lemma posSemidef_blockPart {S : Matrix (Fin 4) (Fin 4) ℂ} (hS : S.PosSemidef) :
    (blockPart S).PosSemidef := by
  rw [blockPart_eq]
  exact (hS.mul_mul_conjTranspose_same _).add (hS.mul_mul_conjTranspose_same _)

/-- If the covariances between the two pairs are at most `κ`, adding `2κ` times the identity to
`S` dominates the block diagonal part of `S`. -/
private lemma posSemidef_add_sub_blockPart {S : Matrix (Fin 4) (Fin 4) ℂ} (hS : S.PosSemidef)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (h02 : ‖S 0 2‖ ≤ κ) (h03 : ‖S 0 3‖ ≤ κ) (h12 : ‖S 1 2‖ ≤ κ)
    (h13 : ‖S 1 3‖ ≤ κ) :
    (S + Matrix.diagonal (fun _ ↦ ((2 * κ : ℝ) : ℂ)) - blockPart S).PosSemidef := by
  set k : ℝ := 2 * κ with hk
  set N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun _ ↦ (k : ℂ) with hN
  have hNp : N.PosSemidef := Matrix.PosSemidef.diagonal fun _ ↦ by
    exact Complex.zero_le_real.2 (by positivity)
  set D := blockPart S
  have hDp : D.PosSemidef := posSemidef_blockPart hS
  have hDe : ∀ i j : Fin 4, D i j = if (i.val < 2 ↔ j.val < 2) then S i j else 0 :=
    fun _ _ ↦ rfl
  set V : Matrix (Fin 4) (Fin 4) ℂ := S + N - D
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine (hS.isHermitian.add hNp.isHermitian).sub hDp.isHermitian
  have hherm : (star x ⬝ᵥ V.mulVec x).im = 0 :=
    Matrix.IsHermitian.im_star_dotProduct_mulVec_self
      ((hS.isHermitian.add hNp.isHermitian).sub hDp.isHermitian) x
  rw [Complex.nonneg_iff]
  refine ⟨?_, hherm.symm⟩
  -- the real part of the quadratic form
  set c : ℂ := ∑ i ∈ ({0, 1} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
    conj (x i) * S i j * x j with hc
  have hform : star x ⬝ᵥ V.mulVec x = (k : ℂ) * (∑ i, conj (x i) * x i) + (c + conj c) := by
    have h01 : ∀ (f : Fin 4 → ℂ), ∑ i ∈ ({0, 1} : Finset (Fin 4)), f i = f 0 + f 1 :=
      fun f ↦ Finset.sum_pair (by decide)
    have h23 : ∀ (f : Fin 4 → ℂ), ∑ i ∈ ({2, 3} : Finset (Fin 4)), f i = f 2 + f 3 :=
      fun f ↦ Finset.sum_pair (by decide)
    have hsym : ∀ i j, conj (S i j) = S j i := fun i j ↦ hS.isHermitian.apply j i
    have hVe : ∀ i j, V i j = S i j + N i j - D i j := fun _ _ ↦ rfl
    rw [hc]
    simp only [h01, h23, map_add, map_mul, Complex.conj_conj, hsym, dotProduct,
      Matrix.mulVec, Pi.star_apply, Complex.star_def, Fin.sum_univ_four, hVe, hDe, hN,
      Matrix.diagonal_apply]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq,
      ↓reduceIte, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.ofNat_pos, Nat.one_lt_ofNat,
      Nat.lt_irrefl, show ¬ (3 < 2) by norm_num, iff_true, iff_false, not_true_eq_false,
      add_zero, sub_zero]
    ring
  have hsq : (∑ i, conj (x i) * x i) = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  rw [hform, hsq, Complex.add_conj, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]
  have hcb : ‖c‖ ≤ κ * ((‖x 0‖ + ‖x 1‖) * (‖x 2‖ + ‖x 3‖)) := by
    have hterm : ∀ i j : Fin 4, ‖S i j‖ ≤ κ →
        ‖conj (x i) * S i j * x j‖ ≤ κ * (‖x i‖ * ‖x j‖) := by
      intro i j h
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc ‖x i‖ * ‖S i j‖ * ‖x j‖ ≤ ‖x i‖ * κ * ‖x j‖ := by gcongr
        _ = _ := by ring
    rw [hc, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    refine (add_le_add (add_le_add (hterm 0 2 h02) (hterm 0 3 h03))
      (add_le_add (hterm 1 2 h12) (hterm 1 3 h13))).trans_eq ?_
    ring
  have hre : -‖c‖ ≤ c.re := (abs_le.1 (Complex.abs_re_le_norm c)).1
  rw [Fin.sum_univ_four, hk]
  nlinarith [mul_nonneg hκ0 (sq_nonneg (‖x 0‖ + ‖x 1‖ - (‖x 2‖ + ‖x 3‖))),
    mul_nonneg hκ0 (sq_nonneg (‖x 0‖ - ‖x 1‖)), mul_nonneg hκ0 (sq_nonneg (‖x 2‖ - ‖x 3‖))]

/-- Under the block diagonal covariance, the mean of `G(z₀, z₁) H(z₂, z₃)` is the product of
the means. -/
private lemma integral_prod_blockPart {S : Matrix (Fin 4) (Fin 4) ℂ} (hS : S.PosSemidef)
    {G H : ℂ × ℂ → ℝ} (hG : Continuous G) (hH : Continuous H) :
    ∫ z, G (z 0, z 1) * H (z 2, z 3) ∂properComplexGaussianMeasure 0 (blockPart S) =
      (∫ z, G (z 0, z 1) ∂properComplexGaussianMeasure 0 S) *
        ∫ z, H (z 2, z 3) ∂properComplexGaussianMeasure 0 S := by
  set μ := properComplexGaussianMeasure 0 S
  have hPSD (L : Matrix (Fin 4) (Fin 4) ℂ) : (L * S * Lᴴ).PosSemidef :=
    hS.mul_mul_conjTranspose_same L
  have hmap : (μ.prod μ).map (fun p ↦ proj₁.mulVec p.1 + proj₂.mulVec p.2) =
      properComplexGaussianMeasure 0 (blockPart S) := by
    have h := map_add_prod_gaussian (hPSD proj₁) (hPSD proj₂)
    rw [← blockPart_eq, ← map_mulVec_gaussian hS proj₁, ← map_mulVec_gaussian hS proj₂,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h
  have hFc : Continuous fun z : Fin 4 → ℂ ↦ G (z 0, z 1) * H (z 2, z 3) :=
    (hG.comp (by fun_prop)).mul (hH.comp (by fun_prop))
  rw [← hmap, integral_map (by fun_prop) hFc.aestronglyMeasurable,
    ← integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ G (z 0, z 1)) (fun z ↦ H (z 2, z 3))]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp [proj₁, proj₂, Matrix.mulVec_diagonal]

/-- A function of two coordinates of a Gaussian vector, with the growth of
`abs_covariance_le_sqrt`, is square integrable. -/
private lemma memLp_growth_gaussian {K : ℂ × ℂ → ℝ}
    (hK : ∀ x y, |K x - K y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) (hK0 : |K 0| ≤ 1)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    MemLp (fun z : Fin 4 → ℂ ↦ K (z i, z j)) 2 (properComplexGaussianMeasure 0 S) := by
  have hKc : Continuous fun z : Fin 4 → ℂ ↦ K (z i, z j) :=
    (continuous_of_growth hK).comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq hKc.aestronglyMeasurable]
  have hb : Integrable (fun z : Fin 4 → ℂ ↦ 9 ^ 9 * (1 + (∑ l, ‖z l‖ ^ 10) +
      ∑ _l : Fin 4, ‖(0 : ℂ)‖ ^ 10)) (properComplexGaussianMeasure 0 S) :=
    (((integrable_const 1).add (integrable_finsetSum _ fun l _ ↦
      integrable_norm_eval_pow 0 S l 10)).add (integrable_const _)).const_mul _
  refine hb.mono' (hKc.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 := (abs_le_of_growth hK hK0 (z i, z j)).trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_pair_le z i j] : 1 + ‖(z i, z j)‖ ≤ 1 + ‖z‖) 3)
  have h2 := one_add_norm_pow_le z 0
  simp only [norm_zero, add_zero, Pi.zero_apply] at h2 ⊢
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_trans ?_ h2)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)

/-- Functions of two almost independent pairs of Gaussian variables are almost uncorrelated.  Here
`κ` bounds the four covariances between the pairs `(X 0, X 1)` and `(X 2, X 3)`. -/
theorem abs_covariance_le_sqrt : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin 4 → ℂ)
      (S : Matrix (Fin 4) (Fin 4) ℂ), S.PosSemidef → (∀ i, S i i = 1) →
      HasLaw X (properComplexGaussianMeasure 0 S) P →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ‖S 0 2‖ ≤ κ → ‖S 0 3‖ ≤ κ → ‖S 1 2‖ ≤ κ → ‖S 1 3‖ ≤ κ →
    ∀ G H : ℂ × ℂ → ℝ,
      (∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |G 0| ≤ 1 →
      (∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |H 0| ≤ 1 →
      |covariance (fun ω ↦ G (X ω 0, X ω 1)) (fun ω ↦ H (X ω 2, X ω 3)) P| ≤ C * √κ := by
  obtain ⟨A, hA0, hA⟩ := abs_integral_prod_sub_le
  refine ⟨2 * A * √2 + 1, by positivity, ?_⟩
  intro Ω _ P X S hS hS1 hX κ hκ0 hκ1 h02 h03 h12 h13 G H hG hG0 hH hH0
  set μ := properComplexGaussianMeasure 0 S
  have hPr : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.2 inferInstance
  set k : ℝ := 2 * κ with hk
  set N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun _ ↦ (k : ℂ) with hN
  have hNp : N.PosSemidef := Matrix.PosSemidef.diagonal fun _ ↦ by
    exact Complex.zero_le_real.2 (by positivity)
  set D := blockPart S with hD
  have hDp : D.PosSemidef := posSemidef_blockPart hS
  have hDe : ∀ i : Fin 4, D i i = S i i := fun i ↦ by simp [hD, blockPart]
  set V : Matrix (Fin 4) (Fin 4) ℂ := S + N - D with hV
  have hVp : V.PosSemidef := posSemidef_add_sub_blockPart hS hκ0 h02 h03 h12 h13
  set F : (Fin 4 → ℂ) → ℝ := fun z ↦ G (z 0, z 1) * H (z 2, z 3)
  have hGc := continuous_of_growth hG
  have hHc := continuous_of_growth hH
  have hFc : Continuous F := (hGc.comp (by fun_prop)).mul (hHc.comp (by fun_prop))
  have hkle : k ≤ 2 := by linarith
  have hk0 : 0 ≤ k := by positivity
  have hNk : ∀ i, (N i i).re = k := fun i ↦ by simp [hN]
  have hVk : ∀ i, (V i i).re = k := fun i ↦ by
    have : V i i = (k : ℂ) := by
      rw [hV, Matrix.sub_apply, Matrix.add_apply, hDe, hN,
        Matrix.diagonal_apply_eq]
      ring
    rw [this, Complex.ofReal_re]
  have b1 := hA S N hS hNp (fun i ↦ by rw [hS1]; norm_num) k hk0 hkle hNk G H hG hG0 hH hH0
  have b2 := hA D V hDp hVp (fun i ↦ by rw [hDe, hS1]; norm_num) k hk0 hkle
    hVk G H hG hG0 hH hH0
  have hDV : D + V = S + N := by
    rw [hV]
    abel
  rw [hDV] at b2
  have hbound : |(∫ z, F z ∂μ) - (∫ z, G (z 0, z 1) ∂μ) * ∫ z, H (z 2, z 3) ∂μ| ≤
      2 * A * √k := by
    rw [← integral_prod_blockPart hS hGc hHc]
    have h1 := abs_sub_le (∫ z, F z ∂μ) (∫ z, F z ∂properComplexGaussianMeasure 0 (S + N))
      (∫ z, F z ∂properComplexGaussianMeasure 0 D)
    rw [abs_sub_comm] at b1
    change |(∫ z, F z ∂μ) - ∫ z, F z ∂properComplexGaussianMeasure 0 (S + N)| ≤ A * √k at b1
    change |(∫ z, F z ∂properComplexGaussianMeasure 0 (S + N)) -
      ∫ z, F z ∂properComplexGaussianMeasure 0 D| ≤ A * √k at b2
    linarith
  -- back to `P`
  have hint : ∀ f : (Fin 4 → ℂ) → ℝ, Continuous f → ∫ ω, f (X ω) ∂P = ∫ z, f z ∂μ := fun f hf ↦
    hX.integral_comp hf.aestronglyMeasurable
  have hmem : ∀ (K : ℂ × ℂ → ℝ),
      (∀ x y, |K x - K y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |K 0| ≤ 1 → ∀ i j : Fin 4,
        MemLp (fun ω ↦ K (X ω i, X ω j)) 2 P := by
    intro K hK hK0 i j
    have hm : MemLp (fun z : Fin 4 → ℂ ↦ K (z i, z j)) 2 μ := memLp_growth_gaussian hK hK0 S i j
    rw [← hX.map_eq] at hm
    exact hm.comp_of_map hX.aemeasurable
  rw [covariance_eq_sub (hmem G hG hG0 0 1) (hmem H hH hH0 2 3)]
  simp only [Pi.mul_apply]
  rw [hint F hFc, hint (fun z ↦ G (z 0, z 1)) (hGc.comp (by fun_prop)),
    hint (fun z ↦ H (z 2, z 3)) (hHc.comp (by fun_prop))]
  refine hbound.trans ?_
  rw [hk, Real.sqrt_mul (by norm_num)]
  nlinarith [Real.sqrt_nonneg κ, Real.sqrt_nonneg 2]

end RandomZeros
