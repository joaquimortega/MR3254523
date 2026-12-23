/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.MeanVariance

/-!
# Lower bound for the variance of the smooth linear statistics

The lower bound of Theorem 1.3.  The proof in the paper has a gap, because the radii `ρ_L` at
different points of the support are not comparable uniformly in `L`; the argument here is different
(see `NOTEBOOK.md`).

## Implementation notes

* NOTEBOOK (p. 756): the error term of the paper is `∫ |Δψ| o(ρ_L²)`, not `o(∫ (Δψ)² ρ_L²)`; the
  proof here uses one large term of the series of the dilogarithm instead.
* SIMPLIFICATION: the positivity of `∬ h h |θ|^{2n}` is obtained by integrating the quadratic form
  of the matrix `(|θ(zᵢ, zⱼ)|^{2n})` over independent points, instead of an `ℓ²` expansion.
* In `le_integral_mul_corr_pow` the far part is bounded using only `∫ |θ(z, w)| dm(w)`, by symmetry.
  The hypothesis `0 ≤ A z` of the statement is not used.
* In `abs_sub_sq_le_of_taylor` the gradient is recovered from the directional derivatives by
  `π |∇h|² ≤ |∇h| ∫ |∂_e h| de`, instead of the exact value `4 |∇h|` of the integral.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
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

open scoped ComplexOrder in
/-- The finite quadratic forms of `|θ|^{2n}` with real coefficients are nonnegative (Schur). -/
private theorem sum_mul_corr_pow_nonneg {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) {ι : Type*}
    [Fintype ι] (x : ι → ℝ) (t : ι → ℂ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, x i * x j * ‖corr u (t i) (t j)‖ ^ (2 * n) := by
  have h1 := posSemidef_corr hu.summable t
  have h2 := h1.hadamard h1.transpose
  have h3 : ∀ m : ℕ, (Matrix.of fun i j ↦
      (corr u (t i) (t j) * corr u (t j) (t i)) ^ m).PosSemidef := by
    intro m
    induction m with
    | zero =>
      have := Matrix.posSemidef_vecMulVec_self_star (fun _ : ι ↦ (1 : ℂ))
      convert this using 1
      ext i j
      simp [Matrix.vecMulVec_apply]
    | succ m ih =>
      convert ih.hadamard h2 using 1
      ext i j
      simp [Matrix.hadamard_apply, pow_succ]
  have h4 := (h3 n).dotProduct_mulVec_nonneg fun i ↦ (x i : ℂ)
  have hsymm (i j : ι) : corr u (t j) (t i) = conj (corr u (t i) (t j)) := by
    rw [corr, corr, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]
  have h5 : (star fun i ↦ (x i : ℂ)) ⬝ᵥ (Matrix.of fun i j ↦
      (corr u (t i) (t j) * corr u (t j) (t i)) ^ n).mulVec (fun i ↦ (x i : ℂ)) =
      ((∑ i, ∑ j, x i * x j * ‖corr u (t i) (t j)‖ ^ (2 * n) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm i j, Complex.mul_conj', ← pow_mul]
    push_cast
    ring
  rw [h5] at h4
  exact_mod_cast h4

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

/-- `|θ|` is continuous when the kernel does not vanish on the diagonal. -/
theorem continuous_norm_corr {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖ := by
  have h2 : Continuous fun w ↦ covKernel u w w :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  refine (hu.continuous_covKernel.div (Complex.continuous_ofReal.comp
    (((Complex.continuous_re.comp (h2.comp continuous_fst)).mul
      (Complex.continuous_re.comp (h2.comp continuous_snd))).sqrt)) fun q ↦ ?_).norm
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (hK q.1) (hK q.2))).ne'

/-- The lower bound `∫ |θ(z, w)|^{2n} dm(w) ≥ π ρ(z)² / (4 C n)`, from `1 - |θ|² ≤ C q²`. -/
theorem le_integral_norm_corr_pow {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {z : ℂ} {C₀ : ℝ}
    {n : ℕ} (hC₀0 : 0 < C₀) (hn0 : (0 : ℝ) < n) (hρ : 0 < massRadius μ z)
    (hcont : Continuous fun w ↦ ‖corr u z w‖) (hint : Integrable fun w ↦ ‖corr u z w‖)
    (hpow : ∀ w, ‖corr u z w‖ ^ (2 * n) ≤ ‖corr u z w‖)
    (hsub : ∀ w, 1 - ‖corr u z w‖ ^ 2 ≤ C₀ * qdist μ z w ^ 2) :
    Real.pi / (4 * C₀) / n * massRadius μ z ^ 2 ≤ ∫ w, ‖corr u z w‖ ^ (2 * n) := by
  set r := massRadius μ z / √(2 * C₀ * n) with hr
  have h2Cn : 0 < 2 * C₀ * n := by positivity
  have hr0 : 0 < r := div_pos hρ (Real.sqrt_pos.2 h2Cn)
  have hr2 : r ^ 2 = massRadius μ z ^ 2 / (2 * C₀ * n) := by
    rw [hr, div_pow, Real.sq_sqrt h2Cn.le]
  have hi : Integrable fun w ↦ ‖corr u z w‖ ^ (2 * n) :=
    hint.mono' (hcont.pow
      _).aestronglyMeasurable (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpow w)
  have hhalf : ∀ w ∈ ball z r, (1 : ℝ) / 2 ≤ ‖corr u z w‖ ^ (2 * n) := by
    intro w hw
    rw [mem_ball'] at hw
    have h1 : 1 - ‖corr u z w‖ ^ 2 ≤ (2 * n : ℝ)⁻¹ := by
      have h2 : qdist μ z w ^ 2 ≤ (2 * C₀ * n)⁻¹ := by
        have h3 : dist z w ^ 2 ≤ r ^ 2 := by
          have := dist_nonneg (x := z) (y := w)
          gcongr
        rw [qdist, div_pow, div_le_iff₀ (pow_pos hρ 2)]
        exact h3.trans_eq (hr2.trans (by ring))
      refine (hsub w).trans ?_
      refine (mul_le_mul_of_nonneg_left h2 hC₀0.le).trans_eq ?_
      field_simp
    have hb := one_add_mul_le_pow (a := ‖corr u z w‖ ^ 2 - 1)
      (by nlinarith [norm_nonneg (corr u z w)]) n
    rw [add_sub_cancel, ← pow_mul] at hb
    refine le_trans ?_ hb
    have h4 : (n : ℝ) * (1 - ‖corr u z w‖ ^ 2) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left h1 hn0.le).trans_eq ?_
      field_simp
    linarith
  have h5 : ∫ _ in ball z r, (1 : ℝ) / 2 ≤ ∫ w in ball z r, ‖corr u z w‖ ^ (2 * n) :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
      measurableSet_ball hhalf
  have h6 := h5.trans (setIntegral_le_integral hi (.of_forall fun w ↦ by positivity))
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_eq_ofReal z hr0.le,
    ENNReal.toReal_ofReal (by positivity), hr2] at h6
  refine le_trans (le_of_eq ?_) h6
  field_simp
  ring

/-- The second moment of a Gaussian, centred at `z`. -/
private theorem integral_norm_sub_sq_mul_exp (z : ℂ) {b : ℝ} (hb : 0 < b) :
    (Integrable fun w : ℂ ↦ ‖z - w‖ ^ 2 * Real.exp (-b * ‖z - w‖ ^ 2)) ∧
      ∫ w : ℂ, ‖z - w‖ ^ 2 * Real.exp (-b * ‖z - w‖ ^ 2) = Real.pi / b ^ 2 := by
  have h1 := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) one_le_two
    (by norm_num) hb
  have e : (2 * Real.pi / 2) * b ^ (-(2 + 2) / 2 : ℝ) * Real.Gamma ((2 + 2) / 2) =
      Real.pi / b ^ 2 := by
    rw [show ((2 : ℝ) + 2) / 2 = 2 by norm_num, Real.Gamma_two,
      show (-(2 + 2) / 2 : ℝ) = -2 by norm_num, Real.rpow_neg hb.le, Real.rpow_two]
    ring
  rw [e] at h1
  simp only [Real.rpow_two] at h1
  have h2 : Integrable fun x : ℂ ↦ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := by
    by_contra hc
    rw [integral_undef hc] at h1
    exact (div_pos Real.pi_pos (pow_pos hb 2)).ne h1
  exact ⟨h2.comp_sub_left z, (integral_sub_left_eq_self
    (fun x : ℂ ↦ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) volume z).trans h1⟩

/-- `h(z)² |θ(z, w)|` is integrable, with integral at most `C₁ ∫ h² ρ²`. -/
private theorem integrable_sq_mul_norm_corr {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {h : ℂ → ℝ} {C₁ : ℝ}
    (hh : Continuous h) (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖)
    (hhρ : Integrable fun z ↦ h z ^ 2 * massRadius μ z ^ 2)
    (H : ∀ z, (Integrable fun w ↦ ‖corr u z w‖) ∧ ∫ w, ‖corr u z w‖ ≤ C₁ * massRadius μ z ^ 2) :
    Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, h p.1 ^ 2 * ‖corr u p.1 p.2‖ ∂volume.prod volume ≤
        C₁ * ∫ z, h z ^ 2 * massRadius μ z ^ 2 := by
  set F : ℂ × ℂ → ℝ := fun p ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ with hF
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (((hh.comp continuous_fst).pow 2).mul hcorr).aestronglyMeasurable
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm]
    refine ⟨.of_forall fun z ↦ ((H z).1.const_mul (h z ^ 2)), ?_⟩
    refine (hhρ.const_mul C₁).mono' hFm.norm.integral_prod_right' (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (w : ℂ) : ‖F (z, w)‖ = h z ^ 2 * ‖corr u z w‖ := Real.norm_of_nonneg (by positivity)
    simp only [e]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H z).2 (sq_nonneg _)).trans_eq (by ring)
  have hFint : ∫ p, F p ∂volume.prod volume ≤ C₁ * ∫ z, h z ^ 2 * massRadius μ z ^ 2 := by
    rw [integral_prod _ hFi, ← integral_const_mul]
    refine integral_mono hFi.integral_prod_left (hhρ.const_mul _) fun z ↦ ?_
    simp only [hF]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H z).2 (sq_nonneg _)).trans_eq (by ring)
  exact ⟨hFi, hFint⟩

/-- The estimate for one term: with `a = Δψ` and `A z` a bound for the gradient of `a` on
`D(z, ρ(z)/4)`,
`∬ a a |θ|^{2n} ≥ (c/n - C qⁿ) ∫ a² ρ² - (C/n²) ∫ A² ρ⁴`. -/
theorem le_integral_mul_corr_pow (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' C' q : ℝ, 0 < c' ∧ 0 < C' ∧
    0 < q ∧ q < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ n : ℕ, 1 ≤ n →
    ∀ h A : ℂ → ℝ, Continuous h → HasCompactSupport h → Measurable A → (∀ z, 0 ≤ A z) →
      (∀ z w, dist z w < massRadius μ z / 4 → |h z - h w| ≤ A z * dist z w) →
      (Integrable fun z ↦ A z ^ 2 * massRadius μ z ^ 4) →
      (c' / n - C' * q ^ n) * (∫ z, h z ^ 2 * massRadius μ z ^ 2) -
          C' / n ^ 2 * (∫ z, A z ^ 2 * massRadius μ z ^ 4) ≤
        ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) := by
  obtain ⟨C₁, -, H⟩ := integral_norm_corr_le Cd C c ε
  set C₀ := max C 1
  have hC₀1 : 1 ≤ C₀ := le_max_right _ _
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀1
  set q : ℝ := 1 - (16 * C₀)⁻¹
  have hq0 : 0 < q := by
    have : (16 * C₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hq1 : q < 1 := by
    have : 0 < (16 * C₀)⁻¹ := inv_pos.2 (by linarith)
    linarith
  set C' := max (2 * C₁ / q) (Real.pi * C₀ ^ 2)
  have hC'0 : 0 < C' := lt_max_of_lt_right (mul_pos Real.pi_pos (pow_pos hC₀0 2))
  refine ⟨Real.pi / (4 * C₀), C', q, div_pos Real.pi_pos (by linarith), hC'0, hq0, hq1, ?_⟩
  intro φ μ hφ hμ u hu n hn h A hh hhc hAm _ hA hAi
  have hD := hφ.isDoublingMeasure hμ
  have hg := hu.isGAFSystem hφ
  have hC : 0 < C := one_pos.trans_le hu.one_le
  have hCC : C₀ = C := max_eq_left hu.one_le
  have hK (z : ℂ) : 0 < (covKernel u z z).re :=
    (mul_pos (inv_pos.2 hC) (Real.exp_pos _)).trans_le (hu.le_diag z)
  have hρc := continuous_massRadius μ
  have hρ0 := hD.massRadius_pos
  have hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖ := continuous_norm_corr hg hK
  have h1θ (z w : ℂ) : ‖corr u z w‖ ≤ 1 := norm_corr_le_one hg.summable z w
  have hsymm (z w : ℂ) : ‖corr u w z‖ = ‖corr u z w‖ := by
    have : corr u w z = conj (corr u z w) := by
      rw [corr, corr, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]
    rw [this, RCLike.norm_conj]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hhρ : Integrable fun z ↦ h z ^ 2 * massRadius μ z ^ 2 :=
    ((hh.pow 2).mul (hρc.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq h]; exact hhc.mul_right.mul_right)
  set X := ∫ z, h z ^ 2 * massRadius μ z ^ 2 with hX
  set Y := ∫ z, A z ^ 2 * massRadius μ z ^ 4 with hY
  have hX0 : 0 ≤ X := integral_nonneg fun z ↦ by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun z ↦ by positivity
  -- integrability of `h(z)² |θ(z, w)|`
  set F : ℂ × ℂ → ℝ := fun p ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ with hF
  obtain ⟨hFi, hFint⟩ : Integrable F (volume.prod volume) ∧
      ∫ p, F p ∂volume.prod volume ≤ C₁ * X :=
    integrable_sq_mul_norm_corr hh hcorr hhρ (H φ μ hφ hμ u hu)
  have hpow (z w : ℂ) : ‖corr u z w‖ ^ (2 * n) ≤ ‖corr u z w‖ :=
    pow_le_of_le_one (norm_nonneg _) (h1θ z w) (by omega)
  -- `h(z)² |θ(z, w)|^{2n}`
  set G : ℂ × ℂ → ℝ := fun p ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n) with hG
  have hGi : Integrable G (volume.prod volume) := by
    refine hFi.mono' (((hh.comp continuous_fst).pow 2).mul
      (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hpow _ _) (sq_nonneg _)
  -- the lower bound of the main term
  have hmain : Real.pi / (4 * C₀) / n * X ≤ ∫ p, G p ∂volume.prod volume := by
    rw [integral_prod _ hGi, hX, ← integral_const_mul]
    refine integral_mono (hhρ.const_mul _) hGi.integral_prod_left fun z ↦ ?_
    simp only [hG]
    rw [integral_const_mul]
    have key := le_integral_norm_corr_pow (C₀ := C₀) (n := n) hC₀0 hn0 (hρ0 z)
      (hcorr.comp (continuous_const.prodMk continuous_id)) (H φ μ hφ hμ u hu z).1 (hpow z)
      fun w ↦ (hu.one_sub_le z w).trans_eq (by rw [hCC])
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left key (sq_nonneg (h z)))
  -- the difference term
  set D : ℂ × ℂ → ℝ := fun p ↦ (h p.1 - h p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n) with hDdef
  set Bf : ℂ × ℂ → ℝ := fun p ↦ 2 * q ^ (n - 1) * (F p + F p.swap) with hBf
  set Bn : ℂ × ℂ → ℝ := fun p ↦ A p.1 ^ 2 *
    (‖p.1 - p.2‖ ^ 2 * Real.exp (-(n / (C₀ * massRadius μ p.1 ^ 2)) * ‖p.1 - p.2‖ ^ 2)) with hBn
  have hBfi : Integrable Bf (volume.prod volume) := (hFi.add hFi.swap).const_mul _
  have hBfint : ∫ p, Bf p ∂volume.prod volume ≤ 4 * q ^ (n - 1) * (C₁ * X) := by
    rw [hBf, integral_const_mul, integral_add hFi (by exact hFi.swap), integral_prod_swap F]
    refine (mul_le_mul_of_nonneg_left (add_le_add hFint hFint)
      (mul_nonneg zero_le_two (pow_nonneg hq0.le _))).trans_eq ?_
    ring
  have hBn0 (p : ℂ × ℂ) : 0 ≤ Bn p := by positivity
  have hBnm : AEStronglyMeasurable Bn (volume.prod volume) := by
    have h1 : Measurable fun p : ℂ × ℂ ↦ massRadius μ p.1 := hρc.measurable.comp measurable_fst
    have h2 : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2 :=
      (measurable_fst.sub measurable_snd).norm.pow_const 2
    exact (((hAm.comp measurable_fst).pow_const 2).mul (h2.mul
      (((measurable_const.div (measurable_const.mul (h1.pow_const 2))).neg.mul
        h2).exp))).aestronglyMeasurable
  have hBnz (z : ℂ) : (Integrable fun w ↦ Bn (z, w)) ∧
      ∫ w, Bn (z, w) = Real.pi * C₀ ^ 2 / n ^ 2 * (A z ^ 2 * massRadius μ z ^ 4) := by
    have hρz := hρ0 z
    obtain ⟨h1, h2⟩ := integral_norm_sub_sq_mul_exp z (b := n / (C₀ * massRadius μ z ^ 2))
      (div_pos hn0 (mul_pos hC₀0 (pow_pos hρz 2)))
    refine ⟨h1.const_mul (A z ^ 2), ?_⟩
    simp only [hBn]
    rw [integral_const_mul, h2]
    field_simp
  have hBni : Integrable Bn (volume.prod volume) := by
    rw [integrable_prod_iff hBnm]
    refine ⟨.of_forall fun z ↦ (hBnz z).1, ?_⟩
    refine (hAi.const_mul (Real.pi * C₀ ^ 2 / n ^ 2)).congr (.of_forall fun z ↦ ?_)
    simp only [Real.norm_of_nonneg (hBn0 _)]
    exact (hBnz z).2.symm
  have hBnint : ∫ p, Bn p ∂volume.prod volume = Real.pi * C₀ ^ 2 / n ^ 2 * Y := by
    rw [integral_prod _ hBni, hY, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ (hBnz z).2)
  have hDle (p : ℂ × ℂ) : D p ≤ Bf p + Bn p := by
    obtain ⟨z, w⟩ := p
    have hBf0 : 0 ≤ Bf (z, w) :=
      mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hq0.le _))
        (add_nonneg (by positivity) (by simp only [hF, Prod.swap]; positivity))
    have h0 := norm_nonneg (corr u z w)
    have hlow := hu.le_one_sub z w
    rw [← hCC] at hlow
    by_cases hzw : dist z w < massRadius μ z / 4
    · have hq4 : qdist μ z w < 1 / 4 := by
        rw [qdist, div_lt_iff₀ (hρ0 z)]; linarith
      rw [min_eq_right (by linarith)] at hlow
      have h1 : ‖corr u z w‖ ^ 2 ≤ Real.exp (-(C₀⁻¹ * qdist μ z w ^ 2)) := by
        have := Real.add_one_le_exp (-(C₀⁻¹ * qdist μ z w ^ 2))
        linarith
      have h2 : ‖corr u z w‖ ^ (2 * n) ≤
          Real.exp (-(n / (C₀ * massRadius μ z ^ 2)) * ‖z - w‖ ^ 2) := by
        rw [pow_mul]
        refine (pow_le_pow_left₀ (sq_nonneg _) h1 n).trans_eq ?_
        rw [← Real.exp_natCast_mul, qdist, dist_eq_norm]
        congr 1
        ring
      have h3 : (h z - h w) ^ 2 ≤ A z ^ 2 * ‖z - w‖ ^ 2 := by
        rw [← sq_abs (h z - h w), ← mul_pow, ← dist_eq_norm]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA z w hzw) 2
      refine le_trans ?_ (le_add_of_nonneg_left hBf0)
      exact (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)
    · have hq4 : 1 / 4 ≤ qdist μ z w := by
        rw [qdist, le_div_iff₀ (hρ0 z)]; linarith [not_lt.1 hzw]
      have h1 : ‖corr u z w‖ ^ 2 ≤ q := by
        have h2 : (1 / 4 : ℝ) ^ 2 ≤ min 1 (qdist μ z w) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (le_min (by norm_num) hq4) 2
        have h3 := (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hC₀0.le)).trans hlow
        have h4 : C₀⁻¹ * (1 / 4 : ℝ) ^ 2 = (16 * C₀)⁻¹ := by
          rw [mul_inv]; ring
        linarith
      have h2 : ‖corr u z w‖ ^ (2 * n) ≤ q ^ (n - 1) * ‖corr u z w‖ := by
        have e : ‖corr u z w‖ ^ (2 * n) =
            (‖corr u z w‖ ^ 2) ^ (n - 1) * ‖corr u z w‖ ^ 2 := by
          rw [← pow_succ, ← pow_mul]; congr 1; omega
        rw [e]
        exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 _)
          (pow_le_of_le_one h0 (h1θ z w) two_ne_zero) (sq_nonneg _) (pow_nonneg hq0.le _)
      have h3 : (h z - h w) ^ 2 ≤ 2 * (h z ^ 2 + h w ^ 2) := by
        nlinarith [sq_nonneg (h z + h w)]
      refine le_trans ?_ (le_add_of_nonneg_right (hBn0 _))
      refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq ?_
      simp only [hBf, hF, Prod.swap, hsymm z w]
      ring
  have hDi : Integrable D (volume.prod volume) := by
    refine (hBfi.add hBni).mono' ((((hh.comp continuous_fst).sub (hh.comp continuous_snd)).pow
      2).mul (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hDle p
  have hDint : ∫ p, D p ∂volume.prod volume ≤
      4 * q ^ (n - 1) * (C₁ * X) + Real.pi * C₀ ^ 2 / n ^ 2 * Y := by
    refine (integral_mono hDi (g := fun p ↦ Bf p + Bn p) (hBfi.add hBni) hDle).trans ?_
    rw [integral_add hBfi hBni, hBnint]
    exact add_le_add hBfint le_rfl
  -- the identity
  have hGsi : Integrable (fun p ↦ G p.swap) (volume.prod volume) := hGi.swap
  have hid : ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) =
      (∫ p, G p ∂volume.prod volume) - (∫ p, D p ∂volume.prod volume) / 2 := by
    have e : (fun p : ℂ × ℂ ↦ h p.1 * h p.2 * ‖corr u p.1 p.2‖ ^ (2 * n)) =
        fun p ↦ (G p + G p.swap) / 2 - D p / 2 := by
      funext p
      simp only [hG, hDdef, Prod.swap, hsymm p.1 p.2]
      ring
    have hGG : Integrable (fun p ↦ (G p + G p.swap) / 2) (volume.prod volume) :=
      (hGi.add hGsi).div_const 2
    have hi : Integrable (fun p : ℂ × ℂ ↦ h p.1 * h p.2 * ‖corr u p.1 p.2‖ ^ (2 * n))
        (volume.prod volume) := by
      rw [e]; exact hGG.sub (hDi.div_const 2)
    rw [← integral_prod _ hi, e, integral_sub hGG (hDi.div_const 2), integral_div, integral_div,
      integral_add hGi hGsi, integral_prod_swap G]
    ring
  rw [hid]
  have hq' : 2 * q ^ (n - 1) * C₁ ≤ C' * q ^ n := by
    have e : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ]; congr 1; omega
    have h1 : 2 * C₁ ≤ C' * q := (div_le_iff₀ hq0).1 (le_max_left _ _)
    rw [e]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le (n - 1))).trans
      (le_of_eq ?_)) <;> ring
  have hC'2 : Real.pi * C₀ ^ 2 / n ^ 2 * Y ≤ C' / n ^ 2 * Y := by
    have : Real.pi * C₀ ^ 2 ≤ C' := le_max_right _ _
    gcongr
  have h7 := mul_le_mul_of_nonneg_right hq' hX0
  have h8 : 0 ≤ C' / n ^ 2 * Y := mul_nonneg (div_nonneg hC'0.le (sq_nonneg _)) hY0
  rw [sub_mul]
  linarith

/-- On polynomials of degree `< k` the first coefficient is controlled by a weighted `L¹` norm. -/
private theorem abs_coeff_one_le_integral (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ c : Fin k → ℝ, |c ⟨1, hk⟩| ≤ C * ∫ s in (0 : ℝ)..1 / 4, |∑ j, c j * s ^ (j : ℕ)| * s := by
  set N : (Fin k → ℝ) → ℝ :=
    fun c ↦ ∫ s in (0 : ℝ)..1 / 4, |∑ j, c j * s ^ (j : ℕ)| * s with hN
  have hNc : Continuous N := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    exact ((continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_fst).mul
      (continuous_snd.pow _)).abs).mul continuous_snd
  have hNpos : ∀ c : Fin k → ℝ, c ≠ 0 → 0 < N c := by
    intro c hc
    set p : Polynomial ℝ := ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) with hp
    have heval (s : ℝ) : p.eval s = ∑ j, c j * s ^ (j : ℕ) := by
      simp [hp, Polynomial.eval_finsetSum]
    have hp0 : p ≠ 0 := by
      intro h0
      refine hc (funext fun i ↦ ?_)
      have := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) h0
      simpa [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
    obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s ∈ Ioo (0 : ℝ) (1 / 4), p.eval s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp0 (p.eq_zero_of_infinite_isRoot
        ((Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 4)).mono fun s hs ↦ hcon s hs))
    have hcont : Continuous fun s : ℝ ↦ |∑ j, c j * s ^ (j : ℕ)| * s :=
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.pow _)).abs.mul
        continuous_id
    refine intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun s hs ↦ mul_nonneg (abs_nonneg _) hs.1.le) ⟨s₀, Ioo_subset_Icc_self hs₀, ?_⟩
    rw [← heval]
    exact mul_pos (abs_pos.2 hs₀') hs₀.1
  have hNh (t : ℝ) (ht : 0 ≤ t) (c : Fin k → ℝ) : N (t • c) = t * N c := by
    simp only [hN]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_nonneg ht]
  have hne : (sphere (0 : Fin k → ℝ) 1).Nonempty := by
    have : Nonempty (Fin k) := ⟨⟨1, hk⟩⟩
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn hne
    hNc.continuousOn
  have hm : 0 < N c₀ := hNpos c₀ (ne_of_mem_sphere hc₀ one_ne_zero)
  refine ⟨(N c₀)⁻¹, inv_pos.2 hm, fun c ↦ ?_⟩
  change |c ⟨1, hk⟩| ≤ (N c₀)⁻¹ * N c
  rw [le_inv_mul_iff₀ hm]
  rcases eq_or_ne c 0 with rfl | hc
  · have : N 0 = 0 := by simpa using hNh 0 le_rfl 0
    simp [this]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : N c₀ ≤ N (‖c‖⁻¹ • c) := hmin (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [hNh _ (inv_nonneg.2 hn.le), le_inv_mul_iff₀ hn] at h1
  have h2 : |c ⟨1, hk⟩| ≤ ‖c‖ := norm_le_pi_norm c ⟨1, hk⟩
  calc N c₀ * |c ⟨1, hk⟩| ≤ N c₀ * ‖c‖ := mul_le_mul_of_nonneg_left h2 hm.le
    _ = ‖c‖ * N c₀ := mul_comm _ _
    _ ≤ N c := h1

/-- The directional derivative is controlled by the values on the segment and the derivative of
order `k`: one-variable Taylor formula and a finite-dimensional inequality. -/
private theorem abs_fderiv_apply_le (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ x e : ℂ, ‖e‖ = 1 →
      |fderiv ℝ h x e| ≤ C * ((∫ s in (0 : ℝ)..1 / 4, |h (x + s • e)| * s) + M) := by
  obtain ⟨C, hC, H⟩ := abs_coeff_one_le_integral k hk
  refine ⟨C, hC, fun h hh M hM x e he ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set g : ℝ → ℝ := fun s ↦ h (x + s • e) with hg
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g := hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgk (s : ℝ) : ‖iteratedDeriv k g s‖ ≤ M := by
    set L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ e with hL
    have hf : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ h (x + y) := hh.comp (contDiff_const.add contDiff_id)
    have e1 : g = (fun y ↦ h (x + y)) ∘ L := by
      funext t; simp [hg, hL]
    rw [iteratedDeriv_eq_iteratedFDeriv, e1,
      L.iteratedFDeriv_comp_right hf s (WithTop.coe_le_coe.2 le_top),
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by positivity)).trans ?_
    have h2 : ‖L‖ = 1 := by rw [hL, ContinuousLinearMap.norm_toSpanSingleton, he]
    simp only [h2, Finset.prod_const_one, mul_one, norm_one]
    exact hM _
  -- the Taylor polynomial
  set c : Fin k → ℝ := fun j ↦ ((j : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv j g 0 with hc
  have htay : ∀ s ∈ Ioc (0 : ℝ) (1 / 4), |g s - ∑ j, c j * s ^ (j : ℕ)| ≤ M := by
    intro s hs
    have hu : UniqueDiffOn ℝ (Icc 0 s) := uniqueDiffOn_Icc hs.1
    have hwithin (m : ℕ) {y : ℝ} (hy : y ∈ Icc 0 s) :
        iteratedDerivWithin m g (Icc 0 s) y = iteratedDeriv m g y :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        (hgc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt hy
    have hk1 : k - 1 + 1 = k := by omega
    have h1 := taylor_mean_remainder_bound (f := g) (a := 0) (b := s) (C := M) (x := s)
      (n := k - 1) (hgc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
      (right_mem_Icc.2 hs.1.le) fun y hy ↦ by
        rw [hk1, hwithin k hy]; exact hgk y
    rw [taylor_within_apply, hk1, sub_zero] at h1
    have e2 : ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹ * s ^ i) •
        iteratedDerivWithin i g (Icc 0 s) 0 = ∑ j, c j * s ^ (j : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((i.factorial : ℝ)⁻¹ * s ^ i) •
        iteratedDerivWithin i g (Icc 0 s) 0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hwithin _ (left_mem_Icc.2 hs.1.le), smul_eq_mul, hc]
      ring
    rw [e2, Real.norm_eq_abs] at h1
    refine h1.trans ((div_le_self (mul_nonneg hM0 (pow_nonneg hs.1.le _)) ?_).trans
      (mul_le_of_le_one_right hM0 (pow_le_one₀ hs.1.le (hs.2.trans (by norm_num)))))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (k - 1).factorial_ne_zero
  have hc1 : c ⟨1, hk⟩ = fderiv ℝ h x e := by
    have hd : HasDerivAt g (fderiv ℝ h x e) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have h2 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (hh.differentiable (by simp) x).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    simp [hc, iteratedDeriv_one, hd.deriv]
  have hgcont : Continuous g := hgc.continuous
  have hPcont : Continuous fun s : ℝ ↦ ∑ j, c j * s ^ (j : ℕ) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.pow _)
  have hint : ∫ s in (0 : ℝ)..1 / 4, |∑ j, c j * s ^ (j : ℕ)| * s ≤
      (∫ s in (0 : ℝ)..1 / 4, |g s| * s) + M := by
    have h1 : ∫ s in (0 : ℝ)..1 / 4, |∑ j, c j * s ^ (j : ℕ)| * s ≤
        ∫ s in (0 : ℝ)..1 / 4, (|g s| * s + M) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        ((hPcont.abs.mul continuous_id).intervalIntegrable _ _)
        (((hgcont.abs.mul continuous_id).add continuous_const).intervalIntegrable _ _)
        fun s hs ↦ ?_
      have h2 := htay s (Ioo_subset_Ioc_self hs)
      have h3 : |∑ j, c j * s ^ (j : ℕ)| ≤ |g s| + M := by
        have := abs_sub_abs_le_abs_sub (∑ j, c j * s ^ (j : ℕ)) (g s)
        rw [abs_sub_comm] at this
        linarith
      refine (mul_le_mul_of_nonneg_right h3 hs.1.le).trans ?_
      rw [add_mul]
      have h4 : M * s ≤ M := mul_le_of_le_one_right hM0 (by linarith [hs.2])
      linarith
    rw [intervalIntegral.integral_add
      (by exact (hgcont.abs.mul continuous_id).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  rw [← hc1]
  exact (H c).trans (mul_le_mul_of_nonneg_left hint hC.le)

/-- The integrals over the radii of a small disc, integrated in the direction, are bounded by the
integral over the disc. -/
private theorem integral_radial_le {f : ℂ → ℝ} (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (x : ℂ)
    (hx : ‖x‖ < 1 / 4) :
    ∫ t in Ioo (-Real.pi) Real.pi, (∫ s in (0 : ℝ)..1 / 4, f (x + s • Complex.exp (t * I)) * s) ≤
      ∫ z in ball (0 : ℂ) (1 / 2), f z := by
  set F : ℝ × ℝ → ℝ := fun p ↦ f (x + p.1 • Complex.exp (p.2 * I)) * p.1 with hF
  have hFc : Continuous F := (hf.comp (continuous_const.add (continuous_fst.smul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const))))).mul continuous_fst
  have hFi : IntegrableOn F (Ioo 0 (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h1 : ∫ t in Ioo (-Real.pi) Real.pi,
      (∫ s in (0 : ℝ)..1 / 4, f (x + s • Complex.exp (t * I)) * s) =
      ∫ p in Ioo 0 (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi, F p ∂volume.prod volume := by
    rw [← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict])]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hF]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  set G : ℂ → ℝ := (ball (0 : ℂ) (1 / 4)).indicator fun w ↦ f (x + w) with hG
  have h2 : ∫ p in Ioo 0 (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi, F p ∂volume.prod volume =
      ∫ w, G w := by
    rw [← Complex.integral_comp_polarCoord_symm G, polarCoord_target, ← Measure.volume_eq_prod]
    have hsub : Ioo 0 (1 / 4) ×ˢ Ioo (-Real.pi) Real.pi =
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩ (Iio (1 / 4) ×ˢ univ) := by
      rw [prod_inter_prod, Ioi_inter_Iio, inter_univ]
    rw [hsub, ← setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have h3 : Complex.polarCoord.symm p = p.1 • Complex.exp (p.2 * I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]
      push_cast
      ring
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖p.1 • Complex.exp (p.2 * I)‖ = p.1 := by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hp0.le]
    have hiff : p ∈ Iio (1 / 4 : ℝ) ×ˢ (univ : Set ℝ) ↔
        p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, hn, mem_prod, mem_Iio]
      exact and_iff_left (mem_univ _)
    simp only [h3, hG]
    by_cases h4 : p ∈ Iio (1 / 4 : ℝ) ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem h4, indicator_of_mem (hiff.1 h4), smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem h4, indicator_of_notMem (mt hiff.2 h4), smul_zero]
  have h3 : ∫ w, G w = ∫ z in ball x (1 / 4), f z := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self ((ball x (1 / 4)).indicator f) x]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hiff : x + w ∈ ball x (1 / 4) ↔ w ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff]
    simp only [hG]
    by_cases h4 : w ∈ ball (0 : ℂ) (1 / 4)
    · rw [indicator_of_mem h4, indicator_of_mem (hiff.2 h4)]
    · rw [indicator_of_notMem h4, indicator_of_notMem (mt hiff.1 h4)]
  rw [h1, h2, h3]
  refine setIntegral_mono_set ((hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) (1 / 2))).mono_set ball_subset_closedBall)
    (.of_forall hf0) (.of_forall fun z hz ↦ ball_subset_ball' ?_ hz)
  rw [dist_zero_right]
  linarith

/-- The estimate of `abs_sub_sq_le_of_taylor` on the unit scale. -/
private theorem abs_sub_sq_le_of_taylor_unit (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ w : ℂ, ‖w‖ < 1 / 4 →
      (h 0 - h w) ^ 2 ≤ ‖w‖ ^ 2 * (C * ((∫ ζ in ball (0 : ℂ) (1 / 2), h ζ ^ 2) + M ^ 2)) := by
  -- it suffices to bound the gradient
  suffices H : ∃ C : ℝ, 0 < C ∧ ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ,
      (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) → ∀ x ∈ ball (0 : ℂ) (1 / 4),
      ‖fderiv ℝ h x‖ ≤ C * ((∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|) + M) by
    obtain ⟨C, hC, H⟩ := H
    refine ⟨2 * C ^ 2, by positivity, fun h hh M hM w hw ↦ ?_⟩
    set J := ∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ| with hJ
    have h1 := (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      (f := h) (C := C * (J + M)) (x := w) (y := 0)
      (fun x _ ↦ hh.differentiable (by simp) x) (H h hh M hM)
      (by rwa [mem_ball_zero_iff]) (mem_ball_self (by norm_num))
    rw [zero_sub, norm_neg, Real.norm_eq_abs] at h1
    have h2 : (h 0 - h w) ^ 2 ≤ (C * (J + M) * ‖w‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hI : IntegrableOn (fun ζ ↦ h ζ ^ 2) (ball (0 : ℂ) (1 / 2)) :=
      ((hh.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) (1 / 2))).mono_set ball_subset_closedBall
    have hI' : IntegrableOn (fun ζ ↦ |h ζ|) (ball (0 : ℂ) (1 / 2)) :=
      (hh.continuous.abs.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) (1 / 2))).mono_set ball_subset_closedBall
    set I₂ := ∫ ζ in ball (0 : ℂ) (1 / 2), h ζ ^ 2 with hI₂
    have hI0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : J ^ 2 ≤ I₂ := by
      set V := volume.real (ball (0 : ℂ) (1 / 2)) with hV
      have hV1 : V ≤ 1 := by
        rw [hV, measureReal_def, volume_ball_eq_ofReal 0 (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        nlinarith [Real.pi_le_four]
      have hV0 : 0 < V := by
        rw [hV, measureReal_def, volume_ball_eq_ofReal 0 (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        positivity
      -- Cauchy–Schwarz, by integrating a square
      have h4 : 0 ≤ ∫ ζ in ball (0 : ℂ) (1 / 2), (V * |h ζ| - J) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have e : (fun ζ ↦ (V * |h ζ| - J) ^ 2) =
          fun ζ ↦ V ^ 2 * h ζ ^ 2 - 2 * V * J * |h ζ| + J ^ 2 := by
        funext ζ
        rw [← sq_abs (h ζ)]; ring
      have hc : IntegrableOn (fun _ : ℂ ↦ J ^ 2) (ball (0 : ℂ) (1 / 2)) :=
        integrableOn_const measure_ball_lt_top.ne
      have hsub : IntegrableOn (fun ζ ↦ V ^ 2 * h ζ ^ 2 - 2 * V * J * |h ζ|)
          (ball (0 : ℂ) (1 / 2)) := (hI.const_mul _).sub (hI'.const_mul _)
      rw [e, integral_add hsub hc, integral_sub (hI.const_mul _) (hI'.const_mul _),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, ← hI₂, ← hJ,
        ← hV] at h4
      have h5 : 0 ≤ V * (V * I₂ - J ^ 2) := by linarith
      have h6 := nonneg_of_mul_nonneg_right h5 hV0
      nlinarith [mul_le_of_le_one_left hI0 hV1]
    refine h2.trans ?_
    have h7 : (J + M) ^ 2 ≤ 2 * (I₂ + M ^ 2) := by nlinarith [sq_nonneg (J - M)]
    rw [mul_pow, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left h7 (sq_nonneg C)).trans_eq (by ring)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, one_pos, fun h _ M hM x _ ↦ ?_⟩
    have h1 := hM x
    rw [norm_iteratedFDeriv_one] at h1
    rw [one_mul]
    exact h1.trans (le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _))
  obtain ⟨C, hC, H⟩ := abs_fderiv_apply_le k hk2
  refine ⟨C * 2 * 2, by positivity, fun h hh M hM x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set J := ∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  set L := fderiv ℝ h x
  set a := L 1
  set b := L I
  set R := √(a ^ 2 + b ^ 2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hLv (v : ℂ) : L v = v.re * a + v.im * b := by
    have e : v = v.re • (1 : ℂ) + v.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hLR : ‖L‖ ≤ R := by
    refine L.opNorm_le_bound hR0 fun v ↦ ?_
    rw [Real.norm_eq_abs, hLv]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hR2, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (v.re * b - v.im * a)]
  have hLe (t : ℝ) : L (Complex.exp (t * I)) = Real.cos t * a + Real.sin t * b := by
    rw [hLv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  -- the lower bound of the mean of `|L e|`
  have hlow : Real.pi * R ^ 2 ≤ R * ∫ t in Ioo (-Real.pi) Real.pi, |L (Complex.exp (t * I))| := by
    have e : ∫ t in (-Real.pi)..Real.pi, (Real.cos t * a + Real.sin t * b) ^ 2 =
        Real.pi * R ^ 2 := by
      have e1 : (fun t ↦ (Real.cos t * a + Real.sin t * b) ^ 2) = fun t ↦
          a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 +
            2 * a * b * (Real.sin t * Real.cos t) := by
        funext t; ring
      rw [e1, intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
        integral_sin_mul_cos₁, hR2]
      · simp only [Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
        ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← e, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_const_mul]
    have hc : Continuous fun t : ℝ ↦ L (Complex.exp (t * I)) := by
      simp only [hLe]; fun_prop
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_const.mul hc.abs).intervalIntegrable _ _) fun t _ ↦ ?_
    rw [← hLe, ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (L.le_opNorm _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hLR
  have hup : ∫ t in Ioo (-Real.pi) Real.pi, |L (Complex.exp (t * I))| ≤
      C * J + C * M * (2 * Real.pi) := by
    set Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1 / 4, |h (x + s • Complex.exp (t * I))| * s
    have hΦc : Continuous Φ := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact (hh.continuous.comp (continuous_const.add (continuous_snd.smul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
          continuous_const))))).abs.mul continuous_snd
    have hΦi : IntegrableOn Φ (Ioo (-Real.pi) Real.pi) :=
      (hΦc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hci : IntegrableOn (fun _ : ℝ ↦ C * M) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have h1 : ∫ t in Ioo (-Real.pi) Real.pi, |L (Complex.exp (t * I))| ≤
        ∫ t in Ioo (-Real.pi) Real.pi, (C * Φ t + C * M) := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
        ((hΦi.const_mul C).add hci) (.of_forall fun t ↦ ?_)
      change _ ≤ C * Φ t + C * M
      rw [← mul_add]
      exact H h hh M hM x _ (Complex.norm_exp_ofReal_mul_I t)
    rw [integral_add (hΦi.const_mul C) hci, integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])] at h1
    have h2 : ∫ t in Ioo (-Real.pi) Real.pi, Φ t ≤ J :=
      integral_radial_le hh.continuous.abs (fun _ ↦ abs_nonneg _) x hx
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hC.le) (le_of_eq (by ring)))
  refine hLR.trans ?_
  rcases hR0.lt_or_eq with hR1 | hR1
  · have h1 := hlow.trans (mul_le_mul_of_nonneg_left hup hR0)
    have h2 : Real.pi * R ≤ C * J + C * M * (2 * Real.pi) :=
      le_of_mul_le_mul_left (by rw [sq] at h1; linarith) hR1
    have hπ := Real.pi_gt_three
    have h3 : C * J ≤ C * J * Real.pi :=
      le_mul_of_one_le_right (mul_nonneg hC.le hJ0) (by linarith)
    have h4 : R ≤ C * J + C * M * 2 := by
      refine le_of_mul_le_mul_left ?_ Real.pi_pos
      linarith
    have h5 : 0 ≤ C * J := mul_nonneg hC.le hJ0
    have : 0 ≤ C * M := mul_nonneg hC.le hM0
    linarith
  · rw [← hR1]; positivity

/-- A smooth function is controlled at the scale `r` by its mean square and by its derivatives of
order `k`: `r² |h(z) - h(w)|² ≤ |z - w|² C (r⁻² ∫_{D(z, r/2)} h² + M² r^{2k})`. -/
theorem abs_sub_sq_le_of_taylor (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ (z w : ℂ) (r : ℝ), 0 < r → dist z w < r / 4 →
      r ^ 2 * (h z - h w) ^ 2 ≤
        dist z w ^ 2 *
          (C * ((r ^ 2)⁻¹ * (∫ ζ in ball z (r / 2), h ζ ^ 2) + M ^ 2 * r ^ (2 * k))) := by
  obtain ⟨C, hC, H⟩ := abs_sub_sq_le_of_taylor_unit k hk
  refine ⟨C, hC, fun h hh M hM z w r hr hzw ↦ ?_⟩
  set T : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ with hT
  have hf : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ h (z + y) := hh.comp (contDiff_const.add contDiff_id)
  set h' : ℂ → ℝ := (fun y ↦ h (z + y)) ∘ T with hh'
  have h'app (y : ℂ) : h' y = h (z + r • y) := by simp [hh', hT]
  have hh'c : ContDiff ℝ (⊤ : ℕ∞) h' := hf.comp T.contDiff
  have hTn : ‖T‖ ≤ r := by
    rw [hT, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM' (y : ℂ) : ‖iteratedFDeriv ℝ k h' y‖ ≤ M * r ^ k := by
    rw [hh', T.iteratedFDeriv_comp_right hf y (WithTop.coe_le_coe.2 le_top),
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hM _) (pow_le_pow_left₀ (norm_nonneg _) hTn _) (by positivity) hM0
  set v : ℂ := r⁻¹ • (w - z) with hv
  have hvn : ‖v‖ = dist z w / r := by
    rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_comm, dist_eq_norm,
      inv_mul_eq_div]
  have hv4 : ‖v‖ < 1 / 4 := by
    rw [hvn, div_lt_iff₀ hr]; linarith
  have h1 := H h' hh'c (M * r ^ k) hM' v hv4
  have h0 : h' 0 = h z := by rw [h'app, smul_zero, add_zero]
  have hvw : h' v = h w := by
    rw [h'app, hv, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hint : ∫ ζ in ball (0 : ℂ) (1 / 2), h' ζ ^ 2 =
      (r ^ 2)⁻¹ * ∫ ζ in ball z (r / 2), h ζ ^ 2 := by
    have e : (ball (0 : ℂ) (1 / 2)).indicator (fun ζ ↦ h' ζ ^ 2) =
        fun ζ ↦ (ball (0 : ℂ) (r / 2)).indicator (fun y ↦ h (z + y) ^ 2) (r • ζ) := by
      funext ζ
      have hiff : r • ζ ∈ ball (0 : ℂ) (r / 2) ↔ ζ ∈ ball (0 : ℂ) (1 / 2) := by
        rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
          show r / 2 = r * (1 / 2) by ring, mul_lt_mul_iff_right₀ hr]
      by_cases h4 : ζ ∈ ball (0 : ℂ) (1 / 2)
      · rw [indicator_of_mem h4, indicator_of_mem (hiff.2 h4), h'app]
      · rw [indicator_of_notMem h4, indicator_of_notMem (mt hiff.1 h4)]
    have e2 : (fun y ↦ (ball (0 : ℂ) (r / 2)).indicator (fun y ↦ h (z + y) ^ 2) y) =
        fun y ↦ (ball z (r / 2)).indicator (fun ζ ↦ h ζ ^ 2) (z + y) := by
      funext y
      have hiff : z + y ∈ ball z (r / 2) ↔ y ∈ ball (0 : ℂ) (r / 2) := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff]
      by_cases h4 : y ∈ ball (0 : ℂ) (r / 2)
      · rw [indicator_of_mem h4, indicator_of_mem (hiff.2 h4)]
      · rw [indicator_of_notMem h4, indicator_of_notMem (mt hiff.1 h4)]
    rw [← integral_indicator measurableSet_ball, e, Measure.integral_comp_smul,
      Complex.finrank_real_complex, e2,
      integral_add_left_eq_self ((ball z (r / 2)).indicator fun ζ ↦ h ζ ^ 2) z,
      integral_indicator measurableSet_ball, abs_of_nonneg (by positivity), smul_eq_mul]
  rw [h0, hvw, hvn, hint] at h1
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg r)).trans_eq ?_
  rw [mul_pow M, ← pow_mul, mul_comm k 2]
  field_simp

/-- On a bounded set the radii of `L μ` decay at least like a power of `L`, and at most like
another power. -/
theorem massRadius_scaled_bounds (Cd : ℝ≥0) : ∃ γ γ' : ℝ, 0 < γ ∧ 0 < γ' ∧
    ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, 1 ≤ L → ∀ z ∈ closedBall (0 : ℂ) R,
      C⁻¹ * L ^ (-γ') ≤ massRadius (scaled L μ) z ∧ massRadius (scaled L μ) z ≤ C * L ^ (-γ) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hb⟩ := measure_rhoBall_bounds Cd
  refine ⟨γ, 1 / γ, hγ, one_div_pos.2 hγ, fun μ hμ R ↦ ?_⟩
  have hρc := continuous_massRadius μ
  obtain ⟨z₀, -, hmin⟩ := (isCompact_closedBall (0 : ℂ) |R|).exists_isMinOn
    (nonempty_closedBall.2 (abs_nonneg R)) hρc.continuousOn
  obtain ⟨z₁, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) |R|).exists_isMaxOn
    (nonempty_closedBall.2 (abs_nonneg R)) hρc.continuousOn
  set m := massRadius μ z₀
  set M := massRadius μ z₁
  have hm0 : 0 < m := hμ.massRadius_pos z₀
  set C := max (M * A ^ γ) (m * A ^ (-(1 / γ)))⁻¹
  have hC : 0 < C := lt_max_of_lt_right (inv_pos.2 (mul_pos hm0 (Real.rpow_pos_of_pos hA _)))
  refine ⟨C, hC, fun L hL z hz ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hzR : z ∈ closedBall (0 : ℂ) |R| := closedBall_subset_closedBall (le_abs_self R) hz
  have hD : IsDoublingMeasure (scaled L μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top
  set ρ := massRadius μ z
  set ρL := massRadius (scaled L μ) z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  have hρL : 0 < ρL := hD.massRadius_pos z
  have hle : ρL ≤ ρ := by
    refine (hD.one_le_measure_ball_iff z).1 ?_
    rw [scaled, smul_apply, smul_eq_mul, hμ.measure_ball_massRadius z, mul_one]
    exact ENNReal.one_le_ofReal.2 hL
  set t := ρL / ρ with ht
  have ht0 : 0 < t := div_pos hρL hρ
  have ht1 : t ≤ 1 := (div_le_one hρ).2 hle
  have hball : μ (rhoBall μ z t) = ENNReal.ofReal L⁻¹ := by
    have h1 := hD.measure_ball_massRadius z
    rw [scaled, smul_apply, smul_eq_mul] at h1
    rw [rhoBall, ht, div_mul_cancel₀ _ hρ.ne', ENNReal.ofReal_inv_of_pos hL0]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
  have hpow : t ^ (1 / γ) ≤ t ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1
      (hγ1.trans (by rw [le_div_iff₀ hγ]; linarith))
  obtain ⟨h1, h2⟩ := hb μ hμ z t ht0
  rw [hball, min_eq_right hpow, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hL0.le)] at h1
  rw [hball, max_eq_left hpow, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hA.le (Real.rpow_nonneg ht0.le _))] at h2
  have hup : t ≤ A ^ γ * L ^ (-γ) := by
    have h3 : t ^ (1 / γ) ≤ A * L⁻¹ := by
      rwa [inv_mul_le_iff₀ hA] at h1
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) h3 hγ.le
    rwa [← Real.rpow_mul ht0.le, one_div_mul_cancel hγ.ne', Real.rpow_one,
      Real.mul_rpow hA.le (inv_nonneg.2 hL0.le), Real.inv_rpow hL0.le,
      ← Real.rpow_neg hL0.le] at h4
  have hlo : A ^ (-(1 / γ)) * L ^ (-(1 / γ)) ≤ t := by
    have h3 : (A * L)⁻¹ ≤ t ^ γ := by
      rw [mul_inv, inv_mul_le_iff₀ hA]
      exact h2
    have h4 := Real.rpow_le_rpow (inv_nonneg.2 (mul_pos hA hL0).le) h3 (one_div_pos.2 hγ).le
    rwa [← Real.rpow_mul ht0.le, mul_one_div_cancel hγ.ne', Real.rpow_one,
      Real.inv_rpow (mul_pos hA hL0).le, ← Real.rpow_neg (mul_pos hA hL0).le,
      Real.mul_rpow hA.le hL0.le] at h4
  have htρ : ρL = t * ρ := (div_mul_cancel₀ _ hρ.ne').symm
  have hmρ : m ≤ ρ := hmin hzR
  have hρM : ρ ≤ M := hmax hzR
  constructor
  · have h5 : C⁻¹ ≤ m * A ^ (-(1 / γ)) := inv_le_of_inv_le₀
      (mul_pos hm0 (Real.rpow_pos_of_pos hA _)) (le_max_right _ _)
    calc C⁻¹ * L ^ (-(1 / γ)) ≤ m * A ^ (-(1 / γ)) * L ^ (-(1 / γ)) := by gcongr
      _ = A ^ (-(1 / γ)) * L ^ (-(1 / γ)) * m := by ring
      _ ≤ t * ρ := mul_le_mul hlo hmρ hm0.le ht0.le
      _ = ρL := htρ.symm
  · calc ρL = t * ρ := htρ
      _ ≤ A ^ γ * L ^ (-γ) * M :=
        mul_le_mul hup hρM hρ.le (mul_nonneg (Real.rpow_nonneg hA.le _)
          (Real.rpow_nonneg hL0.le _))
      _ = M * A ^ γ * L ^ (-γ) := by ring
      _ ≤ C * L ^ (-γ) := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 2 ψ) :=
    hψ.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![1, 1]).contDiff.comp h).add
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![I, I]).contDiff.comp h)

/-- The series of the variance is at least any of its terms. -/
private theorem integral_mul_corr_pow_le_dilog {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) {a : ℂ → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (n : ℕ) (hn : 1 ≤ n) :
    (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n)) / n ^ 2 ≤
      ∫ z, ∫ w, a z * a w * dilog (‖corr u z w‖ ^ 2) := by
  have hcorr := continuous_norm_corr hu hK
  have h1θ (z w : ℂ) : ‖corr u z w‖ ≤ 1 := norm_corr_le_one hu.summable z w
  set F : ℕ → ℂ × ℂ → ℝ := fun m p ↦
    a p.1 * a p.2 * ‖corr u p.1 p.2‖ ^ (2 * (m + 1)) / ((m : ℝ) + 1) ^ 2 with hF
  have hai := ha.integrable_of_hasCompactSupport (μ := volume) hac
  have haa : Integrable (fun p : ℂ × ℂ ↦ |a p.1| * |a p.2|) (volume.prod volume) :=
    hai.abs.mul_prod hai.abs
  have hbound (m : ℕ) (p : ℂ × ℂ) : ‖F m p‖ ≤ |a p.1| * |a p.2| * (1 / ((m : ℝ) + 1) ^ 2) := by
    simp only [hF, norm_div, norm_mul, norm_pow, Real.norm_eq_abs]
    rw [mul_one_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), abs_norm]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (h1θ _ _))) (by positivity)
  have hFc (m : ℕ) : Continuous (F m) :=
    (((ha.comp continuous_fst).mul (ha.comp continuous_snd)).mul (hcorr.pow _)).div_const _
  have hFi (m : ℕ) : Integrable (F m) (volume.prod volume) :=
    (haa.mul_const _).mono' (hFc m).aestronglyMeasurable (.of_forall (hbound m))
  have hsq : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h
  have hsum : Summable fun m ↦ ∫ p, ‖F m p‖ ∂volume.prod volume := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hsq.mul_left (∫ p : ℂ × ℂ, |a p.1| * |a p.2| ∂volume.prod volume))
    rw [← integral_mul_const]
    exact integral_mono (hFi m).norm (haa.mul_const _) (hbound m)
  have hsumF (p : ℂ × ℂ) : ∑' m, F m p = a p.1 * a p.2 * dilog (‖corr u p.1 p.2‖ ^ 2) := by
    rw [dilog, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [hF]
    rw [← pow_mul, mul_div_assoc]
  have hdi : Integrable (fun p : ℂ × ℂ ↦ a p.1 * a p.2 * dilog (‖corr u p.1 p.2‖ ^ 2))
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p ↦ ∑' m, F m p) (volume.prod volume) := by
      refine (Measurable.aestronglyMeasurable ?_)
      refine measurable_of_tendsto_metrizable (f := fun N p ↦ ∑ m ∈ Finset.range N, F m p)
        (fun N ↦ Finset.measurable_sum _ fun m _ ↦ (hFc m).measurable)
        (tendsto_pi_nhds.2 fun p ↦ ?_)
      exact (Summable.of_norm_bounded (hsq.mul_left _)
        fun m ↦ hbound m p).hasSum.tendsto_sum_nat
    rw [funext hsumF] at hm
    refine (haa.mul_const 2).mono' hm (.of_forall fun p ↦ ?_)
    have h0 := norm_nonneg (corr u p.1 p.2)
    have h2 : ‖corr u p.1 p.2‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (h1θ _ _)
    obtain ⟨hd1, hd2⟩ := dilog_bounds (sq_nonneg _) h2
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg ((sq_nonneg _).trans hd1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hterm (m : ℕ) : (∫ p, F m p ∂volume.prod volume) =
      (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * (m + 1))) / ((m : ℝ) + 1) ^ 2 := by
    have hi : Integrable (fun p : ℂ × ℂ ↦ a p.1 * a p.2 * ‖corr u p.1 p.2‖ ^ (2 * (m + 1)))
        (volume.prod volume) := by
      refine haa.mono' (((ha.comp continuous_fst).mul (ha.comp continuous_snd)).mul
        (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h1θ _ _))
    simp only [hF]
    rw [integral_div, integral_prod _ hi]
  have hnn (m : ℕ) : 0 ≤ ∫ p, F m p ∂volume.prod volume := by
    rw [hterm]
    exact div_nonneg (integral_mul_corr_pow_nonneg hu ha hac _) (sq_nonneg _)
  have htot := hasSum_integral_of_summable_integral_norm hFi hsum
  rw [funext hsumF, integral_prod _ hdi] at htot
  have h := le_hasSum htot (n - 1) fun m _ ↦ hnn m
  rw [hterm, Nat.sub_add_cancel hn] at h
  have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; simp
  rwa [e] at h

/-- For large `n` the term `c₁ / n` dominates `C₁ qⁿ + D / n²`. -/
private theorem exists_term_index {c₁ q D : ℝ} (C₁ : ℝ) (hc₁ : 0 < c₁) (hq0 : 0 ≤ q)
    (hq1 : q < 1) : ∃ n : ℕ, 1 ≤ n ∧ c₁ / (2 * n) ≤ c₁ / n - C₁ * q ^ n - D / n ^ 2 := by
  have h1 : Tendsto (fun n : ℕ ↦ C₁ * ((n : ℝ) * q ^ n) + D * (n : ℝ)⁻¹)
      atTop (𝓝 (C₁ * 0 + D * 0)) :=
    ((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul _).add
      (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at h1
  obtain ⟨n, h2, h3⟩ := ((h1.eventually_le_const (half_pos hc₁)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨n, h3, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 := div_le_div_of_nonneg_right h2 hn0.le
  have e : (C₁ * ((n : ℝ) * q ^ n) + D * (n : ℝ)⁻¹) / n =
      C₁ * q ^ n + D / n ^ 2 := by
    field_simp
  have e2 : c₁ / (2 * n) = c₁ / n - c₁ / 2 / n := by
    field_simp
    ring
  rw [e] at h4
  linarith

/-- The conditions on the intensity. -/
private theorem exists_intensity {γ γ' K₁ K₂ : ℝ} {m : ℝ} (Cμ : ℝ) (hγ : 0 < γ)
    (hm : 2 * γ' < γ * m) (hK₂0 : 0 < K₂) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ (∀ L, L₀ ≤ L → Cμ * L ^ (-γ) ≤ 1) ∧
      ∀ L, L₀ ≤ L → K₁ * L ^ (-(γ * m)) ≤ K₂ * L ^ (-(2 * γ')) := by
  have h1 : Tendsto (fun L : ℝ ↦ Cμ * L ^ (-γ)) atTop (𝓝 (Cμ * 0)) :=
    (tendsto_rpow_neg_atTop hγ).const_mul _
  have h2 : Tendsto (fun L : ℝ ↦ K₁ * L ^ (-(γ * m - 2 * γ'))) atTop (𝓝 (K₁ * 0)) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hm)).const_mul _
  rw [mul_zero] at h1 h2
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (((h1.eventually_le_const one_pos).and
    (h2.eventually_le_const hK₂0)).and (eventually_ge_atTop 1))
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL ↦ (h L ((le_max_left _ _).trans hL)).1.1,
    fun L hL ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le ((le_max_right _ _).trans hL)
  have h3 := (h L ((le_max_left _ _).trans hL)).1.2
  have e : L ^ (-(γ * m)) =
      L ^ (-(γ * m - 2 * γ')) * L ^ (-(2 * γ')) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0.le _)

/-- The mean over `D(z, ρ(z)/2)`, integrated over a disc, is bounded by `π ∫ a² ρ²`. -/
private theorem setIntegral_half_disc_le (ν : Measure ℂ) {a : ℂ → ℝ} {R₀ : ℝ}
    (hρc : Continuous (massRadius ν)) (hρ0 : ∀ z, 0 < massRadius ν z) (hac : Continuous a)
    (ha2i : Integrable fun z ↦ a z ^ 2) (haρ : Integrable fun z ↦ a z ^ 2 * massRadius ν z ^ 2)
    (haR : ∀ z, R₀ < ‖z‖ → a z = 0)
    (hρ1 : ∀ z ∈ closedBall (0 : ℂ) (R₀ + 1), massRadius ν z ≤ 1) :
    ∫ z in closedBall (0 : ℂ) (R₀ + 1), (∫ ζ in ball z (massRadius ν z / 2), a ζ ^ 2) ≤
      Real.pi * ∫ z, a z ^ 2 * massRadius ν z ^ 2 := by
  set ρ : ℂ → ℝ := massRadius ν
  set B : Set ℂ := closedBall 0 (R₀ + 1) with hB
  set I : ℂ → ℝ := fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2 with hI
  set X := ∫ z, a z ^ 2 * ρ z ^ 2
  set S : Set (ℂ × ℂ) := {p | dist p.2 p.1 < ρ p.1 / 2}
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst)
      ((hρc.comp continuous_fst).div_const 2)).measurableSet
  set W : ℂ × ℂ → ℝ := S.indicator fun p ↦ a p.2 ^ 2
  have hWI (z : ℂ) : ∫ ζ, W (z, ζ) = I z := by
    simp only [hI]
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    by_cases h : ζ ∈ ball z (ρ z / 2)
    · rw [indicator_of_mem h]
      exact indicator_of_mem (show (z, ζ) ∈ S from h) _
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem (show (z, ζ) ∉ S from h) _
  have hWm : StronglyMeasurable W :=
    ((hac.comp continuous_snd).pow 2).stronglyMeasurable.indicator hSm
  have hWi : Integrable W (volume.prod volume) := by
    have h1 : Integrable (fun p : ℂ × ℂ ↦ (closedBall (0 : ℂ) (|R₀| + 1 + 1)).indicator
        (fun _ ↦ (1 : ℝ)) p.1 * a p.2 ^ 2) (volume.prod volume) :=
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)).mul_prod ha2i
    refine h1.mono' hWm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    by_cases hp : p ∈ S
    swap
    · rw [indicator_of_notMem hp]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    rw [indicator_of_mem hp]
    by_cases hap : a p.2 = 0
    · simp [hap]
    have hw : ‖p.2‖ ≤ R₀ := not_lt.1 fun h' ↦ hap (haR _ h')
    have hwB : p.2 ∈ B := by
      rw [hB, mem_closedBall_zero_iff]; linarith
    have h3 := massRadius_le_add_dist ν p.1 p.2
    change ρ p.1 ≤ ρ p.2 + dist p.1 p.2 at h3
    have h4 := hρ1 p.2 hwB
    have h5 : dist p.2 p.1 < ρ p.1 / 2 := hp
    rw [dist_comm] at h3
    have h6 : p.1 ∈ closedBall (0 : ℂ) (|R₀| + 1 + 1) := by
      rw [mem_closedBall_zero_iff]
      have h7 : ‖p.1‖ - ‖p.2‖ ≤ dist p.2 p.1 := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      linarith [le_abs_self R₀]
    rw [indicator_of_mem h6, one_mul]
  have h1 : ∫ z, I z * B.indicator (fun _ ↦ (1 : ℝ)) z ≤ Real.pi * X := by
    have hBW : Integrable (fun p : ℂ × ℂ ↦ (B ×ˢ univ).indicator W p) (volume.prod volume) :=
      hWi.indicator (measurableSet_closedBall.prod MeasurableSet.univ)
    have e1 : ∫ z, I z * B.indicator (fun _ ↦ (1 : ℝ)) z =
        ∫ p, (B ×ˢ univ).indicator W p ∂volume.prod volume := by
      rw [integral_prod _ hBW]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · have e (ζ : ℂ) : (B ×ˢ univ).indicator W (z, ζ) = W (z, ζ) :=
          indicator_of_mem (mk_mem_prod hz (mem_univ _)) _
        simp only [e, indicator_of_mem hz, mul_one, hWI]
      · have e (ζ : ℂ) : (B ×ˢ univ).indicator W (z, ζ) = 0 :=
          indicator_of_notMem (fun h ↦ hz (mem_prod.1 h).1) _
        simp only [e, indicator_of_notMem hz, mul_zero, integral_zero]
    rw [e1, integral_prod_symm _ hBW, ← integral_const_mul]
    refine integral_mono hBW.integral_prod_right (haρ.const_mul _) fun ζ ↦ ?_
    change ∫ z, (B ×ˢ univ).indicator W (z, ζ) ≤ Real.pi * (a ζ ^ 2 * ρ ζ ^ 2)
    have h2 (z : ℂ) : (B ×ˢ univ).indicator W (z, ζ) ≤
        (ball ζ (ρ ζ)).indicator (fun _ ↦ a ζ ^ 2) z := by
      have hnn : 0 ≤ (ball ζ (ρ ζ)).indicator (fun _ ↦ a ζ ^ 2) z :=
        indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      refine indicator_apply_le' (fun _ ↦ ?_) fun _ ↦ hnn
      refine indicator_apply_le' (fun hp ↦ ?_) fun _ ↦ hnn
      have h5 : dist ζ z < ρ z / 2 := hp
      have h3 := massRadius_le_add_dist ν z ζ
      change ρ z ≤ ρ ζ + dist z ζ at h3
      rw [dist_comm] at h5
      have h6 : z ∈ ball ζ (ρ ζ) := by
        rw [mem_ball]; linarith
      rw [indicator_of_mem h6]
    refine (integral_mono_of_nonneg (.of_forall fun z ↦
      indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) _)
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) (.of_forall h2)).trans_eq ?_
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, measureReal_def,
      volume_ball_eq_ofReal ζ (hρ0 ζ).le, ENNReal.toReal_ofReal (by positivity)]
    ring
  refine le_trans (le_of_eq ?_) h1
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ B
  · exact (indicator_of_mem hz I).trans (by simp only [indicator_of_mem hz, mul_one])
  · exact (indicator_of_notMem hz I).trans (by simp only [indicator_of_notMem hz, mul_zero])

/-- Measurability of the mean over `D(z, ρ(z)/2)`. -/
private theorem stronglyMeasurable_half_disc {ρ a : ℂ → ℝ} (hρc : Continuous ρ)
    (hac : Continuous a) : StronglyMeasurable fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2 := by
  set S : Set (ℂ × ℂ) := {p | dist p.2 p.1 < ρ p.1 / 2}
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst)
      ((hρc.comp continuous_fst).div_const 2)).measurableSet
  have hWm : StronglyMeasurable (S.indicator fun p ↦ a p.2 ^ 2) :=
    ((hac.comp continuous_snd).pow 2).stronglyMeasurable.indicator hSm
  have e : (fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2) =
      fun z ↦ ∫ ζ, S.indicator (fun p ↦ a p.2 ^ 2) (z, ζ) := by
    funext z
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    by_cases h : ζ ∈ ball z (ρ z / 2)
    · rw [indicator_of_mem h]
      exact (indicator_of_mem (show (z, ζ) ∈ S from h) fun p ↦ a p.2 ^ 2).symm
    · rw [indicator_of_notMem h]
      exact (indicator_of_notMem (show (z, ζ) ∉ S from h) fun p ↦ a p.2 ^ 2).symm
  rw [e]
  exact hWm.integral_prod_right' (ν := (volume : Measure ℂ))

/-- Theorem 1.3, lower bound. -/
theorem le_variance_integral_zeroMeasure (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : ℕ → ℂ → ℂ,
      HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      c' * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ≤
        ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  obtain ⟨γ, γ', hγ, hγ', hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨c₁, C₁, q, hc₁, hC₁, hq0, hq1, Hterm⟩ := le_integral_mul_corr_pow Cd C c ε
  obtain ⟨k, hk⟩ := exists_nat_gt (γ' / γ + 1)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) ≤ γ' / γ := by positivity
    exact_mod_cast le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_left this) hk)
  have hkγ : 2 * γ' < γ * (2 * k + 2) := by
    have h1 : γ' < γ * k := by
      have := (div_lt_iff₀ hγ).1 (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hk)
      linarith
    nlinarith
  obtain ⟨Ck, hCk, Htay⟩ := abs_sub_sq_le_of_taylor k hk1
  obtain ⟨n, hn1, hn⟩ := exists_term_index (D := C₁ * (Real.pi * Ck + 1)) C₁ hc₁ hq0.le hq1
  refine ⟨c₁ / (2 * n) / n ^ 2, by positivity, fun φ μ hφ hμ ψ hψ hψc ↦ ?_⟩
  have hD := hφ.isDoublingMeasure hμ
  set a : ℂ → ℝ := Δ ψ
  have hasm : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_laplacian hψ
  have hac : Continuous a := hasm.continuous
  have hacs : HasCompactSupport a := hψc.laplacian
  by_cases ha0 : a = 0
  · refine ⟨1, one_pos, fun L _ u _ ↦ ?_⟩
    simp [ha0]
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 ha0
  have ha2i : Integrable fun z ↦ a z ^ 2 :=
    (hac.pow 2).integrable_of_hasCompactSupport (by rw [sq]; exact hacs.mul_right)
  have ha2 : 0 < ∫ z, a z ^ 2 :=
    (hac.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (by rw [sq]; exact hacs.mul_right) (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 hz₀)
  obtain ⟨R₀, hR₀⟩ := hacs.isBounded.subset_closedBall (0 : ℂ)
  have haR (z : ℂ) (hz : R₀ < ‖z‖) : a z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hR₀ h
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖iteratedFDeriv ℝ k a z‖ ≤ M :=
    (hasm.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hacs.iteratedFDeriv k)
  set B : Set ℂ := closedBall 0 (R₀ + 1) with hB
  obtain ⟨Cμ, hCμ, Hμ⟩ := hrad μ hD (R₀ + 1)
  -- the conditions on `L`
  set K₁ : ℝ := Ck * M ^ 2 * Cμ ^ (2 * k + 2) * volume.real B with hK₁
  set K₂ : ℝ := (Cμ⁻¹) ^ 2 * ∫ z, a z ^ 2 with hK₂
  have hK₂0 : 0 < K₂ := mul_pos (pow_pos (inv_pos.2 hCμ) 2) ha2
  obtain ⟨L₀, hL₀1, hL₀a, hL₀b⟩ := exists_intensity (K₁ := K₁) Cμ hγ hkγ hK₂0
  refine ⟨L₀, one_pos.trans_le hL₀1, fun L hL u hu ↦ ?_⟩
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hφL := hφ.scaled hL0
  have hμL := hμ.scaled L
  have hDL := hφL.isDoublingMeasure hμL
  set ρ : ℂ → ℝ := massRadius (scaled L μ)
  have hρ0 (z : ℂ) : 0 < ρ z := hDL.massRadius_pos z
  have hρc : Continuous ρ := continuous_massRadius _
  have hρB (z : ℂ) (hz : z ∈ B) : Cμ⁻¹ * L ^ (-γ') ≤ ρ z ∧ ρ z ≤ Cμ * L ^ (-γ) := Hμ L hL1 z hz
  have hρ1 (z : ℂ) (hz : z ∈ B) : ρ z ≤ 1 := (hρB z hz).2.trans (hL₀a L hL)
  have hg := hu.isGAFSystem hφL
  have hCpos : 0 < C := one_pos.trans_le hu.one_le
  have hKpos (z : ℂ) : 0 < (covKernel u z z).re :=
    (mul_pos (inv_pos.2 hCpos) (Real.exp_pos _)).trans_le (hu.le_diag z)
  -- the bound for the gradient
  set I : ℂ → ℝ := fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2 with hI
  have hI0 (z : ℂ) : 0 ≤ I z := integral_nonneg fun _ ↦ sq_nonneg _
  have hIm : StronglyMeasurable I := stronglyMeasurable_half_disc hρc hac
  have hIle (z : ℂ) : I z ≤ ∫ ζ, a ζ ^ 2 :=
    setIntegral_le_integral ha2i (.of_forall fun _ ↦ sq_nonneg _)
  set G : ℂ → ℝ := fun z ↦ Ck * (ρ z ^ 2)⁻¹ * ((ρ z ^ 2)⁻¹ * I z + M ^ 2 * ρ z ^ (2 * k))
    with hG
  have hG0 (z : ℂ) : 0 ≤ G z := by
    have := hρ0 z
    have := hI0 z
    positivity
  set A : ℂ → ℝ := B.indicator fun z ↦ √(G z)
  have hAm : Measurable A := by
    have h1 : Measurable ρ := hρc.measurable
    refine Measurable.indicator (Measurable.sqrt ?_) measurableSet_closedBall
    exact (measurable_const.mul (h1.pow_const 2).inv).mul
      (((h1.pow_const 2).inv.mul hIm.measurable).add (measurable_const.mul (h1.pow_const _)))
  have hA0 (z : ℂ) : 0 ≤ A z := indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _
  have hlip (z w : ℂ) (hzw : dist z w < ρ z / 4) : |a z - a w| ≤ A z * dist z w := by
    by_cases hz : z ∈ B
    · rw [show A z = √(G z) from indicator_of_mem hz _]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (hG0 z)]
      have h1 := Htay a hasm M hM z w (ρ z) (hρ0 z) hzw
      have h2 := pow_pos (hρ0 z) 2
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) h2
      have e (Y d : ℝ) : ρ z ^ 2 * (Ck * (ρ z ^ 2)⁻¹ * Y * d) =
          d * (Ck * Y) * (ρ z ^ 2 * (ρ z ^ 2)⁻¹) := by ring
      simp only [hG, hI]
      rw [e, mul_inv_cancel₀ h2.ne', mul_one]
    · rw [show A z = 0 from indicator_of_notMem hz _, zero_mul]
      rw [hB, mem_closedBall_zero_iff, not_le] at hz
      have h1 : a z = 0 := haR z (by linarith)
      have h2 : a w = 0 := by
        by_contra h
        have hw : ‖w‖ ≤ R₀ := not_lt.1 fun h' ↦ h (haR w h')
        have hwB : w ∈ B := by
          rw [hB, mem_closedBall_zero_iff]; linarith
        have h3 := massRadius_le_add_dist (scaled L μ) z w
        change ρ z ≤ ρ w + dist z w at h3
        have h4 := hρ1 w hwB
        have h5 : ‖z‖ - ‖w‖ ≤ dist z w := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        linarith
      simp [h1, h2]
  -- the integral of the square of this bound
  set X := ∫ z, a z ^ 2 * ρ z ^ 2
  have haρ : Integrable fun z ↦ a z ^ 2 * ρ z ^ 2 :=
    ((hac.pow 2).mul (hρc.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq a]; exact hacs.mul_right.mul_right)
  have hX0 : 0 ≤ X := integral_nonneg fun z ↦ by positivity
  have hAρ : (fun z ↦ A z ^ 2 * ρ z ^ 4) =
      B.indicator fun z ↦ Ck * I z + Ck * M ^ 2 * ρ z ^ (2 * k + 2) := by
    funext z
    by_cases hz : z ∈ B
    · rw [show A z = √(G z) from indicator_of_mem hz _, indicator_of_mem hz,
        Real.sq_sqrt (hG0 z)]
      have := (hρ0 z).ne'
      simp only [hG]
      rw [pow_add]
      field_simp
    · rw [show A z = 0 from indicator_of_notMem hz _, indicator_of_notMem hz]
      ring
  have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  have hIi : IntegrableOn I B :=
    IntegrableOn.of_bound hBfin.lt_top hIm.aestronglyMeasurable (∫ ζ, a ζ ^ 2)
      (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hI0 z)]; exact hIle z)
  have hPi : IntegrableOn (fun z ↦ ρ z ^ (2 * k + 2)) B :=
    (hρc.pow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hAi : Integrable fun z ↦ A z ^ 2 * ρ z ^ 4 := by
    rw [hAρ, integrable_indicator_iff measurableSet_closedBall]
    exact (hIi.const_mul _).add (hPi.const_mul _)
  have hIint : ∫ z in B, I z ≤ Real.pi * X :=
    setIntegral_half_disc_le (scaled L μ) hρc hρ0 hac ha2i haρ haR hρ1
  have hPint : Ck * M ^ 2 * ∫ z in B, ρ z ^ (2 * k + 2) ≤ X := by
    have h1 : ∫ z in B, ρ z ^ (2 * k + 2) ≤
        ∫ _ in B, (Cμ * L ^ (-γ)) ^ (2 * k + 2) :=
      setIntegral_mono_on hPi (integrableOn_const hBfin) measurableSet_closedBall
        fun z hz ↦ pow_le_pow_left₀ (hρ0 z).le (hρB z hz).2 _
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : Ck * M ^ 2 * ∫ z in B, ρ z ^ (2 * k + 2) ≤
        K₁ * L ^ (-(γ * (2 * k + 2))) := by
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCk.le (sq_nonneg _))).trans_eq ?_
      have e : (L ^ (-γ)) ^ (2 * k + 2) = L ^ (-(γ * (2 * k + 2))) := by
        rw [← Real.rpow_natCast (L ^ (-γ)), ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, e, hK₁]
      ring
    have h3 : K₂ * L ^ (-(2 * γ')) ≤ X := by
      have e : (L ^ (-γ')) ^ 2 = L ^ (-(2 * γ')) := by
        rw [← Real.rpow_natCast (L ^ (-γ')), ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      have e2 : K₂ * L ^ (-(2 * γ')) = ∫ z, a z ^ 2 * (Cμ⁻¹ * L ^ (-γ')) ^ 2 := by
        rw [integral_mul_const, mul_pow, e, hK₂]
        ring
      rw [e2]
      refine integral_mono (ha2i.mul_const _) haρ fun z ↦ ?_
      by_cases hz : a z = 0
      · simp [hz]
      have hzR : ‖z‖ ≤ R₀ := not_lt.1 fun h' ↦ hz (haR _ h')
      have hzB : z ∈ B := by
        rw [hB, mem_closedBall_zero_iff]; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (inv_nonneg.2 hCμ.le) (Real.rpow_nonneg hL0.le _)) (hρB z hzB).1 2)
        (sq_nonneg _)
    exact h2.trans ((hL₀b L hL).trans h3)
  have hY : ∫ z, A z ^ 2 * ρ z ^ 4 ≤ (Real.pi * Ck + 1) * X := by
    rw [hAρ, integral_indicator measurableSet_closedBall,
      integral_add (hIi.const_mul _) (hPi.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hIint hCk.le
    linarith
  -- the term `n` of the series
  have hterm : c₁ / (2 * n) * X ≤ ∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n) := by
    refine le_trans ?_ (Hterm _ _ hφL hμL u hu n hn1 a A hac hacs hAm hA0 hlip hAi)
    have h1 : C₁ / n ^ 2 * (∫ z, A z ^ 2 * ρ z ^ 4) ≤
        C₁ * (Real.pi * Ck + 1) / n ^ 2 * X := by
      refine (mul_le_mul_of_nonneg_left hY (div_nonneg hC₁.le (sq_nonneg _))).trans_eq ?_
      ring
    have h2 := mul_le_mul_of_nonneg_right hn hX0
    rw [sub_mul] at h2
    change c₁ / (2 * n) * X ≤ (c₁ / n - C₁ * q ^ n) * X - C₁ / n ^ 2 * ∫ z, A z ^ 2 * ρ z ^ 4
    linarith
  have hser := integral_mul_corr_pow_le_dilog hg hKpos hac hacs n hn1
  calc c₁ / (2 * n) / n ^ 2 * X = c₁ / (2 * n) * X / n ^ 2 := by ring
    _ ≤ (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n)) / n ^ 2 := by gcongr
    _ ≤ _ := hser

end RandomZeros
