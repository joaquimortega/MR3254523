/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.VarianceLower

/-!
# Hole probability: the event without zeros

The event on the Gaussian coefficients of the proof of Theorem 1.9, and a lower bound for its
probability.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- The probability that a standard Gaussian variable is close to a given bounded number. -/
theorem le_stdComplexGaussian_closedBall (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ b : ℂ, ‖b‖ ≤ B → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ 2) ≤ stdComplexGaussian (closedBall b t) := by
  refine ⟨Real.exp (-(|B| + 1) ^ 2), Real.exp_pos _,
    Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)), fun b hb t ht ht1 ↦ ?_⟩
  rw [stdComplexGaussian, withDensity_apply _ measurableSet_closedBall]
  have h : ∀ z ∈ closedBall b t,
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(|B| + 1) ^ 2)) ≤
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
    intro z hz
    have h1 : ‖z‖ ≤ |B| + 1 := by
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z b, le_abs_self B]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) h1 2))
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_closedBall h)
  rw [setLIntegral_const, Complex.volume_closedBall, ← ENNReal.ofReal_pow ht,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- If the bad events `{t n < ‖a n - b n‖}`, `n ∉ S`, have total probability at most `1/2`, then
with probability at least `1/2` none of them occurs. -/
private theorem half_le_measure_forall_notMem {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a a' : ℕ → Ω → ℂ} (ha' : ∀ n, Measurable (a' n))
    (hae : ∀ᵐ ω ∂P, ∀ n, a n ω = a' n ω) {b : ℕ → ℂ} {t : ℕ → ℝ} {S : Finset ℕ}
    (hprob : ∑' n, (if n ∈ S then 0 else P {ω | t n < ‖a n ω - b n‖}) ≤ 1 / 2) :
    1 / 2 ≤ P {ω | ∀ n ∉ S, ‖a' n ω - b n‖ ≤ t n} := by
  set E : Set Ω := {ω | ∀ n ∉ S, ‖a' n ω - b n‖ ≤ t n} with hE
  have hm : MeasurableSet E := by
    have : E = ⋂ n, ⋂ (_ : n ∉ S), {ω | ‖a' n ω - b n‖ ≤ t n} := by
      ext; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((ha' n).sub_const _).norm measurable_const
  have hc : P Eᶜ ≤ 1 / 2 := by
    have hsub : Eᶜ ⊆ ⋃ n, {ω | n ∉ S ∧ t n < ‖a' n ω - b n‖} := by
      intro ω hω
      simp only [hE, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨n, hn, h⟩ := hω
      exact mem_iUnion.2 ⟨n, hn, h⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine le_trans (tsum_le_tsum fun n ↦ ?_) hprob
    split_ifs with hn
    · simp [hn]
    · refine (measure_mono_ae ?_)
      filter_upwards [hae] with ω h1 (h2 : n ∉ S ∧ t n < ‖a' n ω - b n‖)
      rw [h1 n]
      exact h2.2
  have := prob_add_prob_compl (μ := P) hm
  by_contra h
  refine absurd this (ne_of_lt ?_)
  calc P E + P Eᶜ < 1 / 2 + 1 / 2 :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) hc) (not_le.1 h) hc
    _ = 1 := ENNReal.add_halves 1

/-- For independent random variables, an event on the variables outside `S` and an event on those
in `S`, both of product form, are independent. -/
private theorem measure_forall_notMem_inter_biInter {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {X : ℕ → Ω → β} (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) (S : Finset ℕ) {s t : ℕ → Set β} (hs : ∀ n, MeasurableSet (s n))
    (ht : ∀ n, MeasurableSet (t n)) :
    P ({ω | ∀ n ∉ S, X n ω ∈ s n} ∩ ⋂ n ∈ S, X n ⁻¹' t n) =
      P {ω | ∀ n ∉ S, X n ω ∈ s n} * P (⋂ n ∈ S, X n ⁻¹' t n) := by
  set m : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (X n) inferInstance
  have hle : ∀ n, m n ≤ ‹MeasurableSpace Ω› := fun n ↦ (hX n).comap_le
  have hi : iIndep m P := (iIndepFun_iff_iIndep _ _ _).1 hind
  have h12 := indep_iSup_of_disjoint (S := (↑S : Set ℕ)ᶜ) (T := ↑S) hle hi disjoint_compl_left
  refine (Indep_iff _ _ _).1 h12 _ _ ?_ ?_
  · have : {ω | ∀ n ∉ S, X n ω ∈ s n} = ⋂ n, ⋂ (_ : n ∉ S), X n ⁻¹' s n := by
      ext; simp
    rw [this]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
    have hn' : n ∈ (↑S : Set ℕ)ᶜ := hn
    exact le_biSup m hn' _ ⟨_, hs n, rfl⟩
  · refine S.measurableSet_biInter fun n hn ↦ ?_
    have hn' : n ∈ (↑S : Set ℕ) := hn
    exact le_biSup m hn' _ ⟨_, ht n, rfl⟩

/-- The deterministic part of the event without zeros: if the coefficients `c n` are within
`t n` of `b n` for `n ∉ S` and within `η / (4 M √(|S| + 1))` for `n ∈ S`, then `∑ c n uₙ` does not
vanish at a point where `∑ b n uₙ` is large: a limit of its partial sums is not zero. -/
private theorem tsum_ne_zero_of_close {u : ℕ → ℂ → ℂ} {b c : ℕ → ℂ} {t : ℕ → ℝ} {S : Finset ℕ}
    {z l : ℂ} {w η M s : ℝ} (hη : 0 < η) (hM : 1 ≤ M) (ht : ∀ n, 0 ≤ t n) (hwz : 0 < w)
    (hs : s = η / (4 * M * √(S.card + 1)))
    (hKs : Summable fun n ↦ ‖u n z‖ ^ 2) (hKM : (∑' n, ‖u n z‖ ^ 2) * w ^ 2 ≤ M ^ 2)
    (hhs : Summable fun n ↦ b n * u n z) (hhη : η ≤ ‖∑' n, b n * u n z‖ * w)
    (htail : ∑' n, (if n ∈ S then 0 else ENNReal.ofReal (t n * ‖u n z‖ * w)) ≤
      ENNReal.ofReal (η / 2))
    (hclose : ∀ n ∈ S, ‖c n - b n‖ ≤ s) (hfar : ∀ n ∉ S, ‖c n - b n‖ ≤ t n)
    (hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * u n z) atTop (𝓝 l)) :
    l ≠ 0 := by
  have hs0 : 0 < s := by rw [hs]; positivity
  -- the part of the sum in `S`
  have hsum1 : (∑ n ∈ S, ‖u n z‖) * w ≤ √S.card * M := by
    have h3 : (∑ n ∈ S, ‖u n z‖) ^ 2 ≤ S.card * ∑' n, ‖u n z‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
        (hKs.sum_le_tsum S fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ S.card * (∑' n, ‖u n z‖ ^ 2) * w ^ 2 := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hsum1' : s * (√S.card * M) ≤ η / 4 := by
    have h3 : √(S.card : ℝ) ≤ √((S.card : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h4 : s * (√((S.card : ℝ) + 1) * M) = η / 4 := by
      rw [hs]
      have : √((S.card : ℝ) + 1) ≠ 0 := by positivity
      have : M ≠ 0 := by positivity
      field_simp
    rw [← h4]
    gcongr
  have hbound : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, c n * u n z -
      ∑ n ∈ Finset.range N, b n * u n z‖ * w ≤ 3 / 4 * η := by
    intro N
    have h3 : ‖∑ n ∈ Finset.range N, c n * u n z - ∑ n ∈ Finset.range N, b n * u n z‖ * w ≤
        ∑ n ∈ Finset.range N, ((if n ∈ S then s * (‖u n z‖ * w) else 0) +
          (if n ∈ S then 0 else t n * ‖u n z‖ * w)) := by
      rw [← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hwz.le).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← sub_mul, norm_mul]
      split_ifs with hn
      · rw [add_zero, ← mul_assoc]
        gcongr
        exact hclose n hn
      · rw [zero_add]
        gcongr
        exact hfar n hn
    have h4 : ∑ n ∈ Finset.range N, (if n ∈ S then s * (‖u n z‖ * w) else 0) ≤ η / 4 := by
      rw [Finset.sum_ite_mem]
      refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ by positivity).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hsum1 hs0.le).trans hsum1'
    have h5 : ∑ n ∈ Finset.range N, (if n ∈ S then 0 else t n * ‖u n z‖ * w) ≤ η / 2 := by
      have hnn : ∀ n, 0 ≤ (if n ∈ S then 0 else t n * ‖u n z‖ * w) := fun n ↦ by
        have := ht n
        split_ifs <;> positivity
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n]
      refine le_trans ?_ htail
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) (sum_le_tsum _)
      split_ifs <;> simp
    rw [Finset.sum_add_distrib] at h3
    linarith
  have hdiff : ‖l - ∑' n, b n * u n z‖ * w ≤ 3 / 4 * η :=
    le_of_tendsto' ((hsum.sub hhs.hasSum.tendsto_sum_nat).norm.mul_const w) hbound
  intro h0
  rw [h0, zero_sub, norm_neg] at hdiff
  linarith

/-- The event of the proof of Theorem 1.9: the coefficients are close to those of a function
`h = ∑ bₙ uₙ` with `|h| ≥ η / w` on `U`, within `t n` for `n ∉ S` and very close for `n ∈ S`.  Then
`∑ aₙ uₙ` has no zeros in `U`. -/
theorem le_measure_forall_ne_zero (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ u : ℕ → ℂ → ℂ, IsGAFSystem u →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (U : Set ℂ) (w : ℂ → ℝ) (b : ℕ → ℂ) (t : ℕ → ℝ) (S : Finset ℕ) (η M : ℝ),
      0 < η → η ≤ 1 → 1 ≤ M → (∀ z ∈ U, 0 < w z) → (∀ n, ‖b n‖ ≤ B) → (∀ n, 0 ≤ t n) →
      (∀ z ∈ U, (Summable fun n ↦ ‖u n z‖ ^ 2) ∧ (∑' n, ‖u n z‖ ^ 2) * w z ^ 2 ≤ M ^ 2) →
      (∀ z ∈ U, (Summable fun n ↦ b n * u n z) ∧ η ≤ ‖∑' n, b n * u n z‖ * w z) →
      (∀ z ∈ U, ∑' n, (if n ∈ S then 0 else ENNReal.ofReal (t n * ‖u n z‖ * w z)) ≤
        ENNReal.ofReal (η / 2)) →
      ∑' n, (if n ∈ S then 0 else P {ω | t n < ‖a n ω - b n‖}) ≤ 1 / 2 →
      ENNReal.ofReal (1 / 2 * (c * (η / (4 * M)) ^ 2 / (S.card + 1)) ^ S.card) ≤
        P {ω | ∀ z ∈ U, gaf u a ω z ≠ 0} := by
  obtain ⟨c, hc, hc1, hsmall⟩ := le_stdComplexGaussian_closedBall B
  refine ⟨c, hc, hc1, fun u hu Ω _ P a ha U w b t S η M hη hη1 hM hw hb ht hK hh htail hprob ↦ ?_⟩
  have := ha.isProbabilityMeasure
  obtain ⟨a', ha'm, ha', hae⟩ := ha.exists_measurable
  set s : ℝ := η / (4 * M * √(S.card + 1)) with hs
  have hsq : 1 ≤ √((S.card : ℝ) + 1) := Real.one_le_sqrt.2 (le_add_of_nonneg_left (by positivity))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    have : 1 ≤ M * √((S.card : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM hsq
    linarith
  set E₁ : Set Ω := {ω | ∀ n ∉ S, ‖a' n ω - b n‖ ≤ t n} with hE₁
  set E₂ : Set Ω := ⋂ n ∈ S, a' n ⁻¹' closedBall (b n) s with hE₂
  have h1 : 1 / 2 ≤ P E₁ := half_le_measure_forall_notMem ha'm hae hprob
  -- the coefficients in `S`
  have h2 : ENNReal.ofReal ((c * s ^ 2) ^ S.card) ≤ P E₂ := by
    rw [hE₂, ha'.iIndepFun.measure_inter_preimage_eq_mul S (fun _ _ ↦ measurableSet_closedBall),
      ENNReal.ofReal_pow (by positivity), ← Finset.prod_const]
    refine Finset.prod_le_prod fun n _ ↦ ?_
    rw [← Measure.map_apply (ha'm n) measurableSet_closedBall, (ha'.hasLaw n).map_eq]
    exact hsmall _ (hb n) _ hs0.le hs1
  -- independence
  have hind : P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    have h := measure_forall_notMem_inter_biInter ha'm ha'.iIndepFun S
      (s := fun n ↦ closedBall (b n) (t n)) (t := fun n ↦ closedBall (b n) s)
      (fun _ ↦ measurableSet_closedBall) (fun _ ↦ measurableSet_closedBall)
    simp only [mem_closedBall, dist_eq_norm] at h
    rwa [hE₁, hE₂]
  have hfin : ENNReal.ofReal (1 / 2 * (c * (η / (4 * M)) ^ 2 / (S.card + 1)) ^ S.card) ≤
      P (E₁ ∩ E₂) := by
    have e : c * (η / (4 * M)) ^ 2 / (S.card + 1) = c * s ^ 2 := by
      rw [hs, div_pow, div_pow, mul_pow (4 * M), Real.sq_sqrt (by positivity), ← div_div,
        mul_div_assoc]
    rw [hind, e, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact mul_le_mul' h1 h2
  refine hfin.trans (measure_mono_ae ?_)
  filter_upwards [hae, ae_tendstoLocallyUniformly_gaf hu ha] with ω hω hlim hE z hz
  obtain ⟨hE1, hE2⟩ := (hE : ω ∈ E₁ ∩ E₂)
  refine tsum_ne_zero_of_close (s := s) hη hM ht (hw z hz) hs (hK z hz).1 (hK z hz).2
    (hh z hz).1 (hh z hz).2 (htail z hz) (fun n hn ↦ ?_) (fun n hn ↦ hω n ▸ hE1 n hn)
    ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z))
  have := mem_iInter₂.1 hE2 n hn
  rwa [mem_preimage, mem_closedBall, dist_eq_norm, ← hω n] at this

end RandomZeros
