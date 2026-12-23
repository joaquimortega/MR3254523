/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import RandomZeros.HoleFrames.Auxiliary

/-!
# Hole probability: the coefficients far from the disc

With probability at least `1/2` all the coefficients attached to points far from the disc are
close to the prescribed ones.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- A standard complex Gaussian coefficient is at distance larger than `T` from `b` with
probability at most `e^{-(T/2)²}`, if `T ≥ 2 |b|`. -/
private theorem measure_lt_norm_sub_le {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P) (n : ℕ) {b : ℂ} {T : ℝ} (hT : 2 * ‖b‖ ≤ T) :
    P {ω | T < ‖a n ω - b‖} ≤ ENNReal.ofReal (Real.exp (-(T / 2) ^ 2)) := by
  have := ha.isProbabilityMeasure
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have h1 : P {ω | T < ‖a n ω - b‖} ≤ P (a n ⁻¹' {w | (T / 2) ^ 2 < ‖w‖ ^ 2}) := by
    refine measure_mono fun ω (hω : T < ‖a n ω - b‖) ↦ ?_
    have h2 : ‖a n ω - b‖ ≤ ‖a n ω‖ + ‖b‖ := norm_sub_le _ _
    exact pow_lt_pow_left₀ (by linarith : T / 2 < ‖a n ω‖) (by positivity) two_ne_zero
  refine h1.trans_eq ?_
  have hlaw := ha.hasLaw n
  have hms : MeasurableSet {w : ℂ | (T / 2) ^ 2 < ‖w‖ ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hms, hlaw.map_eq,
    stdComplexGaussian_eq]
  have h5 : {w : ℂ | (T / 2) ^ 2 < ‖w‖ ^ 2} = (fun w : ℂ ↦ ‖w‖ ^ 2) ⁻¹' Ioi ((T / 2) ^ 2) :=
    rfl
  rw [h5, ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
    map_norm_sq_properComplexGaussianScalar]
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq one_pos, ite_eq_left (sq_nonneg _), one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.exp_le_one_iff.2
      (neg_nonpos.2 (sq_nonneg _))))]
  rw [sub_sub_cancel]

/-- The number of points of bounded count in the disc of radius `2 ^ k r`, weighted by `y`, for
the measure `L μ` with `μ` doubling. -/
private theorem tsum_indicator_ball_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {p : ℕ → ℂ} {L r Cc y : ℝ} (hL : 0 ≤ L) (hCc : 0 ≤ Cc) (hy : 0 ≤ y) (k : ℕ)
    (hfin : {n | p n ∈ ball 0 (2 ^ k * r)}.Finite)
    (hcard : ({n | p n ∈ ball 0 (2 ^ k * r)}.ncard : ℝ) ≤
      Cc * (scaled L μ).real (ball 0 (2 ^ k * r))) :
    ∑' n, {n | p n ∈ ball 0 (2 ^ k * r)}.indicator (fun _ ↦ ENNReal.ofReal y) n ≤
      ENNReal.ofReal (Cc * L * μ.real (ball 0 r) * Cd ^ k * y) := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ indicator_of_notMem (by simpa using hn) _,
    Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (hfin.mem_toFinset.1 hn) _,
    Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ hfin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hy)
  refine hcard.trans ?_
  have h1 : μ.real (ball 0 (2 ^ k * r)) ≤ Cd ^ k * μ.real (ball 0 r) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (hμ.measure_ball_two_pow_le 0 r k).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ofReal_measureReal (hμ.measure_ball_lt_top 0 r).ne]
  rw [scaled, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hL]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hL) hCc).trans_eq (by ring)

/-- The sum of the geometric series `∑ A q ^ (j + 1)` with ratio `q ≤ 1/2` is at most `2 A q`. -/
private theorem tsum_ofReal_mul_pow_succ_le {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑' j : ℕ, ENNReal.ofReal (A * q ^ (j + 1)) ≤ ENNReal.ofReal (2 * (A * q)) := by
  have hgeo : HasSum (fun j : ℕ ↦ A * q ^ (j + 1)) (A * q * (1 - q)⁻¹) := by
    simp only [pow_succ', ← mul_assoc]
    exact (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hgeo.summable, hgeo.tsum_eq]
  have h1 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))

/-- The thresholds on `L` in the proof of `tsum_measure_far_le`. -/
private theorem eventually_coeff_thresholds (B C D E : ℝ) {γ a r : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hr : 0 < r) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ C * L ^ (-γ) ≤ r ∧ 2 * |B| * C ≤ L * r ∧
      D * Real.exp (-(a * L)) ≤ 1 / 2 ∧ 2 * E * (L * Real.exp (-(a * L))) ≤ 1 / 2 := by
  refine (eventually_ge_atTop 1).and (.and (eventually_mul_rpow_neg_le C hγ hr)
    (.and ((tendsto_id.atTop_mul_const hr).eventually_ge_atTop _) (.and ?_ ?_)))
  · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).const_mul D
    simp only [Real.rpow_zero, one_mul, mul_zero, neg_mul] at h
    exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le
  · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul (2 * E)
    simp only [Real.rpow_one, mul_zero, neg_mul] at h
    exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le

/-- The coefficients far from the disc satisfy the first event with probability at least `1/2`. -/
theorem tsum_measure_far_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (N : ℕ)
    (B : ℝ) {r : ℝ} (hr : 0 < r) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ,
      HasBoundedCount (scaled L μ) p N →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ B) →
      ∑' n, (if ‖p n‖ < r then 0 else
        P {ω | L * ‖p n‖ / massRadius (scaled L μ) 0 < ‖a n ω - b n‖}) ≤ 1 / 2 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ 0
  obtain ⟨Cc, hCc, hcount⟩ := encard_mem_ball_le Cd N
  set aa : ℝ := r ^ 2 / (4 * C₃ ^ 2) with haa
  have haa0 : 0 < aa := by positivity
  set m : ℝ := μ.real (ball 0 r)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (eventually_coeff_thresholds B C₃ Cd (Cc * m * Cd) hγ haa0 hr)
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL p hp Ω _ P a ha b hb ↦ ?_⟩
  obtain ⟨hL1, hLr, hLB, hLx, hLf⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have := ha.isProbabilityMeasure
  have hL0 : 0 < L := by linarith
  have hμL : IsDoublingMeasure (scaled L μ) Cd :=
    (hφ.scaled hL0).isDoublingMeasure (hμ.doublingWith.scaled L)
  set ρ := massRadius (scaled L μ) 0
  have hρ : 0 < ρ := hμL.massRadius_pos 0
  have hρle : ρ ≤ C₃ * L ^ (-γ) := (hrad L hL1 0 (by simp)).2
  have hρC : ρ ≤ C₃ := hρle.trans (mul_le_of_le_one_right hC₃.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)))
  set x : ℝ := Real.exp (-(aa * L ^ 2)) with hx
  have hxL : x ≤ Real.exp (-(aa * L)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ haa0.le))
    nlinarith
  -- one term
  set e : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (x ^ (j + 1))
  have hterm : ∀ n, r ≤ ‖p n‖ → ∀ j : ℕ, 2 ^ j * r ≤ ‖p n‖ →
      P {ω | L * ‖p n‖ / ρ < ‖a n ω - b n‖} ≤ e j := by
    intro n _ j hj
    set T := L * ‖p n‖ / ρ with hTdef
    have hT1 : L * (2 ^ j * r) / C₃ ≤ T := by
      rw [hTdef]
      gcongr
    have hTB : 2 * |B| ≤ T := by
      refine le_trans ?_ hT1
      rw [le_div_iff₀ hC₃]
      refine hLB.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le ?_) hL0.le)
      exact one_le_pow₀ one_le_two
    have h3 : 2 * ‖b n‖ ≤ T :=
      (mul_le_mul_of_nonneg_left ((hb n).trans (le_abs_self B)) zero_le_two).trans hTB
    refine (measure_lt_norm_sub_le ha n h3).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hx, ← Real.exp_natCast_mul, Real.exp_le_exp]
    have h6 : L * (2 ^ j * r) / C₃ / 2 ≤ T / 2 := by gcongr
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    have h8 : ((j : ℝ) + 1) ≤ (2 ^ j) ^ 2 := by
      have : j + 1 ≤ (2 ^ j) ^ 2 :=
        (Nat.lt_two_pow_self (n := j)).trans_le (Nat.le_self_pow two_ne_zero _)
      exact_mod_cast this
    have h9 : (L * (2 ^ j * r) / C₃ / 2) ^ 2 = aa * L ^ 2 * (2 ^ j) ^ 2 := by
      rw [haa]; field_simp; ring
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ aa * L ^ 2 by positivity)
    push_cast
    linear_combination h7 + h10 + h9.le
  -- the dyadic decomposition
  have hdy : ∀ n, (if ‖p n‖ < r then 0 else P {ω | L * ‖p n‖ / ρ < ‖a n ω - b n‖}) ≤
      ∑' j : ℕ, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n := by
    intro n
    split_ifs with hn
    · simp
    push Not at hn
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ((one_le_div hr).2 hn) one_lt_two
    rw [le_div_iff₀ hr] at hj1
    rw [div_lt_iff₀ hr] at hj2
    refine (hterm n hn j hj1).trans
      (le_trans ?_ (CompleteLattice.summable.le_tsum j fun _ _ ↦ zero_le))
    rw [indicator_of_mem (show n ∈ {n | p n ∈ ball 0 (2 ^ (j + 1) * r)} from
      mem_ball_zero_iff.2 hj2)]
  have hcard : ∀ j : ℕ, ∑' n, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n ≤
      ENNReal.ofReal (Cc * L * m * Cd ^ (j + 1) * x ^ (j + 1)) := by
    intro j
    have hR : ρ ≤ 2 ^ (j + 1) * r := (hρle.trans hLr).trans
      (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two))
    obtain ⟨hfin, hcard⟩ := hcount _ hμL ℕ p hp 0 _ hR
    exact tsum_indicator_ball_le hμ hL0.le hCc.le (by positivity) _ hfin hcard
  set q : ℝ := Cd * x with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxL (NNReal.coe_nonneg _)).trans hLx
  calc _ ≤ ∑' n, ∑' j : ℕ, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n :=
        tsum_le_tsum hdy
    _ = ∑' j : ℕ, ∑' n, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n :=
        tsum_comm
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Cc * L * m * q ^ (j + 1)) := by
        refine tsum_le_tsum fun j ↦ (hcard j).trans_eq ?_
        rw [hq, mul_pow, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * (Cc * L * m * q)) :=
        tsum_ofReal_mul_pow_succ_le (by positivity) hq0 hq1
    _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hLf)
        have h2 : Cc * L * m * q ≤ Cc * L * m * (Cd * Real.exp (-(aa * L))) := by
          rw [hq]; gcongr
        linear_combination 2 * h2
    _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end RandomZeros
