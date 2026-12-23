/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.VarianceLower

/-!
# Large deviations: elementary tools

Integrals over discs in polar coordinates, coverings of a disc, sums of Gaussian tails, and the
uniform smallness of the mass of small discs.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian ComplexOrder

public section

namespace RandomZeros

universe v

/-- The integrand of the integral over a disc in polar coordinates is integrable. -/
theorem integrableOn_circleAverage {F : ℂ → ℝ} {ζ : ℂ} {s : ℝ}
    (hF : IntegrableOn F (ball ζ s)) :
    IntegrableOn (fun r ↦ 2 * Real.pi * r * Real.circleAverage F ζ r) (Ioo 0 s) := by
  set G : ℂ → ℝ := (ball ζ s).indicator F
  have hGi : Integrable G := hF.integrable_indicator measurableSet_ball
  have h1 := TauCeti.integrableOn_comp_complexPolarCoord_symm_iff.mpr (hGi.comp_add_left ζ)
  rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have h2 := h1.integral_prod_left
  have h3 : ∀ r : ℝ, (∫ θ in Ioo (-Real.pi) Real.pi,
      r • G (ζ + Complex.polarCoord.symm (r, θ))) =
      2 * Real.pi * r * Real.circleAverage G ζ r := by
    intro r
    have hp : Function.Periodic (fun θ ↦ G (circleMap ζ r θ)) (2 * Real.pi) := fun θ ↦ by
      simp only [periodic_circleMap ζ r θ]
    have h4 := hp.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h4
    simp_rw [TauCeti.add_polarCoord_symm_eq_circleMap]
    rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), h4, Real.circleAverage_def]
    simp only [smul_eq_mul]
    field_simp
  simp only [h3] at h2
  have h5 : IntegrableOn (fun r ↦ 2 * Real.pi * r * Real.circleAverage G ζ r) (Ioo 0 s) :=
    IntegrableOn.mono_set h2 Ioo_subset_Ioi_self
  refine h5.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  simp only
  congr 1
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_of_pos hr.1, mem_sphere] at hz
  exact indicator_of_mem (mem_ball.2 (by rw [hz]; exact hr.2)) F

/-- The integral over a disc as an integral of circle averages. -/
theorem setIntegral_ball_eq_circle {F : ℂ → ℝ} {ζ : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hF : IntegrableOn F (ball ζ s)) :
    ∫ z in ball ζ s, F z = ∫ r in Ioo 0 s, 2 * Real.pi * r * Real.circleAverage F ζ r := by
  rw [setIntegral_ball_eq_intervalIntegral_circleAverage ζ hs hF,
    intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  rfl

/-- `∫₀ˢ 2 π r c dr = π s² c`. -/
theorem setIntegral_Ioo_two_pi_mul {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    ∫ r in Ioo 0 s, 2 * Real.pi * r * c = Real.pi * s ^ 2 * c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The area of a disc. -/
theorem volume_real_ball_complex {ζ : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    volume.real (ball ζ s) = Real.pi * s ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

/-- A continuous function is integrable on a disc. -/
theorem integrableOn_ball_of_continuous {F : ℂ → ℝ} (hF : Continuous F) (ζ : ℂ)
    (s : ℝ) : IntegrableOn F (ball ζ s) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall ζ s)).mono_set
    ball_subset_closedBall

/-- `log |g|` is integrable on a disc, for `g ≠ 0` entire. -/
theorem integrableOn_log_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g ≠ 0)
    (ζ : ℂ) (s : ℝ) : IntegrableOn (fun z ↦ Real.log ‖g z‖) (ball ζ s) :=
  ((locallyIntegrable_log_norm hg hg0).integrableOn_isCompact
    (isCompact_closedBall ζ s)).mono_set ball_subset_closedBall

/-- A disc of radius `R` is covered by at most `(8 R / r + 5)²` discs of radius `r`, with centres
in the disc. -/
theorem exists_finset_cover {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ S : Finset ℂ, (∀ z ∈ S, z ∈ closedBall (0 : ℂ) R) ∧ (S.card : ℝ) ≤ (8 * R / r + 5) ^ 2 ∧
      ∀ x ∈ closedBall (0 : ℂ) R, ∃ z ∈ S, dist x z < r := by
  classical
  set h : ℝ := r / 4 with hh
  have hh0 : 0 < h := by positivity
  set N : ℤ := ⌈R / h⌉ + 1 with hN
  have hN0 : 0 ≤ N := by
    have := Int.ceil_nonneg (div_nonneg hR hh0.le)
    omega
  set grid : ℤ × ℤ → ℂ := fun p ↦ ⟨p.1 * h, p.2 * h⟩ with hgrid
  set pick : ℤ × ℤ → ℂ := fun p ↦
    if hp : ∃ w ∈ closedBall (0 : ℂ) R, dist w (grid p) < r / 2 then hp.choose else 0 with hpick
  set I := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N with hI
  refine ⟨(I.image pick).filter (· ∈ closedBall (0 : ℂ) R),
    fun z hz ↦ (Finset.mem_filter.1 hz).2, ?_, fun x hx ↦ ?_⟩
  · have h1 : ((I.image pick).filter (· ∈ closedBall (0 : ℂ) R)).card ≤ I.card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 : I.card = (2 * N + 1).toNat ^ 2 := by
      rw [hI, Finset.card_product, Int.card_Icc, sq]
      congr 2 <;> omega
    have h3 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      have h4 : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h4
    have h5 : (N : ℝ) ≤ R / h + 2 := by
      rw [hN]
      push_cast
      linarith [Int.ceil_lt_add_one (R / h)]
    have h6 : 2 * (N : ℝ) + 1 ≤ 8 * R / r + 5 := by
      have e : 8 * R / r + 5 = 2 * (R / h + 2) + 1 := by
        rw [hh]
        field_simp
        ring
      rw [e]
      linarith
    have h7 : (0 : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ N := by exact_mod_cast hN0
      positivity
    calc (((I.image pick).filter (· ∈ closedBall (0 : ℂ) R)).card : ℝ) ≤ (I.card : ℝ) := by
          exact_mod_cast h1
      _ = (2 * (N : ℝ) + 1) ^ 2 := by rw [h2, Nat.cast_pow, h3]
      _ ≤ _ := pow_le_pow_left₀ h7 h6 2
  · set p : ℤ × ℤ := (⌊x.re / h⌋, ⌊x.im / h⌋) with hp
    have hfl : ∀ t : ℝ, |t - ⌊t / h⌋ * h| ≤ h := by
      intro t
      have h1 := Int.floor_le (t / h)
      have h2 := Int.lt_floor_add_one (t / h)
      rw [le_div_iff₀ hh0] at h1
      rw [div_lt_iff₀ hh0] at h2
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hxg : dist x (grid p) < r / 2 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 := hfl x.re
      have h2 := hfl x.im
      simp only [hgrid, hp, Complex.sub_re, Complex.sub_im]
      rcases h1.lt_or_eq with h3 | h3
      · linarith
      · have := Int.lt_floor_add_one (x.re / h)
        rw [div_lt_iff₀ hh0] at this
        have h4 := Int.floor_le (x.re / h)
        rw [le_div_iff₀ hh0] at h4
        rw [abs_of_nonneg (by linarith)] at h3
        linarith
    have hex : ∃ w ∈ closedBall (0 : ℂ) R, dist w (grid p) < r / 2 := ⟨x, hx, hxg⟩
    have hpk : pick p = hex.choose := by
      rw [hpick]
      exact dite_eq_left hex
    have hmem : ∀ t : ℝ, |t| ≤ R → ⌊t / h⌋ ∈ Finset.Icc (-N) N := by
      intro t ht
      have h1 : |t / h| ≤ R / h := by
        rw [abs_div, abs_of_pos hh0]
        gcongr
      rw [abs_le] at h1
      have h2 := Int.le_ceil (R / h)
      rw [Finset.mem_Icc, hN]
      constructor
      · apply Int.le_floor.2
        push_cast
        linarith
      · apply Int.floor_le_iff.2
        push_cast
        linarith
    have hxR : ‖x‖ ≤ R := by simpa using hx
    refine ⟨pick p, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨hmem _ ((Complex.abs_re_le_norm x).trans hxR),
        hmem _ ((Complex.abs_im_le_norm x).trans hxR)⟩), ?_⟩, ?_⟩
    · rw [hpk]
      exact hex.choose_spec.1
    · rw [hpk]
      have h1 := hex.choose_spec.2
      have h2 := dist_triangle_right x hex.choose (grid p)
      linarith

/-- A finite number of Gaussian tails is bounded by a Gaussian tail. -/
theorem exists_mul_exp_neg_le {J c : ℝ} (hJ : 0 < J) (hc : 0 < c) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      J * Real.exp (-(c * L ^ 2)) ≤ Real.exp (-(c / 2 * L ^ 2)) := by
  refine ⟨max 1 (2 * |Real.log J| / c), lt_max_of_lt_left one_pos, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h1 : 2 * |Real.log J| / c ≤ L := (le_max_right _ _).trans hL
  rw [div_le_iff₀ hc] at h1
  have h2 : L ≤ L ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have h4 := le_abs_self (Real.log J)
  conv_lhs => rw [← Real.exp_log hJ]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- The integral of a nonnegative function over a set covered by finitely many sets. -/
theorem setIntegral_le_sum_of_subset {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → ℝ} (hF : ∀ x, 0 ≤ F x) {A : Set X} {B : ι → Set X} (S : Finset ι)
    (hB : ∀ i ∈ S, IntegrableOn F (B i) ν) (hA : A ⊆ ⋃ i ∈ S, B i) :
    ∫ x in A, F x ∂ν ≤ ∑ i ∈ S, ∫ x in B i, F x ∂ν := by
  have hU : IntegrableOn F (⋃ i ∈ S, B i) ν := integrableOn_finset_iUnion.2 hB
  refine (setIntegral_mono_set hU (ae_of_all _ hF) (ae_of_all _ hA)).trans ?_
  have hle : ν.restrict (⋃ i ∈ S, B i) ≤ ∑ i ∈ S, ν.restrict (B i) := by
    refine Measure.le_iff.2 fun t ht ↦ ?_
    rw [Measure.restrict_apply ht, sum_apply, inter_iUnion₂]
    refine (measure_biUnion_finset_le S _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Measure.restrict_apply ht]
  refine (integral_mono_measure hle (ae_of_all _ hF)
    (integrable_finsetSum_measure.2 hB)).trans_eq ?_
  exact integral_finsetSum_measure hB

/-- On a bounded set the discs of a small radius have small mass. -/
theorem exists_measure_ball_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd) (R : ℝ)
    {A' : ℝ} (hA'0 : 0 < A') : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) R, μ.real (ball z (3 * s)) ≤ A' := by
  obtain ⟨γb, Ab, hγb, hγb1, hAb, hbd⟩ := measure_rhoBall_bounds Cd
  obtain ⟨γ, γ', -, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₂, hC₂, hρlow⟩ := hrad μ hμ R
  set s : ℝ := min 1 (min (1 / (3 * C₂)) ((A' / Ab) ^ (1 / γb) / (3 * C₂)))
  have hs0 : 0 < s := by
    have : 0 < (A' / Ab) ^ (1 / γb) := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨s, hs0, min_le_left _ _, fun z hz ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have h1 := (hρlow 1 le_rfl z hz).1
  have hsc : scaled 1 μ = μ := by rw [scaled, ENNReal.ofReal_one, one_smul]
  rw [hsc, Real.one_rpow, mul_one] at h1
  set t : ℝ := 3 * s / massRadius μ z with ht
  have ht0 : 0 < t := by positivity
  have htC : t ≤ 3 * s * C₂ := by
    rw [ht, div_le_iff₀ hρ]
    have h2 : 1 ≤ C₂ * massRadius μ z := by
      rwa [inv_le_iff_one_le_mul₀' hC₂] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * s by positivity)
    linarith
  have hs2 : s ≤ 1 / (3 * C₂) := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ (A' / Ab) ^ (1 / γb) / (3 * C₂) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hs2 hs3
  have ht1 : t ≤ 1 := htC.trans (by linarith)
  have htA : t ≤ (A' / Ab) ^ (1 / γb) := htC.trans (by linarith)
  have htγ : t ^ γb ≤ A' / Ab := by
    have h2 := Real.rpow_le_rpow ht0.le htA hγb.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγb.ne', Real.rpow_one] at h2
  have hmax : max (t ^ γb) (t ^ (1 / γb)) ≤ A' / Ab := by
    refine max_le htγ (le_trans (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_) htγ)
    exact hγb1.trans ((one_le_div hγb).2 hγb1)
  have h2 := (hbd μ hμ z t ht0).2
  have e : rhoBall μ z t = ball z (3 * s) := by
    rw [rhoBall, ht, div_mul_cancel₀ _ hρ.ne']
  rw [e] at h2
  refine ENNReal.toReal_le_of_le_ofReal hA'0.le (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  have h3 := mul_le_mul_of_nonneg_left hmax hAb.le
  rwa [mul_div_cancel₀ _ hAb.ne'] at h3

end RandomZeros
