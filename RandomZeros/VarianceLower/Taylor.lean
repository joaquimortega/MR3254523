/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs
import MarcoMassanedaOrtega.Integrals

/-!
# A Taylor estimate at the scale `r`

A smooth function is controlled on a disc by its mean square and by a bound for its derivatives of
order `k`.

## Implementation notes

* In `abs_sub_sq_le_of_taylor` the gradient is recovered from the directional derivatives by
  `π |∇h|² ≤ |∇h| ∫ |∂_e h| de`, instead of the exact value `4 |∇h|` of the integral.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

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

/-- Cauchy–Schwarz on the disc of radius `1/2`, whose area is at most `1`. -/
private theorem sq_setIntegral_abs_le {h : ℂ → ℝ} (hh : Continuous h) :
    (∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|) ^ 2 ≤ ∫ ζ in ball (0 : ℂ) (1 / 2), h ζ ^ 2 := by
  set S : Set ℂ := ball 0 (1 / 2) with hS
  have hi {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f S :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) (1 / 2))).mono_set
      ball_subset_closedBall
  have hV : volume.real S = Real.pi / 4 := by
    rw [hS, measureReal_def, volume_ball_eq_ofReal 0 (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hV0 : 0 < volume.real S := by rw [hV]; positivity
  have hV1 : volume.real S ≤ 1 := by rw [hV]; linarith [Real.pi_le_four]
  have h1 := (even_two.convexOn_pow (𝕜 := ℝ)).map_set_average_le (μ := volume) (t := S)
    (f := fun ζ ↦ |h ζ|) (continuous_pow 2).continuousOn isClosed_univ
    (measure_ball_pos volume (0 : ℂ) (by norm_num)).ne' measure_ball_lt_top.ne (by simp)
    (hi hh.abs) (hi (hh.abs.pow 2))
  simp only [setAverage_eq, sq_abs, smul_eq_mul] at h1
  set V := volume.real S
  set J := ∫ ζ in S, |h ζ|
  set I₂ := ∫ ζ in S, h ζ ^ 2
  have hI0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : J ^ 2 ≤ V * I₂ := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg V)
    refine le_of_eq_of_le ?_ (this.trans_eq ?_)
    · field_simp
    · field_simp
  exact h2.trans (mul_le_of_le_one_left hI0 hV1)

/-- A real linear form on `ℂ` is bounded by the mean of its absolute value on the unit circle:
`π ‖L‖ ≤ ∫ |L(e^{it})| dt`. -/
theorem pi_mul_norm_le_integral_abs_apply_exp (L : ℂ →L[ℝ] ℝ) :
    Real.pi * ‖L‖ ≤ ∫ t in Ioo (-Real.pi) Real.pi, |L (Complex.exp (t * I))| := by
  set a := L 1
  set b := L I
  have hLv (v : ℂ) : L v = v.re * a + v.im * b := by
    have e : v = v.re • (1 : ℂ) + v.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hLe (t : ℝ) : L (Complex.exp (t * I)) = Real.cos t * a + Real.sin t * b := by
    rw [hLv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖L‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).1
      (L.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_)
    rw [Real.norm_eq_abs, hLv]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (v.re * b - v.im * a)]
  have e : ∫ t in (-Real.pi)..Real.pi, (Real.cos t * a + Real.sin t * b) ^ 2 =
      Real.pi * (a ^ 2 + b ^ 2) := by
    have e1 : (fun t ↦ (Real.cos t * a + Real.sin t * b) ^ 2) = fun t ↦
        a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 +
          2 * a * b * (Real.sin t * Real.cos t) := by
      funext t; ring
    rw [e1, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
      integral_sin_mul_cos₁]
    · simp only [Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hlow : Real.pi * ‖L‖ ^ 2 ≤
      ‖L‖ * ∫ t in Ioo (-Real.pi) Real.pi, |L (Complex.exp (t * I))| := by
    refine (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans ?_
    rw [← e, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_const_mul]
    have hc : Continuous fun t : ℝ ↦ L (Complex.exp (t * I)) := by
      simp only [hLe]; fun_prop
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_const.mul hc.abs).intervalIntegrable _ _) fun t _ ↦ ?_
    rw [← hLe, ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans_eq ?_) (abs_nonneg _)
    rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases (norm_nonneg L).lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_left (by rw [sq] at hlow; linarith) h0
  · rw [← h0, mul_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _

/-- The gradient on the disc of radius `1/4` is controlled by the `L¹` norm on the disc of radius
`1/2` and the derivatives of order `k`. -/
private theorem norm_fderiv_le_of_taylor (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ x ∈ ball (0 : ℂ) (1 / 4),
      ‖fderiv ℝ h x‖ ≤ C * ((∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|) + M) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, one_pos, fun h _ M hM x _ ↦ ?_⟩
    have h1 := hM x
    rw [norm_iteratedFDeriv_one] at h1
    rw [one_mul]
    exact h1.trans (le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _))
  obtain ⟨C, hC, H⟩ := abs_fderiv_apply_le k hk2
  refine ⟨C * 2, by positivity, fun h hh M hM x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set J := ∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  set L := fderiv ℝ h x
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
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hC.le) (le_of_eq (by ring)))
  have h2 := (pi_mul_norm_le_integral_abs_apply_exp L).trans hup
  have h3 : C * J ≤ C * J * Real.pi :=
    le_mul_of_one_le_right (mul_nonneg hC.le hJ0) (by linarith [Real.pi_gt_three])
  have h4 : ‖L‖ ≤ C * J + C * M * 2 := by
    refine le_of_mul_le_mul_left ?_ Real.pi_pos
    linarith
  have h5 : 0 ≤ C * J := mul_nonneg hC.le hJ0
  have : 0 ≤ C * M := mul_nonneg hC.le hM0
  linarith

/-- The estimate of `abs_sub_sq_le_of_taylor` on the unit scale. -/
private theorem abs_sub_sq_le_of_taylor_unit (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℂ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ M : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ M) →
    ∀ w : ℂ, ‖w‖ < 1 / 4 →
      (h 0 - h w) ^ 2 ≤ ‖w‖ ^ 2 * (C * ((∫ ζ in ball (0 : ℂ) (1 / 2), h ζ ^ 2) + M ^ 2)) := by
  obtain ⟨C, hC, H⟩ := norm_fderiv_le_of_taylor k hk
  refine ⟨2 * C ^ 2, by positivity, fun h hh M hM w hw ↦ ?_⟩
  set J := ∫ ζ in ball (0 : ℂ) (1 / 2), |h ζ|
  have h1 := (convex_ball (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
    (f := h) (C := C * (J + M)) (x := w) (y := 0)
    (fun x _ ↦ hh.differentiable (by simp) x) (H h hh M hM)
    (by rwa [mem_ball_zero_iff]) (mem_ball_self (by norm_num))
  rw [zero_sub, norm_neg, Real.norm_eq_abs] at h1
  have h2 : (h 0 - h w) ^ 2 ≤ (C * (J + M) * ‖w‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  set I₂ := ∫ ζ in ball (0 : ℂ) (1 / 2), h ζ ^ 2
  have h3 : J ^ 2 ≤ I₂ := sq_setIntegral_abs_le hh.continuous
  refine h2.trans ?_
  have h7 : (J + M) ^ 2 ≤ 2 * (I₂ + M ^ 2) := by nlinarith [sq_nonneg (J - M)]
  rw [mul_pow, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left h7 (sq_nonneg C)).trans_eq (by ring)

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

end RandomZeros
