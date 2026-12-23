/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Law

/-!
# The covariance of the logarithms of two Gaussian variables

If `(ξ, η)` is a centred proper complex Gaussian vector with `E|ξ|² = E|η|² = 1` and `E ξ η̄ = θ`,
then `Cov(log|ξ|, log|η|) = ¼ ∑_{n ≥ 1} |θ|^{2n} / n²`.

## Implementation notes

SIMPLIFICATION. The covariance is not computed as in the written proof (circle average, exponential
integrals, separate cases `t = 0, 1`, limit for `Var log|ξ|²`).  By Frullani's formula
`log r = ∫₀^∞ (e^{-u} - e^{-ur}) / u du`, whose integrand has constant sign, Fubini's theorem gives
`Cov(log|X|², log|Y|²) = ∫∫ (E e^{-u|X|² - v|Y|²} - E e^{-u|X|²} E e^{-v|Y|²}) / (uv)`, and
`E e^{-u|X|² - v|Y|²} = ((1+u)(1+v) - uv|θ|²)⁻¹`.  The geometric series in
`|θ|² u/(1+u) v/(1+v)` integrates term by term to `∑ |θ|^{2n}/n²`.  This works for all `|θ| ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Laplacian

public section

namespace RandomZeros

/-- The dilogarithm `Li₂(t) = ∑_{n ≥ 1} tⁿ / n²`. -/
@[expose] noncomputable def dilog (t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ (n + 1) / ((n : ℝ) + 1) ^ 2

/-- `∑_{n ≥ 1} 1 / n² = π² / 6`, with the summation index shifted. -/
private theorem hasSum_inv_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h

/-- The series of the dilogarithm converges on `[0, 1]`. -/
theorem summable_dilog {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Summable fun n : ℕ ↦ t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
  hasSum_inv_add_one_sq.summable.of_nonneg_of_le (fun n ↦ by positivity)
    fun n ↦ by gcongr; exact pow_le_one₀ h0 h1

/-- `t ≤ Li₂(t) ≤ 2 t` on `[0, 1]`. -/
theorem dilog_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ dilog t ∧ dilog t ≤ 2 * t := by
  constructor
  · have h := (summable_dilog h0 h1).le_tsum 0 fun n _ ↦ by positivity
    simpa [dilog] using h
  · have h : dilog t ≤ t * (Real.pi ^ 2 / 6) := by
      refine hasSum_le (fun n ↦ ?_) (summable_dilog h0 h1).hasSum
        (hasSum_inv_add_one_sq.mul_left t)
      rw [mul_one_div]
      gcongr
      exact pow_le_of_le_one h0 h1 n.succ_ne_zero
    have hπ : Real.pi ^ 2 / 6 ≤ 2 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith

/-- A standard complex Gaussian is almost surely not zero. -/
private theorem ae_norm_pos : ∀ᵐ z : ℂ ∂stdComplexGaussian, 0 < ‖z‖ :=
  ae_ne_zero_stdComplexGaussian.mono fun _ ↦ norm_pos_iff.2

/-- `|z|^r` is integrable against the standard complex Gaussian if `r > -2`. -/
private theorem integrable_norm_rpow {r : ℝ} (hr : -2 < r) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ r) stdComplexGaussian := by
  refine .of_integral_ne_zero ?_
  rw [stdComplexGaussian_eq, integral_norm_rpow_properComplexGaussianScalar hr]
  exact (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- `|log r| ≤ (r^a + r^{-a}) / a` for `a > 0`. -/
private theorem abs_log_le_rpow {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    |Real.log r| ≤ (r ^ a + r ^ (-a)) / a := by
  have h1 := Real.log_le_rpow_div hr ha
  have h2 := Real.log_le_rpow_div (inv_nonneg.2 hr) ha
  rw [Real.log_inv, Real.inv_rpow hr, ← Real.rpow_neg hr] at h2
  have h3 : 0 ≤ r ^ a / a := by positivity
  have h4 : 0 ≤ r ^ (-a) / a := by positivity
  rw [add_div, abs_le]
  constructor <;> linarith

/-- `log |z|` belongs to every `Lᵖ`, `p < ∞`, of the standard complex Gaussian. -/
theorem memLp_log_norm_stdComplexGaussian (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ℂ ↦ Real.log ‖z‖) p stdComplexGaussian := by
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ Real.log ‖z‖) stdComplexGaussian :=
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  set a : ℝ := (p.toReal + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have haq : a * p.toReal < 1 := by
    rw [ha, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have key (b : ℝ) (hb : -2 < b * p.toReal) :
      MemLp (fun z : ℂ ↦ ‖z‖ ^ b) p stdComplexGaussian := by
    rw [← integrable_norm_rpow_iff (measurable_norm.pow_const b).aestronglyMeasurable hp0 hp]
    refine (integrable_norm_rpow hb).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_mul (norm_nonneg z)]
  refine (((key a ?_).add (key (-a) ?_)).const_mul a⁻¹).mono' hm (.of_forall fun z ↦ ?_)
  · nlinarith [mul_nonneg ha0.le hq]
  · linarith
  · rw [Real.norm_eq_abs, Pi.add_apply, inv_mul_eq_div]
    exact abs_log_le_rpow (norm_nonneg z) ha0

/-- `E log |z| = -γ / 2` for a standard complex Gaussian `z`: the derivative at `0` of
`E |z|^s = Γ(1 + s/2)`. -/
theorem integral_log_norm_stdComplexGaussian :
    ∫ z, Real.log ‖z‖ ∂stdComplexGaussian = -Real.eulerMascheroniConstant / 2 := by
  set bound : ℂ → ℝ := fun z ↦
    4 * (‖z‖ ^ (3 / 4 : ℝ) + ‖z‖ ^ (1 / 4 : ℝ) + ‖z‖ ^ (-(1 / 4) : ℝ) + ‖z‖ ^ (-(3 / 4) : ℝ))
    with hbound
  have hbi : Integrable bound stdComplexGaussian :=
    ((((integrable_norm_rpow (by norm_num)).add (integrable_norm_rpow (by norm_num))).add
      (integrable_norm_rpow (by norm_num))).add (integrable_norm_rpow (by norm_num))).const_mul 4
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdComplexGaussian) (F := fun (s : ℝ) (z : ℂ) ↦ ‖z‖ ^ s)
    (F' := fun (s : ℝ) (z : ℂ) ↦ ‖z‖ ^ s * Real.log ‖z‖) (x₀ := (0 : ℝ))
    (s := ball (0 : ℝ) (1 / 2)) (bound := bound)
    (ball_mem_nhds _ (by norm_num))
    (.of_forall fun s ↦ (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ s).aestronglyMeasurable)
    (integrable_norm_rpow (by norm_num))
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ (0 : ℝ) * Real.log ‖z‖).aestronglyMeasurable
    (by
      filter_upwards [ae_norm_pos] with z hz s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
      have h1 : ‖z‖ ^ s ≤ ‖z‖ ^ (1 / 2 : ℝ) + ‖z‖ ^ (-(1 / 2) : ℝ) := by
        rcases le_total 1 ‖z‖ with h | h
        · exact (Real.rpow_le_rpow_of_exponent_le h hs.2.le).trans
            (le_add_of_nonneg_right (by positivity))
        · exact (Real.rpow_le_rpow_of_exponent_ge hz h hs.1.le).trans
            (le_add_of_nonneg_left (by positivity))
      have h2 := abs_log_le_rpow hz.le (by norm_num : (0 : ℝ) < 1 / 4)
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
      have e (b c d : ℝ) (h : b + c = d) : ‖z‖ ^ b * ‖z‖ ^ c = ‖z‖ ^ d := by
        rw [← Real.rpow_add hz, h]
      simp only [hbound]
      linear_combination
        4 * e (1 / 2) (1 / 4) (3 / 4) (by norm_num) +
          4 * e (1 / 2) (-(1 / 4)) (1 / 4) (by norm_num) +
          4 * e (-(1 / 2)) (1 / 4) (-(1 / 4)) (by norm_num) +
          4 * e (-(1 / 2)) (-(1 / 4)) (-(3 / 4)) (by norm_num))
    hbi
    (by
      filter_upwards [ae_norm_pos] with z hz s _
      exact (Real.hasStrictDerivAt_const_rpow hz s).hasDerivAt)).2
  simp only [Real.rpow_zero, one_mul] at hd
  have hG : HasDerivAt (fun s : ℝ ↦ Real.Gamma (1 + s / 2))
      (-Real.eulerMascheroniConstant * (1 / 2)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    refine HasDerivAt.comp (h₂ := Real.Gamma) (0 : ℝ) ?_ h1
    simpa using Real.hasDerivAt_Gamma_one
  have heq : (fun s : ℝ ↦ ∫ z : ℂ, ‖z‖ ^ s ∂stdComplexGaussian) =ᶠ[𝓝 0]
      fun s ↦ Real.Gamma (1 + s / 2) := by
    filter_upwards [Ioi_mem_nhds (show (-2 : ℝ) < 0 by norm_num)] with s hs
    rw [stdComplexGaussian_eq, integral_norm_rpow_properComplexGaussianScalar hs]
  rw [(hd.congr_of_eventuallyEq heq.symm).unique hG]
  ring

/-! ### Frullani's formula and the Laplace transform of the squared moduli -/

/-- The integrand of Frullani's formula `log r = ∫₀^∞ (e^{-u} - e^{-ur}) / u du`. -/
private noncomputable def frul (r u : ℝ) : ℝ :=
  (Real.exp (-u) - Real.exp (-(u * r))) / u

/-- Frullani's integrand is measurable. -/
private theorem measurable_frul : Measurable (Function.uncurry frul) := by
  unfold frul Function.uncurry
  fun_prop

/-- `(e^{-u} - e^{-ur}) / u = ∫₁^r e^{-us} ds`. -/
private theorem frul_eq_intervalIntegral (r : ℝ) {u : ℝ} (hu : 0 < u) :
    frul r u = ∫ s in (1 : ℝ)..r, Real.exp (-(u * s)) := by
  have h (s : ℝ) : HasDerivAt (fun s ↦ -Real.exp (-(u * s)) / u) (Real.exp (-(u * s))) s := by
    have := (((hasDerivAt_id s).const_mul u).neg.exp).neg.div_const u
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (Continuous.intervalIntegrable (by fun_prop) _ _), frul, mul_one]
  ring

/-- Frullani's integrand is integrable on `(0, ∞)`. -/
private theorem integrableOn_frul {r : ℝ} (hr : 0 < r) : IntegrableOn (frul r) (Ioi 0) := by
  have hm : 0 < min 1 r := lt_min one_pos hr
  have hb : IntegrableOn (fun u : ℝ ↦ Real.exp (-(min 1 r) * u) * |r - 1|) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hm).mul_const _
  refine hb.mono' (measurable_frul.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [frul_eq_intervalIntegral r hu]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_mul, neg_le_neg_iff,
    mul_comm]
  exact mul_le_mul_of_nonneg_left hs.1.le hu.le

/-- Frullani's formula `∫₀^∞ (e^{-u} - e^{-ur}) / u du = log r`. -/
private theorem integral_frul {r : ℝ} (hr : 0 < r) : ∫ u in Ioi 0, frul r u = Real.log r := by
  have hm : 0 < min 1 r := lt_min one_pos hr
  have hint : Integrable (Function.uncurry fun u s : ℝ ↦ Real.exp (-(u * s)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc 1 r))) := by
    have hb : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(min 1 r) * p.1) * 1)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc 1 r))) := by
      have : IsFiniteMeasure (volume.restrict (uIoc 1 r)) :=
        isFiniteMeasure_restrict.2 (by simp [uIoc])
      exact (exp_neg_integrableOn_Ioi 0 hm).mul_prod (integrable_const 1)
    refine hb.mono' (by unfold Function.uncurry; fun_prop) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_uIoc)] with p hp
    rw [Function.uncurry, Real.norm_of_nonneg (Real.exp_nonneg _), mul_one, Real.exp_le_exp,
      neg_mul, neg_le_neg_iff, mul_comm]
    exact mul_le_mul_of_nonneg_left hp.2.1.le (le_of_lt hp.1)
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ frul_eq_intervalIntegral r hu,
    ← intervalIntegral_integral_swap (f := fun s u : ℝ ↦ Real.exp (-(u * s)))]
  · have h (s : ℝ) (hs : s ∈ uIcc 1 r) : ∫ u in Ioi 0, Real.exp (-(u * s)) = s⁻¹ := by
      have hs0 : 0 < s := hm.trans_le hs.1
      have := integral_exp_mul_Ioi (neg_neg_of_pos hs0) 0
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at this
      rw [← this]
      congr 1 with u
      ring_nf
    rw [intervalIntegral.integral_congr h, integral_inv_of_pos one_pos hr, div_one]
  · exact hint.swap

/-- Frullani's integrand has constant sign, so the integral of its modulus is `|log r|`. -/
private theorem integral_abs_frul {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi 0, |frul r u| = |Real.log r| := by
  rcases le_total 1 r with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), ← integral_frul hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      abs_of_nonneg (div_nonneg (sub_nonneg.2 ?_) hu.le)
    exact Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right hu.le h))
  · rw [abs_of_nonpos (Real.log_nonpos hr.le h), ← integral_frul hr, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hu.le)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_right hu.le h))

/-- `E exp(-v |w + s ζ|²)` for a standard complex Gaussian `ζ`. -/
private theorem integral_exp_neg_norm_sq (w : ℂ) (s : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, Real.exp (-(v * ‖w + (s : ℂ) * z‖ ^ 2)) ∂stdComplexGaussian =
      (1 + v * s ^ 2)⁻¹ * Real.exp (-(v * ‖w‖ ^ 2 / (1 + v * s ^ 2))) := by
  set b : ℝ := 1 + v * s ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hpt (z : ℂ) : Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) *
      Real.exp (-(v * ‖w + (s : ℂ) * z‖ ^ 2)) =
      Real.pi⁻¹ * Real.exp (-(v * ‖w‖ ^ 2)) *
        Real.exp (-b * ‖z‖ ^ 2 + -(2 * v * s) * inner ℝ w z) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Complex.real_smul,
      norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, hb]
    ring_nf
  have hG : ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2 + -(2 * v * s) * inner ℝ w z) =
      Real.pi / b * Real.exp ((2 * v * s) ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (b : ℂ))
      (by simpa using hb0) (-(2 * v * s) : ℂ) w
    rw [Complex.finrank_real_complex] at h
    norm_num only [Nat.cast_ofNat, div_self, Complex.cpow_one] at h
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [h, neg_sq]
  rw [stdComplexGaussian, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h0 (z : ℂ) : (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))).toReal =
      Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) := ENNReal.toReal_ofReal (by positivity)
  simp only [h0, smul_eq_mul, hpt]
  rw [integral_const_mul, hG]
  have he : Real.exp (-(v * ‖w‖ ^ 2 / b)) =
      Real.exp (-(v * ‖w‖ ^ 2)) * Real.exp ((2 * v * s) ^ 2 * ‖w‖ ^ 2 / (4 * b)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hb]
    field_simp
    ring
  rw [he]
  field_simp

/-- The joint Laplace transform of `|X|²` and `|Y|²`. -/
private theorem integral_exp_neg_pair {θ : ℂ} (hθ : ‖θ‖ ≤ 1) {u v : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    ∫ p : ℂ × ℂ, Real.exp (-(u * ‖p.1‖ ^ 2)) *
        Real.exp (-(v * ‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2))
        ∂stdComplexGaussian.prod stdComplexGaussian =
      ((1 + u) * (1 + v) - u * v * ‖θ‖ ^ 2)⁻¹ := by
  have ht : ‖θ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg θ) hθ
  have hs : √(1 - ‖θ‖ ^ 2) ^ 2 = 1 - ‖θ‖ ^ 2 := Real.sq_sqrt (by linarith)
  set b : ℝ := 1 + v * (1 - ‖θ‖ ^ 2) with hb
  have hb0 : 0 < b := by
    have := mul_nonneg hv (sub_nonneg.2 ht)
    positivity
  set c : ℝ := u + v * ‖θ‖ ^ 2 / b with hc
  have hc0 : 0 ≤ c := by positivity
  rw [integral_prod]
  swap
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [← Real.exp_add, Real.exp_le_one_iff]
    exact add_nonpos (neg_nonpos.2 (by positivity)) (neg_nonpos.2 (by positivity))
  have hin (x : ℂ) : ∫ z, Real.exp (-(u * ‖x‖ ^ 2)) *
      Real.exp (-(v * ‖conj θ * x + (√(1 - ‖θ‖ ^ 2) : ℂ) * z‖ ^ 2)) ∂stdComplexGaussian =
      b⁻¹ * Real.exp (-(c * ‖(0 : ℂ) + ((1 : ℝ) : ℂ) * x‖ ^ 2)) := by
    rw [integral_const_mul, integral_exp_neg_norm_sq _ _ hv, hs, ← hb, mul_left_comm,
      ← Real.exp_add, norm_mul, RCLike.norm_conj, Complex.ofReal_one, one_mul, zero_add, hc]
    ring_nf
  simp only [hin]
  rw [integral_const_mul, integral_exp_neg_norm_sq _ _ hc0]
  simp only [norm_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, neg_zero, Real.exp_zero]
  rw [← mul_inv]
  congr 1
  rw [hc, hb]
  rw [hb] at hb0
  field_simp
  ring

/-! ### The covariance -/

/-- `∫₀^∞ uⁿ / (1 + u)^{n+2} du = 1 / (n + 1)`. -/
private theorem integral_pow_div_Ioi (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u ^ n / (1 + u) ^ (n + 2) = ((n : ℝ) + 1)⁻¹ := by
  set g : ℝ → ℝ := fun u ↦ (1 - (1 + u)⁻¹) ^ (n + 1) / (n + 1) with hg
  have hd (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivAt g (u ^ n / (1 + u) ^ (n + 2)) u := by
    have h1 : (1 + u) ≠ 0 := by
      have : (0 : ℝ) ≤ u := hu
      positivity
    have h := (((((hasDerivAt_id u).const_add 1).fun_inv h1).const_sub 1).fun_pow
      (n + 1)).div_const ((n : ℝ) + 1)
    refine h.congr_deriv ?_
    have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    simp only [id_eq, h2, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, div_pow]
    field_simp
    ring
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ n / (1 + u) ^ (n + 2) := fun u (hu : 0 < u) ↦ by
    positivity
  have hlim : Tendsto g atTop (𝓝 ((n : ℝ) + 1)⁻¹) := by
    have h : Tendsto (fun u : ℝ ↦ (1 + u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have := ((h.const_sub 1).pow (n + 1)).div_const ((n : ℝ) + 1)
    simpa [hg, one_div] using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  simp [hg]

/-- The double integral which gives the covariance:
`∫∫ (((1+u)(1+v) - uvt)⁻¹ - (1+u)⁻¹ (1+v)⁻¹) / (uv) du dv = Li₂(t)`. -/
private theorem integral_covKernel_frul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ p : ℝ × ℝ, (((1 + p.1) * (1 + p.2) - p.1 * p.2 * t)⁻¹ - (1 + p.1)⁻¹ * (1 + p.2)⁻¹) /
        (p.1 * p.2) ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) = dilog t := by
  set k : ℕ → ℝ → ℝ := fun n u ↦ u ^ n / (1 + u) ^ (n + 2) with hk
  set F : ℕ → ℝ × ℝ → ℝ := fun n p ↦ t ^ (n + 1) * (k n p.1 * k n p.2) with hF
  have hFi (n : ℕ) : Integrable (F n)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    ((integral_pow_div_Ioi n).1.mul_prod (integral_pow_div_Ioi n).1).const_mul _
  have hFv (n : ℕ) : ∫ p, F n p ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) =
      t ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    simp only [hF, hk]
    rw [integral_const_mul, integral_prod_mul (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2))
      (fun u : ℝ ↦ u ^ n / (1 + u) ^ (n + 2)), (integral_pow_div_Ioi n).2, div_eq_mul_inv,
      ← inv_pow, sq ((n : ℝ) + 1)⁻¹]
  have hFn : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hsum : Summable fun n ↦
      ∫ p, ‖F n p‖ ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) := by
    refine (summable_dilog h0 h1).congr fun n ↦ ?_
    rw [← hFv n]
    refine integral_congr_ae ?_
    filter_upwards [hFn] with p ⟨(hu : 0 < p.1), (hv : 0 < p.2)⟩
    rw [Real.norm_of_nonneg]
    simp only [hF, hk]
    positivity
  rw [dilog, ← tsum_congr hFv, integral_tsum_of_summable_integral_norm hFi hsum]
  refine integral_congr_ae ?_
  filter_upwards [hFn] with p ⟨(hu : 0 < p.1), (hv : 0 < p.2)⟩
  obtain ⟨u, v⟩ := p
  dsimp only at hu hv ⊢
  set q : ℝ := u / (1 + u) * (v / (1 + v)) * t with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have ha : u / (1 + u) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hb : v / (1 + v) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (mul_le_of_le_one_right (by positivity) h1).trans_lt
      ((mul_le_of_le_one_right (by positivity) hb).trans_lt ha)
  have hterm (n : ℕ) : F n (u, v) = q * ((1 + u) * (1 + v) * (u * v))⁻¹ * q ^ n := by
    simp only [hF, hk, hq, mul_pow, div_pow]
    field_simp
    ring
  have hne : (1 + u) * (1 + v) - u * v * t ≠ 0 := by
    have : u * v * t ≤ u * v := mul_le_of_le_one_right (by positivity) h1
    nlinarith
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h1q : 1 - q = ((1 + u) * (1 + v) - u * v * t) / ((1 + u) * (1 + v)) := by
    rw [hq]
    field_simp
  rw [h1q, hq]
  field_simp
  ring

/-! ### The covariance of the logarithms of two positive random variables

`R` and `S` are positive random variables with square integrable logarithms, and
`E e^{-uR} = E e^{-uS} = (1 + u)⁻¹`. -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R S T : Ω → ℝ}

/-- `exp(-uT)` is integrable for a positive random variable `T`. -/
private theorem integrable_exp_neg_mul (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p) {u : ℝ}
    (hu : 0 < u) : Integrable (fun p ↦ Real.exp (-(u * T p))) P := by
  refine Integrable.of_bound (by fun_prop) 1 (hTp.mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- Frullani's integrand, composed with `T`, is integrable in both variables. -/
private theorem integrable_frul_comp (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
    (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P) :
    Integrable (fun q : Ω × ℝ ↦ frul (T q.1) q.2) (P.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable fun q : Ω × ℝ ↦ frul (T q.1) q.2 :=
    measurable_frul.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hTp.mono fun p hp ↦ integrableOn_frul hp, ?_⟩
  refine (hTL.integrable one_le_two).norm.congr (hTp.mono fun p hp ↦ ?_)
  exact (integral_abs_frul hp).symm

/-- `E log T = ∫₀^∞ (E (e^{-u} - e^{-uT})) / u du`. -/
private theorem integral_log_comp (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
    (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P) :
    ∫ p, Real.log (T p) ∂P = ∫ u in Ioi 0, ∫ p, frul (T p) u ∂P := by
  rw [integral_integral_swap (f := fun u p ↦ frul (T p) u)
    (integrable_frul_comp hT hTp hTL).swap]
  exact integral_congr_ae (hTp.mono fun p hp ↦ (integral_frul hp).symm)

/-- The expectation of Frullani's integrand when `E e^{-uT} = (1 + u)⁻¹`. -/
private theorem integral_frul_of_laplace (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p) {u : ℝ}
    (hu : 0 < u) (hL : ∫ p, Real.exp (-(u * T p)) ∂P = (1 + u)⁻¹) :
    ∫ p, frul (T p) u ∂P = (Real.exp (-u) - (1 + u)⁻¹) / u := by
  simp only [frul]
  rw [integral_div, integral_sub (integrable_const _) (integrable_exp_neg_mul hT hTp hu), hL,
    integral_const, probReal_univ, one_smul]

/-- The expectation of the product of two Frullani integrands: the product of the expectations
plus a term which involves the joint Laplace transform `L` of `R` and `S`. -/
private theorem integral_frul_mul_frul (hR : Measurable R) (hS : Measurable S)
    (hRp : ∀ᵐ p ∂P, 0 < R p) (hSp : ∀ᵐ p ∂P, 0 < S p) {u v L : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hRL : ∫ p, Real.exp (-(u * R p)) ∂P = (1 + u)⁻¹)
    (hSL : ∫ p, Real.exp (-(v * S p)) ∂P = (1 + v)⁻¹)
    (hL : ∫ p, Real.exp (-(u * R p)) * Real.exp (-(v * S p)) ∂P = L) :
    ∫ p, frul (R p) u * frul (S p) v ∂P =
      (Real.exp (-u) - (1 + u)⁻¹) / u * ((Real.exp (-v) - (1 + v)⁻¹) / v) +
        (L - (1 + u)⁻¹ * (1 + v)⁻¹) / (u * v) := by
  have i1 := (integrable_exp_neg_mul hS hSp hv).const_mul (Real.exp (-u))
  have i2 := (integrable_exp_neg_mul hR hRp hu).const_mul (Real.exp (-v))
  have i12 : Integrable (fun p ↦ Real.exp (-(u * R p)) * Real.exp (-(v * S p))) P := by
    refine (integrable_exp_neg_mul hS hSp hv).bdd_mul (c := 1) (by fun_prop)
      (hRp.mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hexpand (p : Ω) : frul (R p) u * frul (S p) v = (Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p)) - Real.exp (-v) * Real.exp (-(u * R p)) +
      Real.exp (-(u * R p)) * Real.exp (-(v * S p))) / (u * v) := by
    simp only [frul]
    field_simp
    ring
  have i0 : Integrable (fun _ : Ω ↦ Real.exp (-u) * Real.exp (-v)) P := integrable_const _
  have i01 : Integrable (fun p ↦ Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p))) P := i0.sub i1
  have i012 : Integrable (fun p ↦ Real.exp (-u) * Real.exp (-v) -
      Real.exp (-u) * Real.exp (-(v * S p)) - Real.exp (-v) * Real.exp (-(u * R p))) P :=
    i01.sub i2
  simp only [hexpand]
  rw [integral_div, integral_add i012 i12, integral_sub i01 i2, integral_sub i0 i1,
    integral_const, probReal_univ, one_smul]
  simp only [integral_const_mul]
  rw [hRL, hSL, hL]
  field_simp
  ring

/-- If moreover `E e^{-uR - vS} = ((1 + u)(1 + v) - uvt)⁻¹` with `0 ≤ t ≤ 1`, then
`Cov(log R, log S) = Li₂(t)`. -/
private theorem integral_log_mul_log_of_laplace (hR : Measurable R) (hS : Measurable S)
    (hRp : ∀ᵐ p ∂P, 0 < R p) (hSp : ∀ᵐ p ∂P, 0 < S p)
    (hRL : MemLp (fun p ↦ Real.log (R p)) 2 P) (hSL : MemLp (fun p ↦ Real.log (S p)) 2 P)
    (hRlap : ∀ u, 0 < u → ∫ p, Real.exp (-(u * R p)) ∂P = (1 + u)⁻¹)
    (hSlap : ∀ v, 0 < v → ∫ p, Real.exp (-(v * S p)) ∂P = (1 + v)⁻¹)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hpair : ∀ u v, 0 < u → 0 < v → ∫ p, Real.exp (-(u * R p)) * Real.exp (-(v * S p)) ∂P =
      ((1 + u) * (1 + v) - u * v * t)⁻¹) :
    ∫ p, Real.log (R p) * Real.log (S p) ∂P =
      (∫ p, Real.log (R p) ∂P) * (∫ p, Real.log (S p) ∂P) + dilog t := by
  set U : Measure ℝ := volume.restrict (Ioi 0) with hU
  set g : ℝ → ℝ := fun u ↦ (Real.exp (-u) - (1 + u)⁻¹) / u
  -- the marginal expectations
  have hE {T : Ω → ℝ} (hT : Measurable T) (hTp : ∀ᵐ p ∂P, 0 < T p)
      (hTL : MemLp (fun p ↦ Real.log (T p)) 2 P)
      (hlap : ∀ u, 0 < u → ∫ p, Real.exp (-(u * T p)) ∂P = (1 + u)⁻¹) :
      Integrable g U ∧ ∫ p, Real.log (T p) ∂P = ∫ u, g u ∂U := by
    have hg' : (fun u ↦ ∫ p, frul (T p) u ∂P) =ᵐ[U] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact integral_frul_of_laplace hT hTp hu (hlap u hu)
    exact ⟨(integrable_frul_comp hT hTp hTL).integral_prod_right.congr hg',
      (integral_log_comp hT hTp hTL).trans (integral_congr_ae hg')⟩
  obtain ⟨hgR, hER⟩ := hE hR hRp hRL hRlap
  obtain ⟨-, hES⟩ := hE hS hSp hSL hSlap
  have hgSR : ∫ u, g u ∂U = ∫ p, Real.log (R p) ∂P := hER.symm
  -- two variables
  set H : Ω → ℝ × ℝ → ℝ := fun p q ↦ frul (R p) q.1 * frul (S p) q.2 with hH
  have hHm : Measurable (Function.uncurry H) :=
    (measurable_frul.comp ((hR.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
    (measurable_frul.comp ((hS.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  have hHi : Integrable (Function.uncurry H) (P.prod (U.prod U)) := by
    rw [integrable_prod_iff hHm.aestronglyMeasurable]
    constructor
    · filter_upwards [hRp, hSp] with p h1 h2
      exact (integrableOn_frul h1).mul_prod (integrableOn_frul h2)
    · have h : Integrable (fun p ↦ |Real.log (R p)| * |Real.log (S p)|) P :=
        hRL.norm.integrable_mul hSL.norm
      refine h.congr ?_
      filter_upwards [hRp, hSp] with p h1 h2
      simp only [Function.uncurry, hH, norm_mul, Real.norm_eq_abs]
      rw [integral_prod_mul (fun u ↦ |frul (R p) u|) (fun v ↦ |frul (S p) v|),
        integral_abs_frul h1, integral_abs_frul h2]
  set c : ℝ × ℝ → ℝ := fun q ↦
    (((1 + q.1) * (1 + q.2) - q.1 * q.2 * t)⁻¹ - (1 + q.1)⁻¹ * (1 + q.2)⁻¹) /
      (q.1 * q.2)
  have hval : (fun q ↦ ∫ p, H p q ∂P) =ᵐ[U.prod U] fun q ↦ g q.1 * g q.2 + c q := by
    rw [hU, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      with q ⟨(hu : 0 < q.1), (hv : 0 < q.2)⟩
    exact integral_frul_mul_frul hR hS hRp hSp hu hv (hRlap _ hu) (hSlap _ hv) (hpair _ _ hu hv)
  have hHr : Integrable (fun q ↦ g q.1 * g q.2 + c q) (U.prod U) :=
    hHi.integral_prod_right.congr hval
  have hgg : Integrable (fun q : ℝ × ℝ ↦ g q.1 * g q.2) (U.prod U) := hgR.mul_prod hgR
  have hci : Integrable c (U.prod U) := by
    refine (hHr.sub hgg).congr (.of_forall fun q ↦ ?_)
    simp
  calc ∫ p, Real.log (R p) * Real.log (S p) ∂P = ∫ p, ∫ q, H p q ∂U.prod U ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hRp, hSp] with p h1 h2
        simp only [hH]
        rw [integral_prod_mul (fun u ↦ frul (R p) u) (fun v ↦ frul (S p) v), integral_frul h1,
          integral_frul h2]
    _ = ∫ q, ∫ p, H p q ∂P ∂U.prod U := integral_integral_swap hHi
    _ = (∫ u, g u ∂U) * (∫ u, g u ∂U) + ∫ q, c q ∂U.prod U := by
        rw [integral_congr_ae hval, integral_add hgg hci, integral_prod_mul g g]
    _ = _ := by
        rw [hgSR]
        nth_rewrite 2 [← hgSR]
        rw [← hES]
        congr 1
        exact integral_covKernel_frul t0 t1

end Laplace

/-- `E log|X|² log|Y|² = E log|X|² E log|Y|² + Li₂(|θ|²)`, in the model `X = x`,
`Y = conj θ x + (1 - |θ|²)^{1/2} ζ`. -/
private theorem integral_log_mul_log {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (hRm : MeasurePreserving (fun p : ℂ × ℂ ↦ p.1)
      (stdComplexGaussian.prod stdComplexGaussian) stdComplexGaussian)
    (hSm : MeasurePreserving
      (fun p : ℂ × ℂ ↦ conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2)
      (stdComplexGaussian.prod stdComplexGaussian) stdComplexGaussian) :
    ∫ p, Real.log (‖p.1‖ ^ 2) * Real.log (‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2)
        ∂stdComplexGaussian.prod stdComplexGaussian =
      (∫ p, Real.log (‖p.1‖ ^ 2) ∂stdComplexGaussian.prod stdComplexGaussian) *
          (∫ p, Real.log (‖conj θ * p.1 + (√(1 - ‖θ‖ ^ 2) : ℂ) * p.2‖ ^ 2)
            ∂stdComplexGaussian.prod stdComplexGaussian) +
        dilog (‖θ‖ ^ 2) := by
  have hsq (z : ℂ) : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  refine integral_log_mul_log_of_laplace (by fun_prop) (by fun_prop)
    ((hRm.quasiMeasurePreserving.ae ae_norm_pos).mono fun _ hp ↦ by positivity)
    ((hSm.quasiMeasurePreserving.ae ae_norm_pos).mono fun _ hp ↦ by positivity)
    ?_ ?_ (fun u hu ↦ ?_) (fun v hv ↦ ?_) (sq_nonneg _) (pow_le_one₀ (norm_nonneg θ) hθ)
    fun u v hu hv ↦ integral_exp_neg_pair hθ hu.le hv.le
  · simp only [hsq]
    exact ((memLp_log_norm_stdComplexGaussian 2 (by simp)).comp_measurePreserving hRm).const_mul 2
  · simp only [hsq]
    exact ((memLp_log_norm_stdComplexGaussian 2 (by simp)).comp_measurePreserving hSm).const_mul 2
  · have h := integral_exp_neg_pair hθ hu.le le_rfl
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, mul_zero, sub_zero] using h
  · have h := integral_exp_neg_pair hθ le_rfl hv.le
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero, sub_zero] using h

/-- The covariance matrix of a normalized Gaussian pair is positive semidefinite. -/
theorem posSemidef_two {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h0 : 0 ≤ 1 - ‖θ‖ ^ 2 := by
    nlinarith [norm_nonneg θ]
  have e : (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)] *
        !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)].conjTranspose := by
    have h1 : conj θ * θ + (√(1 - ‖θ‖ ^ 2) : ℂ) * (√(1 - ‖θ‖ ^ 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.conj_mul']
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- If `(ξ, η)` is proper complex Gaussian with unit variances and `E ξ η̄ = θ`, then
`Cov(log |ξ|, log |η|) = Li₂(|θ|²) / 4`. -/
theorem covariance_log_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Fin 2 → ℂ}
    {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    (hX : HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P) :
    covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      dilog (‖θ‖ ^ 2) / 4 := by
  have ht : ‖θ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg θ) hθ
  set s : ℝ := √(1 - ‖θ‖ ^ 2) with hs
  set L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; conj θ, (s : ℂ)] with hL
  have hLL : L * L.conjTranspose = !![1, θ; conj θ, 1] := by
    have h1 : conj θ * θ + (s : ℂ) * s = 1 := by
      rw [Complex.conj_mul', ← Complex.ofReal_mul, hs, Real.mul_self_sqrt (by linarith)]
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hL, Matrix.mul_apply, Fin.sum_univ_two, h1]
  have hpsd := posSemidef_two hθ
  set Q := stdComplexGaussian.prod stdComplexGaussian with hQ
  set T : ℂ × ℂ → Fin 2 → ℂ := fun p ↦ ![p.1, conj θ * p.1 + (s : ℂ) * p.2] with hT
  have hTm : Measurable T := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact (by fun_prop : Measurable fun p : ℂ × ℂ ↦ conj θ * p.1 + (s : ℂ) * p.2)
  have hTlaw : Q.map T = properComplexGaussianMeasure 0 !![1, θ; conj θ, 1] := by
    have h := map_mulVec_pi_properComplexGaussianScalar L
    rw [hLL, ← stdComplexGaussian_eq] at h
    rw [← h, hQ, ← (measurePreserving_finTwoArrow stdComplexGaussian).map_eq,
      Measure.map_map hTm (MeasurableEquiv.measurable _)]
    congr 1
    funext x i
    fin_cases i <;> simp [hT, hL, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      MeasurableEquiv.finTwoArrow]
  have hmarg (i : Fin 2) : MeasurePreserving (fun p ↦ T p i) Q stdComplexGaussian := by
    refine ⟨(measurable_pi_apply i).comp hTm, ?_⟩
    have h := map_comp_properComplexGaussianMeasure (0 : Fin 2 → ℂ) hpsd (fun _ : Unit ↦ i)
    have hsub : (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).submatrix
        (fun _ : Unit ↦ i) (fun _ : Unit ↦ i) = 1 := by
      ext a b
      fin_cases i <;> simp
    rw [hsub] at h
    rw [stdComplexGaussian_eq, properComplexGaussianScalar_def]
    have h0 : ((0 : Fin 2 → ℂ) ∘ fun _ : Unit ↦ i) = fun _ ↦ 0 := rfl
    rw [h0] at h
    rw [← h, ← hTlaw,
      Measure.map_map (by fun_prop) hTm, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hm (i : Fin 2) : Measurable fun x : Fin 2 → ℂ ↦ Real.log ‖x i‖ := by fun_prop
  have hXT : HasLaw X (Q.map T) P := hTlaw ▸ hX
  have hcov : covariance (fun ω ↦ Real.log ‖X ω 0‖) (fun ω ↦ Real.log ‖X ω 1‖) P =
      covariance (fun p ↦ Real.log ‖T p 0‖) (fun p ↦ Real.log ‖T p 1‖) Q := by
    have h := hXT.covariance_comp (hm 0).aemeasurable (hm 1).aemeasurable
    rw [covariance_map (hm 0).aestronglyMeasurable (hm 1).aestronglyMeasurable
      hTm.aemeasurable] at h
    exact h
  have hsq (z : ℂ) : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have hL2 (i : Fin 2) : MemLp (fun p ↦ Real.log ‖T p i‖) 2 Q :=
    (memLp_log_norm_stdComplexGaussian 2 (by simp)).comp_measurePreserving (hmarg i)
  have h := integral_log_mul_log hθ (hmarg 0) (hmarg 1)
  rw [← hs] at h
  simp only [hsq] at h
  have e4 (p : ℂ × ℂ) : 2 * Real.log ‖p.1‖ * (2 * Real.log ‖conj θ * p.1 + (s : ℂ) * p.2‖) =
      4 * (Real.log ‖p.1‖ * Real.log ‖conj θ * p.1 + (s : ℂ) * p.2‖) := by ring
  simp only [e4, integral_const_mul] at h
  rw [hcov, covariance_eq_sub (hL2 0) (hL2 1)]
  simp only [Pi.mul_apply, hT, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

end RandomZeros
