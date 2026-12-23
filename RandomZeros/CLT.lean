/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.CondExp
public import RandomZeros.CLT.Covariance
public import RandomZeros.CLT.Expansion
public import RandomZeros.CLT.Limit
public import RandomZeros.CLT.Decorrelation
public import RandomZeros.CLT.Smooth

/-!
# A central limit theorem for `∫ log |F| Θ dν`

A corrected form of Theorem 4.1 of the paper (M. Sodin and B. Tsirelson, *Random complex zeroes I*,
Theorem 2.2): the denominator of (4.1) must be `sup ∫ |Ξ| dν`; with `sup ∫ |Ξ|² dν`, as printed, the
theorem fails for the normalized functions `f / K^{1/2}` to which it is applied.  The proof is a
direct one, by a differential equation for the characteristic function.

## Implementation notes

The long proofs are in `RandomZeros/CLT/`: `Gaussian` (facts on proper complex Gaussian vectors,
measurability of the covariance), `Smooth` (the regularized logarithm as a function of `|x|²`),
`Covariance` (pairs of variables), `Decorrelation` (two almost independent pairs), `CondExp`,
`CharFun` and `Expansion` (the differential inequality), `Positivity` (the even powers of the
kernel) and `Limit`.

The proof: `log |w|` is split as `h w + r w + const` with `h` smooth and centred and the error `r`
with covariances at most `η |θ|`.  For `h`, the characteristic function `ψ` of the normalized
statistic satisfies `ψ' + x ψ = O(ε^{1/4})` (`abs_deriv_charFun_add_le`); the statistic of `r` is
small in `L²`.

SIMPLIFICATION, with respect to the written proofs:
* sums of independent Gaussian vectors and block diagonal covariances are treated by one lemma,
  `map_add_prod_gaussian`; no characteristic functions or real and imaginary parts are needed;
* in `abs_covariance_log_sub_smoothLog_le` both cases are bounded by `E r(ξ)²`;
* in `abs_covariance_le_sqrt` the independent copies are `D₁ X + D₂ Y`, with `X`, `Y` independent
  copies of the whole vector and `D₁`, `D₂` the two coordinate projections;
* in `integral_ae_eq_condExp` the integrals of both sides over a set of the σ-algebra are compared;
* `E Q = σ²` for the double integral `Q` follows from `Q = ∫ Θ(t) h(F t) (Z - Z^t) dν(t)`;
* the second derivative bound of `smoothLog` is explicit; no compactness is used.

NOTEBOOK: Theorem 4.1 of the paper is false as printed for the normalized functions to which it is
applied (see `blueprint/M07_CLT.md`); `tendstoInDistribution_integral_log` is the corrected form.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Laplacian Matrix

public section

namespace RandomZeros

universe v

/-- Regularization of `log |x|` at the scale `δ`: `½ log s` for `s = |x|² ≥ δ²` and its second
Taylor polynomial at `δ²` for `s < δ²`. -/
@[expose] noncomputable def smoothLog (δ : ℝ) (x : ℂ) : ℝ :=
  if δ ^ 2 ≤ ‖x‖ ^ 2 then Real.log ‖x‖
  else Real.log δ + (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 2) - (‖x‖ ^ 2 - δ ^ 2) ^ 2 / (4 * δ ^ 4)

/-- `smoothLog δ` is the function `logReg δ` of `|x|²`. -/
private lemma smoothLog_eq_logReg (δ : ℝ) : smoothLog δ = fun x ↦ logReg δ (‖x‖ ^ 2) := by
  funext x
  unfold smoothLog logReg
  split_ifs
  · rw [Real.log_pow]
    ring
  · rfl

/-- The regularized logarithm is of class `C²`. -/
theorem contDiff_smoothLog {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (smoothLog δ) := by
  rw [smoothLog_eq_logReg]
  exact (contDiff_logReg hδ).comp (contDiff_norm_sq ℝ)

/-- The first two derivatives of the regularized logarithm are bounded. -/
theorem exists_bound_smoothLog {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, ∀ x : ℂ,
    ‖fderiv ℝ (smoothLog δ) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 (smoothLog δ) x‖ ≤ M := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, ∀ x, T x = innerSL ℝ x :=
    ⟨innerSL ℝ, fun _ ↦ rfl⟩
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun x ↦ by rw [hT, innerSL_apply_norm]
  have hD : ∀ x : ℂ, HasFDerivAt (smoothLog δ) ((2 * logReg₁ δ (‖x‖ ^ 2)) • T x) x := fun x ↦ by
    rw [smoothLog_eq_logReg]
    rw [hT]
    refine ((hasDerivAt_logReg hδ _).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
    rw [two_smul, ← two_smul ℝ (innerSL ℝ x), smul_smul, mul_comm]
  have hfd : fderiv ℝ (smoothLog δ) = fun x ↦ (2 * logReg₁ δ (‖x‖ ^ 2)) • T x :=
    funext fun x ↦ (hD x).fderiv
  have hDD : ∀ x : ℂ, HasFDerivAt (fderiv ℝ (smoothLog δ))
      ((2 * logReg₁ δ (‖x‖ ^ 2)) • T +
        ((2 : ℝ) • logReg₂ δ (‖x‖ ^ 2) • (2 : ℕ) • T x).smulRight (T x)) x := by
    intro x
    rw [hfd]
    have h := ((hasDerivAt_logReg₁ hδ _).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
    rw [← show T x = innerSL ℝ x from hT x] at h
    exact (h.const_mul 2).smul T.hasFDerivAt
  refine ⟨max (2 / δ) (6 / δ ^ 2), fun x ↦ ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩⟩
  · rw [(hD x).fderiv, norm_smul, hTn, Real.norm_eq_abs]
    unfold logReg₁
    split_ifs with h
    · have hx : δ ≤ ‖x‖ := (sq_le_sq₀ hδ.le (norm_nonneg x)).1 h
      have hx0 : 0 < ‖x‖ := hδ.trans_le hx
      rw [abs_of_nonneg (by positivity)]
      calc 2 * ((‖x‖ ^ 2)⁻¹ / 2) * ‖x‖ = 1 / ‖x‖ := by field_simp
        _ ≤ 2 / δ := by gcongr; norm_num
    · have hx : ‖x‖ ≤ δ := by nlinarith [norm_nonneg x]
      have h0 : 0 ≤ 1 / (2 * δ ^ 2) - (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 4) := by
        have : (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 4) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have : 0 ≤ 1 / (2 * δ ^ 2) := by positivity
        linarith
      have h1 : 1 / (2 * δ ^ 2) - (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 4) ≤ 1 / δ ^ 2 := by
        have : -(1 / (2 * δ ^ 2)) ≤ (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 4) := by
          rw [le_div_iff₀ (by positivity)]
          have : -(1 / (2 * δ ^ 2)) * (2 * δ ^ 4) = -δ ^ 2 := by field_simp
          rw [this]
          nlinarith [sq_nonneg ‖x‖]
        have e : 1 / δ ^ 2 = 1 / (2 * δ ^ 2) + 1 / (2 * δ ^ 2) := by field_simp; ring
        linarith
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 2 * (1 / δ ^ 2) * δ := by gcongr
        _ = 2 / δ := by field_simp
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, (hDD x).fderiv]
    have key : |2 * logReg₁ δ (‖x‖ ^ 2)| + 4 * |logReg₂ δ (‖x‖ ^ 2)| * ‖x‖ ^ 2 ≤ 6 / δ ^ 2 := by
      unfold logReg₁ logReg₂
      split_ifs with h
      · have hs : 0 < ‖x‖ ^ 2 := hδ2.trans_le h
        rw [abs_of_nonneg (by positivity), neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have e : 2 * ((‖x‖ ^ 2)⁻¹ / 2) + 4 * (((‖x‖ ^ 2) ^ 2)⁻¹ / 2) * ‖x‖ ^ 2 =
            3 / ‖x‖ ^ 2 := by
          have : ‖x‖ ≠ 0 := by
            intro h0
            simp [h0] at hs
          field_simp
          ring
        rw [e]
        gcongr
        norm_num
      · have hlt : ‖x‖ ^ 2 ≤ δ ^ 2 := (not_le.1 h).le
        have h0 : 0 ≤ (δ ^ 2 - ‖x‖ ^ 2) / (2 * δ ^ 4) :=
          div_nonneg (by linarith) (by positivity)
        have h1 : (δ ^ 2 - ‖x‖ ^ 2) / (2 * δ ^ 4) ≤ 1 / (2 * δ ^ 2) := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 / (2 * δ ^ 2) * (2 * δ ^ 4) = δ ^ 2 := by field_simp
          rw [this]
          nlinarith [sq_nonneg ‖x‖]
        have e : 1 / (2 * δ ^ 2) - (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 4) =
            1 / (2 * δ ^ 2) + (δ ^ 2 - ‖x‖ ^ 2) / (2 * δ ^ 4) := by ring
        have : 0 ≤ 1 / (2 * δ ^ 2) := by positivity
        rw [e, abs_of_nonneg (by positivity), neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have h3 : 4 * (1 / (2 * δ ^ 4)) * ‖x‖ ^ 2 ≤ 2 / δ ^ 2 := by
          calc _ ≤ 4 * (1 / (2 * δ ^ 4)) * δ ^ 2 := by gcongr
            _ = 2 / δ ^ 2 := by field_simp; ring
        have e2 : 6 / δ ^ 2 = 8 * (1 / (2 * δ ^ 2)) + 2 / δ ^ 2 := by field_simp; ring
        linarith
    refine le_trans ?_ key
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [hTn, one_mul]
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, hTn,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      have : ‖(2 : ℕ) • T x‖ ≤ 2 * ‖x‖ := by
        refine norm_nsmul_le.trans_eq ?_
        rw [hTn]
        norm_num
      calc _ ≤ 2 * (|logReg₂ δ (‖x‖ ^ 2)| * (2 * ‖x‖)) * ‖x‖ := by gcongr
        _ = _ := by ring

/-- The error of the regularization. -/
private noncomputable def logErr (δ : ℝ) (x : ℂ) : ℝ := Real.log ‖x‖ - smoothLog δ x

/-- The regularized logarithm is measurable. -/
private lemma measurable_smoothLog {δ : ℝ} (hδ : 0 < δ) : Measurable (smoothLog δ) :=
  (contDiff_smoothLog hδ).continuous.measurable

/-- The error of the regularization is measurable. -/
private lemma measurable_logErr {δ : ℝ} (hδ : 0 < δ) : Measurable (logErr δ) :=
  (Real.measurable_log.comp measurable_norm).sub (measurable_smoothLog hδ)

/-- The error of the regularization vanishes outside the disc of radius `δ`. -/
private lemma logErr_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) {x : ℂ} (h : δ ≤ ‖x‖) : logErr δ x = 0 := by
  rw [logErr, smoothLog, ite_eq_left (pow_le_pow_left₀ hδ h 2), sub_self]

/-- The error of the regularization at a scale `δ ≤ 1` is at most `2 |log |x|| + 1`. -/
private lemma abs_logErr_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : ℂ} (hx : x ≠ 0) :
    |logErr δ x| ≤ 2 * |Real.log ‖x‖| + 1 := by
  rcases le_or_gt δ ‖x‖ with h | h
  · rw [logErr_eq_zero hδ.le h, abs_zero]
    positivity
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖x‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ h hx0.le two_ne_zero
  have : 0 < δ ^ 2 := by positivity
  have hlog : |Real.log δ| ≤ |Real.log ‖x‖| := by
    rw [abs_of_nonpos (Real.log_nonpos hδ.le hδ1),
      abs_of_nonpos (Real.log_nonpos hx0.le (h.le.trans hδ1))]
    exact neg_le_neg (Real.log_le_log hx0 h.le)
  have ha : |(‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * δ ^ 2 by positivity),
      div_le_iff₀ (by positivity), abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg ‖x‖]
  have hb : |(‖x‖ ^ 2 - δ ^ 2) ^ 2 / (4 * δ ^ 4)| ≤ 1 / 4 := by
    have e : (‖x‖ ^ 2 - δ ^ 2) ^ 2 / (4 * δ ^ 4) = ((‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 2)) ^ 2 := by
      field_simp
      ring
    rw [e, abs_pow]
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  rw [logErr, smoothLog, ite_eq_right (not_le.2 h2)]
  rw [abs_le] at ha hb ⊢
  have h3 := abs_le.1 hlog
  have h4 := le_abs_self (Real.log ‖x‖)
  have h5 := neg_abs_le (Real.log ‖x‖)
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, h3.1, h3.2]

/-- A standard complex Gaussian is almost surely not zero. -/
private lemma ae_ne_zero_stdComplexGaussian : ∀ᵐ x ∂stdComplexGaussian, x ≠ 0 := by
  rw [stdComplexGaussian_eq]
  exact ae_iff.2 (by simp)

/-- The error of the regularization is square integrable. -/
private lemma memLp_logErr {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    MemLp (logErr δ) 2 stdComplexGaussian := by
  have h := memLp_log_norm_stdComplexGaussian 2 (by simp)
  have h2 : MemLp (fun x : ℂ ↦ 2 * |Real.log ‖x‖| + 1) 2 stdComplexGaussian :=
    (h.norm.const_mul 2).add (memLp_const 1)
  refine h2.mono' (measurable_logErr hδ).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_stdComplexGaussian] with x hx
  rw [Real.norm_eq_abs]
  exact abs_logErr_le hδ hδ1 hx

/-- The second moment of the error tends to zero with the scale of the regularization. -/
private lemma tendsto_integral_sq_logErr :
    Tendsto (fun n : ℕ ↦ ∫ x, logErr (1 / (n + 1)) x ^ 2 ∂stdComplexGaussian) atTop (𝓝 0) := by
  have h := memLp_log_norm_stdComplexGaussian 2 (by simp)
  have h2 : MemLp (fun x : ℂ ↦ 2 * |Real.log ‖x‖| + 1) 2 stdComplexGaussian :=
    (h.norm.const_mul 2).add (memLp_const 1)
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  have hδ1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n ↦ by
    rw [div_le_one (by positivity)]
    simp
  have key : Tendsto (fun n : ℕ ↦ ∫ x, logErr (1 / (n + 1)) x ^ 2 ∂stdComplexGaussian) atTop
      (𝓝 (∫ _ : ℂ, (0 : ℝ) ∂stdComplexGaussian)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (2 * |Real.log ‖x‖| + 1) ^ 2)
      (fun n ↦ ((measurable_logErr (hδ n)).pow_const 2).aestronglyMeasurable)
      h2.integrable_sq (fun n ↦ ?_) ?_
    · filter_upwards [ae_ne_zero_stdComplexGaussian] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      gcongr
      exact abs_logErr_le (hδ n) (hδ1 n) hx
    · filter_upwards [ae_ne_zero_stdComplexGaussian] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
        (norm_pos_iff.2 hx)] with n hn
      rw [logErr_eq_zero (hδ n).le hn]
      ring
  simpa using key

/-- The error `r_δ = log |x| - smoothLog δ x` has small covariances, linearly in `|θ|`. -/
theorem abs_covariance_log_sub_smoothLog_le {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin 2 → ℂ) (θ : ℂ), ‖θ‖ ≤ 1 →
      HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P →
      |covariance (fun ω ↦ Real.log ‖X ω 0‖ - smoothLog δ (X ω 0))
        (fun ω ↦ Real.log ‖X ω 1‖ - smoothLog δ (X ω 1)) P| ≤ η * ‖θ‖ := by
  obtain ⟨n, hn⟩ := (tendsto_integral_sq_logErr.eventually_le_const
    (show (0 : ℝ) < η / 50 by positivity)).exists
  have hδ : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hδ1 : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    simp
  refine ⟨_, hδ, fun Ω _ P X θ hθ hX ↦ ?_⟩
  have hm : ∀ i : Fin 2, AEStronglyMeasurable (fun x : Fin 2 → ℂ ↦ logErr (1 / (n + 1)) (x i))
      (P.map X) := fun i ↦
    ((measurable_logErr hδ).comp (measurable_pi_apply i)).aestronglyMeasurable
  have h := covariance_map (hm 0) (hm 1) hX.aemeasurable
  change |covariance ((fun x : Fin 2 → ℂ ↦ logErr (1 / (n + 1)) (x 0)) ∘ X)
    ((fun x : Fin 2 → ℂ ↦ logErr (1 / (n + 1)) (x 1)) ∘ X) P| ≤ η * ‖θ‖
  rw [← h]
  refine (abs_covariance_le_of_support (measurable_logErr hδ) (memLp_logErr hδ hδ1)
    (fun x hx ↦ logErr_eq_zero hδ.le (hδ1.trans hx)) hθ hX.map_eq).trans ?_
  calc _ ≤ 50 * ‖θ‖ * (η / 50) := by gcongr
    _ = η * ‖θ‖ := by ring

section Limit

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] {Θ : T → ℝ}

/-- For a unimodular variable `E` and `Q` of mean `a`, `E[E Q]` differs from `a E[E]` by at most
the standard deviation of `Q`. -/
private lemma norm_integral_mul_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → ℂ} {Q : Ω → ℝ}
    (hEm : AEStronglyMeasurable E P) (hEn : ∀ ω, ‖E ω‖ = 1) (hQ : MemLp Q 2 P) {a : ℝ}
    (ha : ∫ ω, Q ω ∂P = a) :
    ‖(∫ ω, E ω * (Q ω : ℂ) ∂P) - (a : ℂ) * ∫ ω, E ω ∂P‖ ≤ √(variance Q P) := by
  have hQi : Integrable Q P := hQ.integrable one_le_two
  have hEQi : Integrable (fun ω ↦ E ω * (Q ω : ℂ)) P :=
    hQi.ofReal.bdd_mul (c := 1) hEm (ae_of_all _ fun ω ↦ (hEn ω).le)
  have i1 : Integrable (fun ω ↦ E ω * (a : ℂ)) P :=
    (integrable_const (a : ℂ)).bdd_mul (c := 1) hEm (ae_of_all _ fun ω ↦ (hEn ω).le)
  have e : (∫ ω, E ω * (Q ω : ℂ) ∂P) - (a : ℂ) * ∫ ω, E ω ∂P =
      ∫ ω, E ω * ((Q ω - a : ℝ) : ℂ) ∂P := by
    have : (a : ℂ) * ∫ ω, E ω ∂P = ∫ ω, E ω * (a : ℂ) ∂P := by
      rw [integral_mul_const, mul_comm]
    rw [this, ← integral_sub hEQi i1]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    push_cast
    ring
  have hQc : MemLp (fun ω ↦ Q ω - a) 2 P := hQ.sub (memLp_const _)
  have h1 : ‖(∫ ω, E ω * (Q ω : ℂ) ∂P) - (a : ℂ) * ∫ ω, E ω ∂P‖ ≤ ∫ ω, |Q ω - a| ∂P := by
    rw [e]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    simp only [norm_mul, hEn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∫ ω, |Q ω - a| ∂P) ^ 2 ≤ variance Q P := by
    have h3 : MemLp (fun ω ↦ |Q ω - a|) 2 P := hQc.abs
    have h4 := variance_nonneg (fun ω ↦ |Q ω - a|) P
    rw [variance_eq_sub h3] at h4
    simp only [Pi.pow_apply, sq_abs] at h4
    rw [variance_eq_integral hQi.aemeasurable, ha]
    linarith
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

/-- The characteristic function of `Z / σ` at `x` is `E[e^{i(x/σ)Z}]`. -/
private lemma charFun_map_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (σ x : ℝ) :
    charFun (P.map fun ω ↦ Z ω / σ) x = ∫ ω, Complex.exp ((x / σ * Z ω : ℝ) * I) ∂P := by
  rw [charFun_apply_real, integral_map (hZ.div_const σ).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  congr 1
  push_cast
  ring

/-- The derivative of the characteristic function of `Z / σ` at `x` is
`i σ⁻¹ E[Z e^{i(x/σ)Z}]`. -/
private lemma deriv_charFun_map_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (hZ1 : MemLp Z 1 P) (σ x : ℝ) :
    deriv (charFun (P.map fun ω ↦ Z ω / σ)) x =
      I * ((σ : ℂ)⁻¹ * ∫ ω, (Z ω : ℂ) * Complex.exp ((x / σ * Z ω : ℝ) * I) ∂P) := by
  have hY : Measurable fun ω ↦ Z ω / σ := hZ.div_const σ
  have hmem : MemLp id (1 : ℕ) (P.map fun ω ↦ Z ω / σ) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable]
    have h2 := hZ1.mul_const σ⁻¹
    simpa only [Nat.cast_one, Function.id_comp, div_eq_mul_inv] using h2
  have h := iteratedDeriv_charFun (t := x) hmem
  rw [iteratedDeriv_one, pow_one] at h
  rw [h, integral_map hY.aemeasurable (by fun_prop), ← integral_const_mul (σ : ℂ)⁻¹]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have e : (x : ℂ) * ((Z ω / σ : ℝ) : ℂ) * I = ((x / σ * Z ω : ℝ) : ℂ) * I := by
    push_cast
    ring
  simp only [pow_one, e]
  push_cast
  ring

/-- The final estimate of the differential inequality: with `q = ε^{1/4}` and `σ² ≥ c ε`, the two
error terms are of the order of `|x| q` and `x² q²`. -/
private lemma norm_charFun_ode_error_le {x σ c ε q K B : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hσ : 0 < σ) (hcε : c * ε ≤ σ ^ 2) (hq : 0 < q) (hq4 : q ^ 4 = ε) (hB : 0 ≤ B)
    {Er r : ℂ} (hEr : ‖Er‖ ≤ √K * q ^ 5) (hr : ‖r‖ ≤ B * (x / σ) ^ 2 * ε ^ 2) :
    ‖-((x / σ ^ 2 : ℝ) : ℂ) * Er - I * ((σ⁻¹ : ℝ) : ℂ) * r‖ ≤
      (√K / c + B / (c * √c) + 1) * (|x| * q + x ^ 2 * q ^ 2) := by
  have hn1 : ‖-((x / σ ^ 2 : ℝ) : ℂ) * Er‖ ≤ √K / c * (|x| * q) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg σ)]
    have h1 : |x| / σ ^ 2 ≤ |x| / (c * ε) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hcε
    refine (mul_le_mul h1 hEr (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← hq4]
    field_simp
  have hn2 : ‖I * ((σ⁻¹ : ℝ) : ℂ) * r‖ ≤ B / (c * √c) * (x ^ 2 * q ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hσ)]
    have h1 : √c * q ^ 2 ≤ σ := by
      have : (√c * q ^ 2) ^ 2 ≤ σ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc.le, ← pow_mul]
        simpa [hq4] using hcε
      exact (sq_le_sq₀ (by positivity) hσ.le).1 this
    have h2 : (x / σ) ^ 2 ≤ x ^ 2 / (c * ε) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hcε
    have h3 : σ⁻¹ ≤ (√c * q ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
    refine (mul_le_mul h3 (hr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hB) (sq_nonneg ε))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [← hq4]
    field_simp
  refine (norm_sub_le _ _).trans ((add_le_add hn1 hn2).trans ?_)
  have h1 : 0 ≤ |x| * q := by positivity
  have h2 : 0 ≤ x ^ 2 * q ^ 2 := by positivity
  have h3 : 0 ≤ √K / c := by positivity
  have h4 : 0 ≤ B / (c * √c) := by positivity
  nlinarith [mul_nonneg h3 h2, mul_nonneg h4 h1]

/-- The central limit theorem for a smooth function `h` in place of `log |x|`. -/
theorem abs_deriv_charFun_add_le {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M)
    (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (hΘ : Measurable Θ) (hΘM : ∀ t, |Θ t| ≤ M) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → T → ℂ) (Ξ : T → T → ℂ) (ε : ℝ),
      Measurable (Function.uncurry F) → (∀ t, Ξ t t = 1) →
      (∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
        (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P) →
      0 < ε → ε ≤ 1 → (∀ t, ∫⁻ s, ENNReal.ofReal ‖Ξ t s‖ ∂ν ≤ ENNReal.ofReal ε) →
      ∀ σ : ℝ, 0 < σ → σ ^ 2 = variance (fun ω ↦ ∫ t, h (F ω t) * Θ t ∂ν) P → c * ε ≤ σ ^ 2 →
      ∀ x : ℝ, ‖deriv (charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ)) x +
          x * charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ) x‖ ≤
        C * (|x| * ε ^ (1 / 4 : ℝ) + x ^ 2 * ε ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hdec⟩ := abs_covariance_le_sqrt.{v}
  set V := ν.real Set.univ
  set W := |M|
  set m₂ := ∫ w, ‖w‖ ^ 2 ∂stdComplexGaussian
  set m₃ := ∫ w, ‖w‖ ^ 3 ∂stdComplexGaussian
  set K := W ^ 8 * C₀ * (4 * V * √V) with hK
  set B := V * (3 * W ^ 6 * (m₂ + m₃)) with hB
  have hV0 : 0 ≤ V := measureReal_nonneg
  have : 0 ≤ m₂ := integral_nonneg fun _ ↦ by positivity
  have : 0 ≤ m₃ := integral_nonneg fun _ ↦ by positivity
  have hK0 : 0 ≤ K := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨√K / c + B / (c * √c) + 1, by positivity, ?_⟩
  intro Ω _ P F Ξ ε hF hΞ hlaw hε _ hsup σ hσ hσ2 hcε x
  have : IsProbabilityMeasure P := (hlaw 0 Fin.elim0).isProbabilityMeasure_iff.2 inferInstance
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hWM : W = M := abs_of_nonneg hM0
  have hΞm : Measurable (Function.uncurry Ξ) := measurable_covariance_of_hasLaw hF hΞ hlaw
  have H : FieldSetup ν Θ h M P F Ξ ε :=
    ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, hΞm, hε, hsup⟩
  set Z : Ω → ℝ := fieldIntegral ν Θ h F
  change σ ^ 2 = variance Z P at hσ2
  have hZm : Measurable Z := H.measurable_fieldIntegral
  have hZ2 : MemLp Z 2 P := H.memLp_fieldIntegral
  have hEZ : ∫ ω, Z ω ∂P = 0 := H.integral_fieldIntegral
  have hEZ2 : ∫ ω, Z ω ^ 2 ∂P = σ ^ 2 := by
    rw [hσ2, variance_eq_sub hZ2]
    simp only [Pi.pow_apply, hEZ]
    ring
  set E : Ω → ℂ := fun ω ↦ Complex.exp ((x / σ * Z ω : ℝ) * I)
  have hEm : Measurable E := by fun_prop
  have hEn : ∀ ω, ‖E ω‖ = 1 := fun ω ↦ norm_exp_ofReal_mul_I _
  set φ : ℂ := ∫ ω, E ω ∂P
  set Q : Ω → ℝ := fieldDouble ν Θ h F Ξ
  obtain ⟨hQ2, hQvar⟩ := variance_double_integral_le (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ
    hlaw hΞm hε.le H.integral_norm_cov_le hC₀.le (fun X S hS hS1 hX ↦ hdec Ω P X S hS hS1 hX)
  change MemLp Q 2 P at hQ2
  change variance Q P ≤ _ at hQvar
  have hEQ : ∫ ω, Q ω ∂P = σ ^ 2 := H.fieldDouble_spec.2.2.trans hEZ2
  obtain ⟨r, hrb', hmain'⟩ := H.integral_fieldIntegral_mul_exp (x / σ)
  have hrb : ‖r‖ ≤ B * (x / σ) ^ 2 * ε ^ 2 := by
    rw [hB, hWM]
    exact hrb'
  have hmain : ∫ ω, (Z ω : ℂ) * E ω ∂P =
      ((x / σ : ℝ) : ℂ) * I * (∫ ω, E ω * (Q ω : ℂ) ∂P) - r := hmain'
  set Er : ℂ := (∫ ω, E ω * (Q ω : ℂ) ∂P) - (σ : ℂ) ^ 2 * φ with hEr
  set q : ℝ := ε ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hε _
  have hq4 : q ^ 4 = ε := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hq2 : ε ^ (1 / 2 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hEb : ‖Er‖ ≤ √K * q ^ 5 := by
    have h1 := norm_integral_mul_sub_le_sqrt_variance hEm.aestronglyMeasurable hEn hQ2 hEQ
    rw [Complex.ofReal_pow] at h1
    refine h1.trans (Real.sqrt_le_iff.2 ⟨by positivity, hQvar.trans_eq ?_⟩)
    have e1 : √(V * ε) = √V * q ^ 2 := by
      rw [Real.sqrt_mul hV0, ← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [e1, mul_pow, Real.sq_sqrt hK0, hK, hWM, ← hq4]
    ring
  -- conclusion
  have hcf : charFun (P.map fun ω ↦ Z ω / σ) x = φ := charFun_map_div hZm σ x
  have hder : deriv (charFun (P.map fun ω ↦ Z ω / σ)) x =
      I * ((σ : ℂ)⁻¹ * ∫ ω, (Z ω : ℂ) * E ω ∂P) :=
    deriv_charFun_map_div hZm (hZ2.mono_exponent one_le_two) σ x
  change ‖deriv (charFun (P.map fun ω ↦ Z ω / σ)) x +
      x * charFun (P.map fun ω ↦ Z ω / σ) x‖ ≤ _
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have htot : deriv (charFun (P.map fun ω ↦ Z ω / σ)) x +
      x * charFun (P.map fun ω ↦ Z ω / σ) x =
      -((x / σ ^ 2 : ℝ) : ℂ) * Er - I * ((σ⁻¹ : ℝ) : ℂ) * r := by
    have e : (∫ ω, E ω * (Q ω : ℂ) ∂P) = Er + (σ : ℂ) ^ 2 * φ := by
      rw [hEr]
      ring
    rw [hder, hcf, hmain, e]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [htot, hq2]
  exact norm_charFun_ode_error_le hc hε hσ hcε hq0 hq4 hB0 hEb hrb

/-- A centred regularization `h` of `log |x|` whose error `r` has small covariances. -/
private lemma exists_regularization {η : ℝ} (hη : 0 < η) (M₀ : ℝ) :
    ∃ (h r : ℂ → ℝ) (M₁ cδ : ℝ), ContDiff ℝ 2 h ∧
      (∀ x, ‖fderiv ℝ h x‖ ≤ M₁ ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M₁) ∧ M₀ ≤ M₁ ∧
      ∫ x, h x ∂stdComplexGaussian = 0 ∧ MemLp h 2 stdComplexGaussian ∧ Measurable r ∧
      MemLp r 2 stdComplexGaussian ∧ (∀ w, Real.log ‖w‖ = h w + r w + cδ) ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin 2 → ℂ) (θ : ℂ), ‖θ‖ ≤ 1 →
        HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P →
        |covariance (fun ω ↦ r (X ω 0)) (fun ω ↦ r (X ω 1)) P| ≤ η * ‖θ‖ := by
  obtain ⟨δ, hδ, hcovδ⟩ := abs_covariance_log_sub_smoothLog_le.{v} hη
  obtain ⟨Mh, hMh⟩ := exists_bound_smoothLog hδ
  set cδ := ∫ w, smoothLog δ w ∂stdComplexGaussian with hcδ
  set h : ℂ → ℝ := fun w ↦ smoothLog δ w - cδ with hh
  set r : ℂ → ℝ := fun w ↦ Real.log ‖w‖ - smoothLog δ w with hr
  set M₁ := max Mh M₀
  have hhd : ContDiff ℝ 2 h := (contDiff_smoothLog hδ).sub contDiff_const
  have hfd : fderiv ℝ h = fderiv ℝ (smoothLog δ) := funext fun w ↦ by
    rw [hh]
    exact fderiv_sub_const _
  have hhM : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁ ∧ ‖iteratedFDeriv ℝ 2 h w‖ ≤ M₁ := by
    intro w
    have e2 : ‖iteratedFDeriv ℝ 2 h w‖ = ‖iteratedFDeriv ℝ 2 (smoothLog δ) w‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), hfd, norm_iteratedFDeriv_fderiv]
    rw [hfd, e2]
    exact ⟨(hMh w).1.trans (le_max_left _ _), (hMh w).2.trans (le_max_left _ _)⟩
  have hsm : Measurable (smoothLog δ) := (contDiff_smoothLog hδ).continuous.measurable
  have hrm : Measurable r := (Real.measurable_log.comp measurable_norm).sub hsm
  have hL := memLp_log_norm_stdComplexGaussian 2 (by simp)
  have hsmL : MemLp (smoothLog δ) 2 stdComplexGaussian :=
    memLp_stdComplexGaussian_of_bound (contDiff_smoothLog hδ) hMh
  have hhL : MemLp h 2 stdComplexGaussian := hsmL.sub (memLp_const _)
  have hrL : MemLp r 2 stdComplexGaussian := hL.sub hsmL
  have hh0 : ∫ w, h w ∂stdComplexGaussian = 0 := by
    rw [hh, integral_sub (hsmL.integrable one_le_two) (integrable_const _)]
    simp [hcδ]
  refine ⟨h, r, M₁, cδ, hhd, hhM, le_max_right _ _, hh0, hhL, hrm, hrL, fun w ↦ ?_,
    fun Ω _ P X θ hθ hX ↦ hcovδ Ω P X θ hθ hX⟩
  simp only [hh, hr]
  ring

/-- A small enough bound `η` on the covariances of the error of the regularization makes the
relative error `β = √(4 A η / c)` as small as needed. -/
private lemma exists_small_error {A c e : ℝ} (x : ℝ) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ √(4 * A * η / c) ≤ 1 / 2 ∧ |x| * (2 * √(4 * A * η / c)) < e / 2 := by
  have h0 : Tendsto (fun η : ℝ ↦ √(4 * A * η / c)) (𝓝 0) (𝓝 0) := by
    have hco : Continuous fun η : ℝ ↦ √(4 * A * η / c) := by fun_prop
    simpa using hco.tendsto 0
  have h1 : Tendsto (fun η : ℝ ↦ |x| * (2 * √(4 * A * η / c))) (𝓝 0) (𝓝 0) := by
    simpa using (h0.const_mul 2).const_mul |x|
  have h2 := (h0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (h1.eventually_lt_const (half_pos he))
  obtain ⟨η, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨η, h4, h3.1, h3.2⟩

/-- A measurable square integrable `W` whose normalization `W / τ` satisfies the differential
inequality has a characteristic function close to the Gaussian one. -/
private lemma norm_charFun_div_sub_le_of_ode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hWm : Measurable W) (hW : MemLp W 2 P)
    {τ C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hode : ∀ x : ℝ, ‖deriv (charFun (P.map fun ω ↦ W ω / τ)) x +
        x * charFun (P.map fun ω ↦ W ω / τ) x‖ ≤ C * (|x| * a + x ^ 2 * b)) (x : ℝ) :
    ‖charFun (P.map fun ω ↦ W ω / τ) x - Complex.exp (-(x : ℂ) ^ 2 / 2)‖ ≤
      C * (|x| * a + x ^ 2 * b) * |x| := by
  have hmem : MemLp id 1 (P.map fun ω ↦ W ω / τ) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (hWm.div_const τ).aemeasurable]
    have h1 : MemLp W 1 P := hW.mono_exponent one_le_two
    simpa only [Function.id_comp, div_eq_mul_inv] using h1.mul_const τ⁻¹
  exact norm_sub_exp_neg_sq_le
    ((contDiff_charFun (n := 1) (by simpa using hmem)).differentiable one_ne_zero)
    (by simp [Measure.real, Measure.map_apply (hWm.div_const τ) MeasurableSet.univ])
    hC ha hb hode x

/-- If `log |w| = h w + r w + c`, the `L²` distance between the centred statistic of `log |x|`
and the statistic of the centred function `h` is the variance of the statistic of `r`. -/
private lemma integral_sq_statistic_log_sub (hΘ : Measurable Θ) {M cδ : ℝ}
    (hΘM : ∀ t, |Θ t| ≤ M) {h r : ℂ → ℝ} (hhm : Measurable h)
    (hhL : MemLp h 2 stdComplexGaussian) (hrm : Measurable r)
    (hrL : MemLp r 2 stdComplexGaussian) (hdecomp : ∀ w, Real.log ‖w‖ = h w + r w + cδ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → T → ℂ}
    {Ξ : T → T → ℂ} (hF : Measurable (Function.uncurry F)) (hΞ : ∀ t, Ξ t t = 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)
    (hEh : ∫ ω, (∫ t, h (F ω t) * Θ t ∂ν) ∂P = 0) :
    ∫ ω, (((∫ t, Real.log ‖F ω t‖ * Θ t ∂ν) - ∫ ω', (∫ t, Real.log ‖F ω' t‖ * Θ t ∂ν) ∂P) -
          ∫ t, h (F ω t) * Θ t ∂ν) ^ 2 ∂P =
      variance (fun ω ↦ ∫ t, r (F ω t) * Θ t ∂ν) P := by
  have hR2 := (variance_statistic (ν := ν) (P := P) hΘ hΘM hF hΞ hlaw hrm hrL).1
  rw [variance_eq_integral hR2.aemeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_statistic_sub (ν := ν) hΘ hΘM hF hΞ hlaw (q := fun w ↦ Real.log ‖w‖)
    hdecomp hhm hhL hrm hrL hEh] with ω hω
  rw [hω]

/-- The estimate for one Gaussian family: if `log |w| = h w + r w + c_δ` with `h` smooth and
centred and `r` with covariances at most `η |θ|`, the characteristic function of the normalized
`∫ log |F| Θ dν` is close to the Gaussian one, given the differential inequality for `h`. -/
private lemma norm_charFun_statistic_log_sub_le (hΘ : Measurable Θ) {M₀ M₁ cδ η c ε C : ℝ}
    (hΘM : ∀ t, |Θ t| ≤ M₀) (hM01 : M₀ ≤ M₁) (hη : 0 ≤ η) (hc : 0 < c) (hε : 0 < ε) (hC : 0 ≤ C)
    {h r : ℂ → ℝ} (hhd : ContDiff ℝ 2 h)
    (hhM : ∀ x, ‖fderiv ℝ h x‖ ≤ M₁ ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M₁)
    (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (hhL : MemLp h 2 stdComplexGaussian)
    (hrm : Measurable r) (hrL : MemLp r 2 stdComplexGaussian)
    (hdecomp : ∀ w, Real.log ‖w‖ = h w + r w + cδ) {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → T → ℂ} {Ξ : T → T → ℂ}
    (hF : Measurable (Function.uncurry F)) (hΞ : ∀ t, Ξ t t = 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)
    (hsup : ∀ t, ∫⁻ s, ENNReal.ofReal ‖Ξ t s‖ ∂ν ≤ ENNReal.ofReal ε)
    (hpair : ∀ (X : Ω → Fin 2 → ℂ) (θ : ℂ), ‖θ‖ ≤ 1 →
      HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P →
      |covariance (fun ω ↦ r (X ω 0)) (fun ω ↦ r (X ω 1)) P| ≤ η * ‖θ‖)
    (hode : ∀ σ : ℝ, 0 < σ → σ ^ 2 = variance (fun ω ↦ ∫ t, h (F ω t) * Θ t ∂ν) P →
      c / 16 * ε ≤ σ ^ 2 → ∀ x : ℝ,
      ‖deriv (charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ)) x +
          x * charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ) x‖ ≤
        C * (|x| * ε ^ (1 / 4 : ℝ) + x ^ 2 * ε ^ (1 / 2 : ℝ)))
    (hlow : c * ε ≤ ∫ t, ∫ s, ‖Ξ t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν)
    (hβ : √(4 * (M₀ ^ 2 * ν.real Set.univ) * η / c) ≤ 1 / 2) (x : ℝ) :
    ‖charFun (P.map fun ω ↦
        ((∫ t, Real.log ‖F ω t‖ * Θ t ∂ν) - ∫ ω', (∫ t, Real.log ‖F ω' t‖ * Θ t ∂ν) ∂P) /
          √(variance (fun ω' ↦ ∫ t, Real.log ‖F ω' t‖ * Θ t ∂ν) P)) x -
        Complex.exp (-(x : ℂ) ^ 2 / 2)‖ ≤
      |x| * (2 * √(4 * (M₀ ^ 2 * ν.real Set.univ) * η / c)) +
        C * (|x| * ε ^ (1 / 4 : ℝ) + x ^ 2 * ε ^ (1 / 2 : ℝ)) * |x| := by
  set A := M₀ ^ 2 * ν.real Set.univ
  have : 0 ≤ A := by positivity
  set β := √(4 * A * η / c) with hβdef
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hhm : Measurable h := hhd.continuous.measurable
  have hL := memLp_log_norm_stdComplexGaussian 2 (by simp)
  -- the variables
  set Z : Ω → ℝ := fun ω ↦ ∫ t, Real.log ‖F ω t‖ * Θ t ∂ν
  set Zh : Ω → ℝ := fun ω ↦ ∫ t, h (F ω t) * Θ t ∂ν
  set R : Ω → ℝ := fun ω ↦ ∫ t, r (F ω t) * Θ t ∂ν
  have hmeas : ∀ q : ℂ → ℝ, Measurable q →
      Measurable fun ω ↦ ∫ t, q (F ω t) * Θ t ∂ν := fun q hq ↦ by
    have : Measurable (Function.uncurry fun ω t ↦ q (F ω t) * Θ t) :=
      (hq.comp hF).mul (hΘ.comp measurable_snd)
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hZm : Measurable Z := hmeas _ (Real.measurable_log.comp measurable_norm)
  have hZhm : Measurable Zh := hmeas _ hhm
  have hstat := fun (q : ℂ → ℝ) (hqm : Measurable q) (hq : MemLp q 2 stdComplexGaussian) ↦
    variance_statistic (ν := ν) (P := P) hΘ hΘM hF hΞ hlaw hqm hq
  have hZ2 : MemLp Z 2 P := (hstat _ (Real.measurable_log.comp measurable_norm) hL).1
  have hZh2 : MemLp Zh 2 P := (hstat h hhm hhL).1
  set σ := √(variance Z P)
  have hlowZ : c * ε / 4 ≤ variance Z P :=
    (div_le_div_of_nonneg_right hlow (by norm_num)).trans
      (le_variance_log (ν := ν) hΘ hΘM hF hΞ hlaw)
  have hVpos : 0 < variance Z P := lt_of_lt_of_le (by positivity) hlowZ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hVpos
  have hσsq : σ ^ 2 = variance Z P := Real.sq_sqrt hVpos.le
  have hΞm : Measurable (Function.uncurry Ξ) := measurable_covariance_of_hasLaw hF hΞ hlaw
  have hRvar : variance R P ≤ A * η * ε :=
    variance_statistic_le (ν := ν) hΘ hΘM hF hΞ hlaw hrm hrL hη hpair hε.le hsup
  -- the decomposition `Z - E Z = Z_h + (R - E R)`
  set Y : Ω → ℝ := fun ω ↦ Z ω - ∫ ω', Z ω' ∂P
  have hY2 : MemLp Y 2 P := hZ2.sub (memLp_const _)
  have hEZh : ∫ ω, Zh ω ∂P = 0 := by
    have H : FieldSetup ν Θ h M₁ P F Ξ ε :=
      ⟨hhd, hhM, hh0, hΘ, fun t ↦ (hΘM t).trans hM01, hF, hΞ, hlaw, hΞm, hε, hsup⟩
    exact H.integral_fieldIntegral
  have hY2v : ∫ ω, Y ω ^ 2 ∂P = σ ^ 2 := by
    rw [hσsq, variance_eq_integral hZm.aemeasurable]
  set τ := √(∫ ω, Zh ω ^ 2 ∂P)
  have hτsq : ∫ ω, Zh ω ^ 2 ∂P = τ ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hd : ∫ ω, (Y ω - Zh ω) ^ 2 ∂P ≤ (β * σ) ^ 2 := by
    have e1 : ∫ ω, (Y ω - Zh ω) ^ 2 ∂P = variance R P :=
      integral_sq_statistic_log_sub (ν := ν) hΘ hΘM hhm hhL hrm hrL hdecomp hF hΞ hlaw hEZh
    have e2 : (β * σ) ^ 2 = 4 * A * η / c * variance Z P := by
      rw [mul_pow, hσsq, hβdef, Real.sq_sqrt (by positivity)]
    rw [e1, e2]
    refine hRvar.trans ?_
    have h1 : A * η * ε = 4 * A * η / c * (c * ε / 4) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hlowZ (by positivity)
  have hτ2 : σ / 2 ≤ τ := half_le_of_integral_sq_sub_le hY2 hZh2 hσ0 (Real.sqrt_nonneg _) hY2v
    hτsq hd hβ0 hβ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ2
  have hcomp := norm_charFun_normalized_sub_le (P := P) (Y := Y) (W := Zh)
    (hZm.sub measurable_const) hZhm hY2 hZh2 hσ0 hτ0 hY2v hτsq hd hβ0 x
  -- the differential equation
  have hτvar : τ ^ 2 = variance Zh P := by
    rw [← hτsq, variance_of_integral_eq_zero hZhm.aemeasurable hEZh]
  have hτlow : c / 16 * ε ≤ τ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hτ2 2
    rw [div_pow, hσsq] at h1
    linarith
  have hode' := norm_charFun_div_sub_le_of_ode hZhm hZh2 hC
    (Real.rpow_nonneg hε.le (1 / 4)) (Real.rpow_nonneg hε.le (1 / 2)) (hode τ hτ0 hτvar hτlow) x
  change ‖charFun (P.map fun ω ↦ Y ω / σ) x - _‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (charFun (P.map fun ω ↦ Zh ω / τ) x) _).trans
    (add_le_add hcomp hode')

/-- Pointwise convergence of the characteristic functions, for sequences. -/
private theorem tendsto_charFun_integral_log (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M)
    {Ω : ℕ → Type v} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Ω i → T → ℂ}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) {Ξ : ℕ → T → T → ℂ} (hΞ : ∀ i t, Ξ i t t = 1)
    (hlaw : ∀ i (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F i ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ i (t j) (t k))) (P i))
    {ε : ℕ → ℝ} (hε0 : ∀ i, 0 < ε i) (hε : Tendsto ε atTop (𝓝 0))
    (hsup : ∀ i t, ∫⁻ s, ENNReal.ofReal ‖Ξ i t s‖ ∂ν ≤ ENNReal.ofReal (ε i)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ i in atTop, c * ε i ≤ ∫ t, ∫ s, ‖Ξ i t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν) (x : ℝ) :
    Tendsto (fun i ↦ charFun ((P i).map fun ω ↦
        ((∫ t, Real.log ‖F i ω t‖ * Θ t ∂ν) -
            ∫ ω', (∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) ∂P i) /
          √(variance (fun ω' ↦ ∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) (P i))) x)
      atTop (𝓝 (Complex.exp (-(x : ℂ) ^ 2 / 2))) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set M₀ := |M|
  have hΘM₀ : ∀ t, |Θ t| ≤ M₀ := fun t ↦ (hΘM t).trans (le_abs_self _)
  -- the choice of the regularization
  obtain ⟨η, hη, hηA, hηx⟩ :=
    exists_small_error (A := M₀ ^ 2 * ν.real Set.univ) (c := c) x he
  obtain ⟨h, r, M₁, cδ, hhd, hhM, hM01, hh0, hhL, hrm, hrL, hdecomp, hpair⟩ :=
    exists_regularization.{v} hη M₀
  obtain ⟨C, hC, hode⟩ := abs_deriv_charFun_add_le.{v} (ν := ν) hhd hhM hh0 hΘ
    (fun t ↦ (hΘM₀ t).trans hM01) (c := c / 16) (by positivity)
  have hsmall : ∀ᶠ i in atTop,
      C * (|x| * ε i ^ (1 / 4 : ℝ) + x ^ 2 * ε i ^ (1 / 2 : ℝ)) * |x| < e / 2 := by
    have h1 : Tendsto (fun i ↦ C * (|x| * ε i ^ (1 / 4 : ℝ) + x ^ 2 * ε i ^ (1 / 2 : ℝ)) * |x|)
        atTop (𝓝 (C * (|x| * 0 ^ (1 / 4 : ℝ) + x ^ 2 * 0 ^ (1 / 2 : ℝ)) * |x|)) :=
      (((hε.rpow_const (Or.inr (by norm_num))).const_mul _ |>.add
        ((hε.rpow_const (Or.inr (by norm_num))).const_mul _)).const_mul _).mul_const _
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)] at h1
    simp only [mul_zero, add_zero, zero_mul] at h1
    exact h1.eventually_lt_const (half_pos he)
  filter_upwards [hsmall, hlow, hε.eventually_le_const zero_lt_one] with i hi1 hi2 hi3
  rw [dist_eq_norm]
  have key := norm_charFun_statistic_log_sub_le (ν := ν) hΘ hΘM₀ hM01 hη.le hc (hε0 i) hC.le
    hhd hhM hh0 hhL hrm hrL hdecomp (hF i) (hΞ i) (hlaw i) (hsup i) (hpair (Ω i) (P i))
    (hode (Ω i) (P i) (F i) (Ξ i) (ε i) (hF i) (hΞ i) (hlaw i) (hε0 i) hi3 (hsup i)) hi2 hηA x
  exact key.trans_lt (by linarith)

/-- **Theorem 4.1**, corrected. -/
theorem tendstoInDistribution_integral_log (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M)
    {ι : Type*} {l : Filter ι} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Ω i → T → ℂ}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) {Ξ : ι → T → T → ℂ} (hΞ : ∀ i t, Ξ i t t = 1)
    (hlaw : ∀ i (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F i ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ i (t j) (t k))) (P i))
    {ε : ι → ℝ} (hε0 : ∀ i, 0 < ε i) (hε : Tendsto ε l (𝓝 0))
    (hsup : ∀ i t, ∫⁻ s, ENNReal.ofReal ‖Ξ i t s‖ ∂ν ≤ ENNReal.ofReal (ε i)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ i in l, c * ε i ≤ ∫ t, ∫ s, ‖Ξ i t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν) :
    TendstoInDistribution
      (fun i ω ↦ ((∫ t, Real.log ‖F i ω t‖ * Θ t ∂ν) -
          ∫ ω', (∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) ∂P i) /
        √(variance (fun ω' ↦ ∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) (P i)))
      l id P (gaussianReal 0 1) := by
  set Y : ∀ i, Ω i → ℝ := fun i ω ↦ ((∫ t, Real.log ‖F i ω t‖ * Θ t ∂ν) -
      ∫ ω', (∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) ∂P i) /
    √(variance (fun ω' ↦ ∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) (P i))
  have hYm : ∀ i, AEMeasurable (Y i) (P i) := fun i ↦ by
    have h1 : Measurable (Function.uncurry fun ω t ↦ Real.log ‖F i ω t‖ * Θ t) :=
      (Real.measurable_log.comp (measurable_norm.comp (hF i))).mul (hΘ.comp measurable_snd)
    have h2 : Measurable fun ω ↦ ∫ t, Real.log ‖F i ω t‖ * Θ t ∂ν :=
      h1.stronglyMeasurable.integral_prod_right'.measurable
    exact ((h2.sub_const _).div_const _).aemeasurable
  refine ⟨hYm, aemeasurable_id, ?_⟩
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  have hex : ∀ n : ℕ, ∃ i, (ε i < 1 / (n + 1) ∧
      c * ε i ≤ ∫ t, ∫ s, ‖Ξ i t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν) ∧
      (⟨(P i).map (Y i), inferInstance⟩ : ProbabilityMeasure ℝ) ∉ U := by
    intro n
    have h1 : ∀ᶠ i in l, ε i < 1 / (n + 1) := hε.eventually_lt_const (by positivity)
    obtain ⟨i, hi, hi'⟩ := (hfreq.and_eventually (h1.and hlow)).exists
    exact ⟨i, hi', hi⟩
  choose j hj hjU using hex
  have hεj : Tendsto (fun n ↦ ε (j n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε0 _).le) (fun n ↦ (hj n).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : TendstoInDistribution (fun n ↦ Y (j n)) atTop id (fun n ↦ P (j n))
      (gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ hYm (j n)) aemeasurable_id
      fun x ↦ ?_
    have h := tendsto_charFun_integral_log (ν := ν) hΘ hΘM (Ω := fun n ↦ Ω (j n))
      (P := fun n ↦ P (j n)) (F := fun n ↦ F (j n)) (fun n ↦ hF (j n)) (Ξ := fun n ↦ Ξ (j n))
      (fun n ↦ hΞ (j n)) (fun n ↦ hlaw (j n)) (ε := fun n ↦ ε (j n)) (fun n ↦ hε0 (j n)) hεj
      (fun n ↦ hsup (j n)) hc (Eventually.of_forall fun n ↦ (hj n).2) x
    have e : charFun ((gaussianReal 0 1).map id) x = Complex.exp (-(x : ℂ) ^ 2 / 2) := by
      rw [Measure.map_id, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [e]
    exact h
  obtain ⟨n, hn⟩ := (hseq.tendsto.eventually_mem hU).exists
  exact hjU n hn

end Limit

end RandomZeros
