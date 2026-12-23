/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.MeasureTheory.Integral.NormRpow
public import WeightedFock.AverageDeriv

/-!
# The averages of `|x|^ε` over discs of radius one

`avgPow ε x` is the mean of `|x - u|^ε` over `|u| < 1`.  The function `ψ` of Section 3 of
J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009), 890–910, is `ψ(w) = avgPow ε ((w - ζ) / ρ(ζ))`.

We prove that `avgPow ε` is `C²` for `ε > 0`, that `∂∂̄ avgPow ε = (ε²/4) avgPow (ε - 2)` and
`|∂ avgPow ε|² ≤ (ε²/4) avgPow (2ε - 2)`, the bounds for `avgPow (s - 2)` used in Lemma 3.2, and
`|x|^ε ≤ avgPow ε x ≤ |x|^ε + 1` (Lemma 3.6).  The powers are regularized to `(|y|² + a)^{ε/2}`,
and the derivatives of the average are computed with `WeightedFock.AverageDeriv`.

## Implementation notes

The approximations of `|y|^ε` and of its derivatives are one family with a parameter `a ≥ 0`,
`t = |y|² + a`, where `a = 0` is the limit; they are taken with `a = 1 / (n + 1)`.  One domination
`t^p ≤ |y|^{2p} + (R² + 1)^p` serves all `ε > 0`, without cases `ε ≤ 2` and `ε > 2`.

NOTEBOOK: the paper uses `ψ ∈ C²` without proof, and proves the upper bound of Lemma 3.6 with
Green's formula and a lemma of [MMO03]; the subadditivity of `t ↦ t^ε` is enough.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The area of a disc of radius one. -/
private theorem volume_real_ball_one (z : ℂ) : volume.real (ball z 1) = Real.pi := by
  simp [measureReal_def, NNReal.coe_real_pi]

/-- The mean of `|x - u|^s` over the unit disc. -/
def avgPow (s : ℝ) (x : ℂ) : ℝ :=
  ⨍ u in ball (0 : ℂ) 1, ‖x - u‖ ^ s

/-! ### The regularized powers -/

/-- `(|y|² + a)^{ε/2}`: the power `|y|^ε` for `a = 0`, smooth for `a > 0`. -/
private def powA (ε a : ℝ) (y : ℂ) : ℝ := (‖y‖ ^ 2 + a) ^ (ε / 2)

/-- The real inner product of `ℂ`, as a continuous bilinear map. -/
private def realInner : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

/-- Shortcut: instance search does not find the norm of the iterated space of linear maps. -/
local instance normedAddCommGroupBilin : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Shortcut: the normed space structure of the iterated space of linear maps. -/
local instance normedSpaceBilin : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem realInner_apply (y v : ℂ) : realInner y v = y.re * v.re + y.im * v.im := by
  change inner ℝ y v = _
  rw [Complex.inner]
  simp [mul_comm]

private theorem norm_realInner_apply (y : ℂ) : ‖realInner y‖ = ‖y‖ := innerSL_apply_norm ℝ y

private theorem norm_realInner_le : ‖realInner‖ ≤ 1 := norm_innerSL_le ℝ

/-- The formula for the derivative of `powA`. -/
private def powD (ε a : ℝ) (y : ℂ) : ℂ →L[ℝ] ℝ :=
  (ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1)) • realInner y

/-- The formula for the second derivative of `powA`. -/
private def powD2 (ε a : ℝ) (y : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1)) • realInner +
    (ε * (ε - 2) * (‖y‖ ^ 2 + a) ^ (ε / 2 - 2)) • (realInner y).smulRight (realInner y)

private theorem hasFDerivAt_base_rpow {a : ℝ} {y : ℂ} (p : ℝ) (ht : 0 < ‖y‖ ^ 2 + a) :
    HasFDerivAt (fun z : ℂ ↦ (‖z‖ ^ 2 + a) ^ p)
      ((2 * p * (‖y‖ ^ 2 + a) ^ (p - 1)) • realInner y) y := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const a).rpow_const (p := p)
    (Or.inl ht.ne')
  refine h.congr_fderiv ?_
  ext v
  change p * (‖y‖ ^ 2 + a) ^ (p - 1) * (2 • inner ℝ y v) =
    2 * p * (‖y‖ ^ 2 + a) ^ (p - 1) * inner ℝ y v
  rw [nsmul_eq_mul]
  push_cast
  ring

private theorem hasFDerivAt_powA (ε : ℝ) {a : ℝ} {y : ℂ} (ht : 0 < ‖y‖ ^ 2 + a) :
    HasFDerivAt (powA ε a) (powD ε a y) y := by
  refine (hasFDerivAt_base_rpow (ε / 2) ht).congr_fderiv ?_
  rw [powD]
  congr 1
  ring

private theorem hasFDerivAt_powD (ε : ℝ) {a : ℝ} {y : ℂ} (ht : 0 < ‖y‖ ^ 2 + a) :
    HasFDerivAt (powD ε a) (powD2 ε a y) y := by
  have hc := (hasFDerivAt_base_rpow (ε / 2 - 1) ht).const_mul ε
  have h := hc.smul (realInner.hasFDerivAt (x := y))
  refine h.congr_fderiv ?_
  rw [powD2]
  ext v w
  simp only [show ε / 2 - 1 - 1 = ε / 2 - 2 by ring, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private theorem contDiff_powA (ε : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ∞} :
    ContDiff ℝ n (powA ε a) := by
  refine ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun y ↦ ?_
  positivity

private theorem contDiff_powD (ε : ℝ) {a : ℝ} (ha : 0 < a) : ContDiff ℝ 1 (powD ε a) := by
  refine (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne
    fun y ↦ ?_)).smul realInner.contDiff
  positivity

private theorem fderiv_powA (ε : ℝ) {a : ℝ} (ha : 0 < a) : fderiv ℝ (powA ε a) = powD ε a :=
  funext fun _ ↦ (hasFDerivAt_powA ε (by positivity)).fderiv

private theorem fderiv_powD (ε : ℝ) {a : ℝ} (ha : 0 < a) : fderiv ℝ (powD ε a) = powD2 ε a :=
  funext fun _ ↦ (hasFDerivAt_powD ε (by positivity)).fderiv

/-! ### The values at `a = 0` -/

private theorem norm_sq_rpow (y : ℂ) (p : ℝ) : (‖y‖ ^ 2) ^ p = ‖y‖ ^ (2 * p) := by
  rw [Real.rpow_mul (norm_nonneg y), Real.rpow_two]

private theorem powA_zero (ε : ℝ) (y : ℂ) : powA ε 0 y = ‖y‖ ^ ε := by
  rw [powA, add_zero, norm_sq_rpow]
  ring_nf

private theorem norm_powD_zero {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : y ≠ 0) :
    ‖powD ε 0 y‖ = ε * ‖y‖ ^ (ε - 1) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [powD, add_zero, norm_smul, norm_realInner_apply, Real.norm_of_nonneg (by positivity),
    norm_sq_rpow, mul_assoc]
  nth_rw 2 [← Real.rpow_one ‖y‖]
  rw [← Real.rpow_add hn]
  ring_nf

/-- The sum of the two diagonal entries of `powD2`. -/
private theorem powD2_trace (ε a : ℝ) (y : ℂ) :
    powD2 ε a y 1 1 + powD2 ε a y I I =
      2 * ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) +
        ε * (ε - 2) * (‖y‖ ^ 2 + a) ^ (ε / 2 - 2) * ‖y‖ ^ 2 := by
  have hn : ‖y‖ ^ 2 = y.re * y.re + y.im * y.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [powD2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    realInner_apply, one_re, one_im, I_re, I_im]
  rw [hn]
  ring

/-! ### Domination and convergence in `L¹` -/

private theorem base_rpow_le {a R p : ℝ} {y : ℂ} (hy : y ≠ 0) (hR : ‖y‖ ≤ R) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) : (‖y‖ ^ 2 + a) ^ p ≤ ‖y‖ ^ (2 * p) + (R ^ 2 + 1) ^ p := by
  have : 0 < ‖y‖ := norm_pos_iff.2 hy
  rcases le_total 0 p with hp | hp
  · have : (‖y‖ ^ 2 + a) ^ p ≤ (R ^ 2 + 1) ^ p :=
      Real.rpow_le_rpow (by positivity) (by gcongr) hp
    linarith [Real.rpow_nonneg (norm_nonneg y) (2 * p)]
  · have : (‖y‖ ^ 2 + a) ^ p ≤ (‖y‖ ^ 2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp
    rw [norm_sq_rpow] at this
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ R ^ 2 + 1) p]

private theorem norm_powA_le {ε a R : ℝ} {y : ℂ} (hy : y ≠ 0) (hR : ‖y‖ ≤ R) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) : ‖powA ε a y‖ ≤ 1 * (‖y‖ ^ ε + (R ^ 2 + 1) ^ (ε / 2)) := by
  rw [powA, Real.norm_of_nonneg (by positivity), one_mul]
  refine (base_rpow_le hy hR ha ha1).trans_eq ?_
  ring_nf

private theorem norm_powD_le {ε a R : ℝ} (hε : 0 < ε) {y : ℂ} (hy : y ≠ 0) (hR : ‖y‖ ≤ R)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖powD ε a y‖ ≤ ε * R * (‖y‖ ^ (ε - 2) + (R ^ 2 + 1) ^ (ε / 2 - 1)) := by
  have h := base_rpow_le (p := ε / 2 - 1) hy hR ha ha1
  rw [show 2 * (ε / 2 - 1) = ε - 2 by ring] at h
  rw [powD, norm_smul, norm_realInner_apply, Real.norm_of_nonneg (by positivity)]
  calc ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) * ‖y‖
      ≤ ε * (‖y‖ ^ (ε - 2) + (R ^ 2 + 1) ^ (ε / 2 - 1)) * R := by gcongr
    _ = _ := by ring

private theorem norm_powD2_le {ε a R : ℝ} (hε : 0 < ε) {y : ℂ} (hy : y ≠ 0) (hR : ‖y‖ ≤ R)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖powD2 ε a y‖ ≤ (ε + ε * |ε - 2|) * (‖y‖ ^ (ε - 2) + (R ^ 2 + 1) ^ (ε / 2 - 1)) := by
  have h := base_rpow_le (p := ε / 2 - 1) hy hR ha ha1
  rw [show 2 * (ε / 2 - 1) = ε - 2 by ring] at h
  have : 0 < ‖y‖ := norm_pos_iff.2 hy
  have ht : 0 < ‖y‖ ^ 2 + a := by positivity
  have h2 : (‖y‖ ^ 2 + a) ^ (ε / 2 - 2) * ‖y‖ ^ 2 ≤ (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) := by
    rw [show ε / 2 - 1 = ε / 2 - 2 + 1 by ring, Real.rpow_add_one ht.ne']
    gcongr
    linarith
  have h3 : ‖realInner‖ ≤ 1 := norm_realInner_le
  have h4 : ‖(realInner y).smulRight (realInner y)‖ = ‖y‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_realInner_apply, sq]
  calc ‖powD2 ε a y‖
      ≤ ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) * 1 +
          ε * |ε - 2| * (‖y‖ ^ 2 + a) ^ (ε / 2 - 2) * ‖y‖ ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
        · rw [norm_smul, h4, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε,
            abs_of_pos (Real.rpow_pos_of_pos ht _)]
    _ ≤ (ε + ε * |ε - 2|) * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε * |ε - 2|)
        nlinarith
    _ ≤ _ := by gcongr

private theorem locallyIntegrable_norm_rpow {q : ℝ} (hq : -2 < q) :
    LocallyIntegrable (fun y : ℂ ↦ ‖y‖ ^ q) volume := by
  have h := TauCeti.locallyIntegrable_norm_sub_rpow (E := ℂ) (mu := volume) (s := q)
    (by simpa [Complex.finrank_real_complex] using hq) 0
  simpa only [zero_sub, norm_neg] using h

/-- A family dominated by `C (|y|^q + K)`, `q > -2`, and continuous at `a = 0` for `y ≠ 0` is
locally integrable at `a = 0`, and converges in `L¹` on every disc along `a = 1 / (n + 1)`. -/
private theorem locallyIntegrable_and_tendsto {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → ℂ → G} {q : ℝ} (hq : -2 < q) (C K : ℝ → ℝ)
    (hm : ∀ a, AEStronglyMeasurable (f a) volume)
    (hle : ∀ R a, ∀ y : ℂ, y ≠ 0 → ‖y‖ ≤ R → 0 ≤ a → a ≤ 1 → ‖f a y‖ ≤ C R * (‖y‖ ^ q + K R))
    (hc : ∀ y : ℂ, y ≠ 0 → ContinuousAt (fun a ↦ f a y) 0) :
    LocallyIntegrable (f 0) volume ∧
      ∀ R : ℝ, Tendsto (fun n : ℕ ↦ ∫ y in ball (0 : ℂ) R, ‖f (1 / ((n : ℝ) + 1)) y - f 0 y‖)
        atTop (𝓝 0) := by
  have ha : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  have hbound : ∀ R : ℝ, IntegrableOn (fun y : ℂ ↦ C R * (‖y‖ ^ q + K R)) (ball 0 R) :=
    fun R ↦ (((((locallyIntegrable_norm_rpow hq).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).add
        (integrableOn_const measure_ball_lt_top.ne)).const_mul (C R))
  have hae : ∀ R a : ℝ, 0 ≤ a → a ≤ 1 → ∀ᵐ y : ℂ ∂volume.restrict (ball 0 R),
      ‖f a y‖ ≤ C R * (‖y‖ ^ q + K R) := by
    intro R a h0 h1
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with y hy hy0
    exact hle R a y hy0 (mem_ball_zero_iff.1 hy).le h0 h1
  have hint : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → LocallyIntegrable (f a) volume := by
    intro a h0 h1
    rw [locallyIntegrable_iff]
    intro s hs
    obtain ⟨R, hR⟩ := hs.isBounded.subset_ball 0
    exact IntegrableOn.mono_set (Integrable.mono' (hbound R) (hm a).restrict (hae R a h0 h1)) hR
  have h0 := hint 0 le_rfl zero_le_one
  refine ⟨h0, fun R ↦ ?_⟩
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (ball (0 : ℂ) R))
    (F := fun (n : ℕ) y ↦ ‖f (1 / ((n : ℝ) + 1)) y - f 0 y‖) (f := fun _ ↦ 0)
    (fun y ↦ C R * (‖y‖ ^ q + K R) + C R * (‖y‖ ^ q + K R))
    (fun n ↦ ((hm _).sub (hm 0)).norm.restrict) ((hbound R).add (hbound R))
    (fun n ↦ by
      filter_upwards [hae R _ (ha n).1 (ha n).2, hae R 0 le_rfl zero_le_one] with y h1 h2
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2))
    (by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with y hy
      exact tendsto_iff_norm_sub_tendsto_zero.1
        ((hc y hy).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat))
  simpa using h

private theorem continuousAt_base_rpow {y : ℂ} (hy : y ≠ 0) (p : ℝ) :
    ContinuousAt (fun a : ℝ ↦ (‖y‖ ^ 2 + a) ^ p) 0 := by
  have : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine (continuousAt_const.add continuousAt_id).rpow_const (Or.inl ?_)
  change ‖y‖ ^ 2 + 0 ≠ 0
  positivity

private theorem approx_powA {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (powA ε 0) volume ∧
      ∀ R : ℝ, Tendsto (fun n : ℕ ↦ ∫ y in ball (0 : ℂ) R,
        ‖powA ε (1 / ((n : ℝ) + 1)) y - powA ε 0 y‖) atTop (𝓝 0) := by
  refine locallyIntegrable_and_tendsto (q := ε) (by linarith) (fun _ ↦ 1)
    (fun R ↦ (R ^ 2 + 1) ^ (ε / 2))
    (fun a ↦ ?_) (fun R a y hy hR ha ha1 ↦ norm_powA_le hy hR ha ha1)
    (fun y hy ↦ continuousAt_base_rpow hy _)
  exact (show Measurable (powA ε a) by unfold powA; fun_prop).aestronglyMeasurable

private theorem approx_powD {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (powD ε 0) volume ∧
      ∀ R : ℝ, Tendsto (fun n : ℕ ↦ ∫ y in ball (0 : ℂ) R,
        ‖powD ε (1 / ((n : ℝ) + 1)) y - powD ε 0 y‖) atTop (𝓝 0) := by
  refine locallyIntegrable_and_tendsto (q := ε - 2) (by linarith) (fun R ↦ ε * R)
    (fun R ↦ (R ^ 2 + 1) ^ (ε / 2 - 1)) (fun a ↦ ?_)
    (fun R a y hy hR ha ha1 ↦ norm_powD_le hε hy hR ha ha1)
    (fun y hy ↦ (continuousAt_const.mul (continuousAt_base_rpow hy _)).smul continuousAt_const)
  have h1 : Measurable fun y : ℂ ↦ ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) := by fun_prop
  exact h1.aestronglyMeasurable.smul
    realInner.continuous.aestronglyMeasurable

private theorem approx_powD2 {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (powD2 ε 0) volume ∧
      ∀ R : ℝ, Tendsto (fun n : ℕ ↦ ∫ y in ball (0 : ℂ) R,
        ‖powD2 ε (1 / ((n : ℝ) + 1)) y - powD2 ε 0 y‖) atTop (𝓝 0) := by
  refine locallyIntegrable_and_tendsto (q := ε - 2) (by linarith) (fun _ ↦ ε + ε * |ε - 2|)
    (fun R ↦ (R ^ 2 + 1) ^ (ε / 2 - 1)) (fun a ↦ ?_)
    (fun R a y hy hR ha ha1 ↦ norm_powD2_le hε hy hR ha ha1)
    (fun y hy ↦ ((continuousAt_const.mul (continuousAt_base_rpow hy _)).smul
      continuousAt_const).add
        ((continuousAt_const.mul (continuousAt_base_rpow hy _)).smul continuousAt_const))
  have h1 : Measurable fun y : ℂ ↦ ε * (‖y‖ ^ 2 + a) ^ (ε / 2 - 1) := by fun_prop
  have h2 : Measurable fun y : ℂ ↦ ε * (ε - 2) * (‖y‖ ^ 2 + a) ^ (ε / 2 - 2) := by fun_prop
  have h3 : Continuous fun y : ℂ ↦ (realInner y).smulRight (realInner y) :=
    isBoundedBilinearMap_smulRight.continuous.comp
      (realInner.continuous.prodMk realInner.continuous)
  unfold powD2
  exact AEStronglyMeasurable.add (h1.aestronglyMeasurable.smul_const realInner)
    (h2.aestronglyMeasurable.smul h3.aestronglyMeasurable)

/-! ### The derivatives of the average -/

private theorem avgPow_eq (s : ℝ) (x : ℂ) :
    avgPow s x = Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, ‖x - u‖ ^ s := by
  rw [avgPow, setAverage_eq, smul_eq_mul, volume_real_ball_one]

private theorem avgPow_eq_powA (s : ℝ) :
    avgPow s = fun x ↦ Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, powA s 0 (x - u) := by
  funext x
  simp only [avgPow_eq, powA_zero]

private theorem hasFDerivAt_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    HasFDerivAt (avgPow ε) (Real.pi⁻¹ • ∫ u in ball (0 : ℂ) 1, powD ε 0 (x - u)) x := by
  obtain ⟨h0, hlim⟩ := approx_powA hε
  obtain ⟨h0', hlim'⟩ := approx_powD hε
  have h := hasFDerivAt_setIntegral_ball_comp_sub
    (g := fun n : ℕ ↦ powA ε (1 / ((n : ℝ) + 1)))
    (fun n ↦ contDiff_powA ε (by positivity)) h0 h0' hlim
    (fun R ↦ (hlim' R).congr fun n ↦ by rw [fderiv_powA ε (by positivity)])
  rw [avgPow_eq_powA]
  exact (h.1 x).const_mul Real.pi⁻¹

private theorem hasFDerivAt_setIntegral_powD {ε : ℝ} (hε : 0 < ε) :
    (∀ x, HasFDerivAt (fun x ↦ ∫ u in ball (0 : ℂ) 1, powD ε 0 (x - u))
      (∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u)) x) ∧
      Continuous fun x ↦ ∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u) := by
  obtain ⟨h0, hlim⟩ := approx_powD hε
  obtain ⟨h0', hlim'⟩ := approx_powD2 hε
  exact hasFDerivAt_setIntegral_ball_comp_sub
    (g := fun n : ℕ ↦ powD ε (1 / ((n : ℝ) + 1)))
    (fun n ↦ contDiff_powD ε (by positivity)) h0 h0' hlim
    (fun R ↦ (hlim' R).congr fun n ↦ by rw [fderiv_powD ε (by positivity)])

private theorem fderiv_avgPow {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (avgPow ε) = fun x ↦ Real.pi⁻¹ • ∫ u in ball (0 : ℂ) 1, powD ε 0 (x - u) :=
  funext fun x ↦ (hasFDerivAt_avgPow hε x).fderiv

private theorem hasFDerivAt_fderiv_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    HasFDerivAt (fderiv ℝ (avgPow ε))
      (Real.pi⁻¹ • ∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u)) x := by
  rw [fderiv_avgPow hε]
  exact ((hasFDerivAt_setIntegral_powD hε).1 x).const_smul Real.pi⁻¹

/-- The mean of `|x - u|^ε` is of class `C²`. -/
theorem contDiff_avgPow {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (avgPow ε) := by
  have h2 := hasFDerivAt_fderiv_avgPow hε
  have h1 : ContDiff ℝ 1 (fderiv ℝ (avgPow ε)) := by
    refine contDiff_one_iff_fderiv.2 ⟨fun x ↦ (h2 x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (h2 x).fderiv]
    exact (hasFDerivAt_setIntegral_powD hε).2.const_smul Real.pi⁻¹
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  exact ⟨fun x ↦ (hasFDerivAt_avgPow hε x).differentiableAt, by simp, h1⟩

/-- `∂∂̄` commutes with the average: `∂∂̄ |x|^ε = (ε²/4) |x|^{ε-2}`. -/
theorem ddbar_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    ddbar (avgPow ε) x = ε ^ 2 / 4 * avgPow (ε - 2) x := by
  have hint : Integrable (fun u ↦ powD2 ε 0 (x - u)) (volume.restrict (ball (0 : ℂ) 1)) :=
    integrableOn_ball_comp_sub (approx_powD2 hε).1 x
  have happ : ∀ v : ℂ, Integrable (fun u ↦ powD2 ε 0 (x - u) v v)
      (volume.restrict (ball (0 : ℂ) 1)) := fun v ↦
    (hint.apply_continuousLinearMap v).apply_continuousLinearMap v
  have heval : ∀ v : ℂ, (∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u)) v v =
      ∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u) v v := fun v ↦ by
    rw [ContinuousLinearMap.integral_apply hint,
      ContinuousLinearMap.integral_apply (hint.apply_continuousLinearMap v)]
  have htr : (fun u ↦ powD2 ε 0 (x - u) 1 1 + powD2 ε 0 (x - u) I I)
      =ᵐ[volume.restrict (ball (0 : ℂ) 1)] fun u ↦ ε ^ 2 * ‖x - u‖ ^ (ε - 2) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with u hu
    have hn : 0 < ‖x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hu.symm)
    have h : (‖x - u‖ ^ 2) ^ (ε / 2 - 2) * ‖x - u‖ ^ 2 = (‖x - u‖ ^ 2) ^ (ε / 2 - 1) := by
      rw [show ε / 2 - 1 = ε / 2 - 2 + 1 by ring, Real.rpow_add_one (by positivity)]
    rw [powD2_trace, add_zero, mul_assoc (ε * (ε - 2)), h, norm_sq_rpow,
      show 2 * (ε / 2 - 1) = ε - 2 by ring]
    ring
  have hfd : ∀ v : ℂ, iteratedFDeriv ℝ 2 (avgPow ε) x ![v, v] =
      Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, powD2 ε 0 (x - u) v v := fun v ↦ by
    rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_avgPow hε x).fderiv]
    simp [heval]
  rw [ddbar, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [hfd]
  rw [← mul_add, ← integral_add (happ 1) (happ I), integral_congr_ae htr, integral_const_mul,
    avgPow_eq]
  ring

/-- The Wirtinger derivative of a real function is at most half the norm of its real derivative. -/
private theorem norm_dz_cplx_le (u : ℂ → ℝ) (x : ℂ) :
    ‖dz (cplx u) x‖ ≤ 1 / 2 * ‖fderiv ℝ u x‖ := by
  set L := fderiv ℝ u x with hL
  set v : ℂ := (L 1 : ℂ) + (L I : ℂ) * I with hv
  have hLv : L v = ‖v‖ ^ 2 := by
    have hv' : v = (L 1) • (1 : ℂ) + (L I) • I := by simp [hv]
    have hre : v.re = L 1 := by simp [hv]
    have him : v.im = L I := by simp [hv]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    conv_lhs => rw [hv']
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hvL : ‖v‖ ≤ ‖L‖ := by
    have h := L.le_opNorm v
    rw [hLv, Real.norm_of_nonneg (sq_nonneg _), sq] at h
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right h h0
  have hdzv : dz (cplx u) x = 1 / 2 * conj v := by
    rw [dz, fderiv_cplx]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, ← hL, hv, map_add, map_mul,
      conj_ofReal, conj_I]
    ring
  rw [hdzv, norm_mul, RCLike.norm_conj, norm_div, norm_one, Complex.norm_ofNat]
  linarith

/-- The derivative of the average, with Jensen's inequality:
`|∂ avgPow ε|² ≤ mean of |∂|x|^ε|² = (ε²/4) mean of |x|^{2ε-2}`. -/
theorem norm_dz_avgPow_sq_le {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    ‖dz (cplx (avgPow ε)) x‖ ^ 2 ≤ ε ^ 2 / 4 * avgPow (2 * ε - 2) x := by
  set J := ∫ u in ball (0 : ℂ) 1, powD ε 0 (x - u) with hJ
  set f := fun u : ℂ ↦ ‖x - u‖ ^ (ε - 1) with hf
  set m := Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, f u with hm
  have hint : ∀ s : ℝ, -2 < s → Integrable (fun u : ℂ ↦ ‖x - u‖ ^ s)
      (volume.restrict (ball (0 : ℂ) 1)) := fun s hs ↦
    integrableOn_ball_comp_sub (locallyIntegrable_norm_rpow hs) x
  have hfi : Integrable f (volume.restrict (ball (0 : ℂ) 1)) := hint _ (by linarith)
  have hsq : (fun u ↦ f u ^ 2) = fun u ↦ ‖x - u‖ ^ (2 * ε - 2) := by
    funext u
    rw [hf, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  have hf2 : Integrable (fun u ↦ f u ^ 2) (volume.restrict (ball (0 : ℂ) 1)) := by
    rw [hsq]
    exact hint _ (by linarith)
  -- the derivative is bounded by the mean of `ε |y|^{ε-1}`
  have hdz := norm_dz_cplx_le (avgPow ε) x
  have hJm : ‖fderiv ℝ (avgPow ε) x‖ ≤ ε * m := by
    have h : ‖J‖ ≤ ∫ u in ball (0 : ℂ) 1, ε * f u := by
      refine norm_integral_le_of_norm_le (hfi.const_mul ε) ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with u hu
      exact (norm_powD_zero hε (sub_ne_zero.2 hu.symm)).le
    rw [integral_const_mul] at h
    rw [(hasFDerivAt_avgPow hε x).fderiv, ← hJ, norm_smul,
      Real.norm_of_nonneg (by positivity), hm]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  -- Jensen's inequality
  have hCS : m ^ 2 ≤ avgPow (2 * ε - 2) x := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : NeZero (volume.restrict (ball (0 : ℂ) 1)) :=
      ⟨by simpa using (measure_ball_pos volume (0 : ℂ) one_pos).ne'⟩
    have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_average_le (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hfi hf2
    rw [setAverage_eq, setAverage_eq, volume_real_ball_one, smul_eq_mul, smul_eq_mul, hsq, ← hm,
      ← avgPow_eq] at h
    exact h
  have hfin : ‖dz (cplx (avgPow ε)) x‖ ≤ ε / 2 * m := by linarith
  calc ‖dz (cplx (avgPow ε)) x‖ ^ 2 ≤ (ε / 2 * m) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hfin 2
    _ = ε ^ 2 / 4 * m ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The averages of `|x|^{s-2}`, `0 < s ≤ 2`, are largest at the centre,
where the value is `2/s`. -/
theorem avgPow_sub_two_le {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (x : ℂ) :
    avgPow (s - 2) x ≤ 2 / s := by
  set g := fun y : ℂ ↦ ‖y‖ ^ (s - 2) with hg
  have hgl : LocallyIntegrable g volume := locallyIntegrable_norm_rpow (by linarith)
  have hgi : ∀ z : ℂ, IntegrableOn g (ball z 1) := fun z ↦
    (hgl.integrableOn_isCompact (isCompact_closedBall z 1)).mono_set ball_subset_closedBall
  have hvol : ∀ z : ℂ, ∫ y in ball z 1, (g y - 1) = (∫ y in ball z 1, g y) - Real.pi :=
    fun z ↦ by
    rw [integral_sub (hgi z) (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      volume_real_ball_one, smul_eq_mul, mul_one]
  have hsub : ∀ z : ℂ, IntegrableOn (fun y ↦ g y - 1) (ball z 1) := fun z ↦
    (hgi z).sub (integrableOn_const measure_ball_lt_top.ne)
  have hle : ∫ y in ball x 1, (g y - 1) ≤ ∫ y in ball (0 : ℂ) 1, (g y - 1) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    refine integral_mono_ae ((hsub x).integrable_indicator measurableSet_ball)
      ((hsub 0).integrable_indicator measurableSet_ball) ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with y hy
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : y ∈ ball (0 : ℂ) 1 → 0 ≤ g y - 1 := fun h ↦ sub_nonneg.2
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn (mem_ball_zero_iff.1 h).le (by linarith))
    have h2 : y ∉ ball (0 : ℂ) 1 → g y - 1 ≤ 0 := fun h ↦ sub_nonpos.2
      (Real.rpow_le_one_of_one_le_of_nonpos (not_lt.1 (mt mem_ball_zero_iff.2 h)) (by linarith))
    by_cases h0 : y ∈ ball (0 : ℂ) 1 <;> by_cases hx : y ∈ ball x 1
    · simp only [indicator_of_mem h0, indicator_of_mem hx, le_refl]
    · simp only [indicator_of_mem h0, indicator_of_notMem hx, h1 h0]
    · simp only [indicator_of_notMem h0, indicator_of_mem hx, h2 h0]
    · simp only [indicator_of_notMem h0, indicator_of_notMem hx, le_refl]
  rw [hvol, hvol, sub_le_sub_iff_right] at hle
  have h0 : ∫ y in ball (0 : ℂ) 1, g y = 2 * Real.pi / s := by
    have h := TauCeti.integral_norm_rpow_ball (mu := (volume : Measure ℂ)) (s := s - 2)
      (by rw [Complex.finrank_real_complex]; push_cast; linarith) zero_le_one
    rw [hg, h, Complex.finrank_real_complex]
    rw [show ((2 : ℕ) : ℝ) + (s - 2) = s by push_cast; ring, Real.one_rpow]
    rw [volume_real_ball_one]
    ring
  rw [avgPow_eq, setIntegral_ball_comp_sub g x, inv_mul_le_iff₀ Real.pi_pos]
  exact hle.trans_eq (h0.trans (by ring))

/-- The averages of `|x|^{s-2}` away from the centre. -/
theorem avgPow_sub_two_le_of_two_le {s : ℝ} (hs2 : s ≤ 2) {x : ℂ} (hx : 2 ≤ ‖x‖) :
    avgPow (s - 2) x ≤ 2 ^ (2 - s) * ‖x‖ ^ (s - 2) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hb : ∀ u ∈ ball (0 : ℂ) 1, ‖‖x - u‖ ^ (s - 2)‖ ≤ 2 ^ (2 - s) * ‖x‖ ^ (s - 2) := by
    intro u hu
    have h1 : ‖x‖ / 2 ≤ ‖x - u‖ := by
      linarith [norm_sub_norm_le x u, mem_ball_zero_iff.1 hu]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans_eq ?_
    rw [Real.div_rpow hx0.le zero_le_two, show 2 - s = -(s - 2) by ring,
      Real.rpow_neg zero_le_two, div_eq_inv_mul]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_ball_lt_top hb
  rw [volume_real_ball_one] at h
  rw [avgPow_eq, inv_mul_le_iff₀ Real.pi_pos, mul_comm Real.pi]
  exact (le_abs_self _).trans h

/-- `avgPow s ≥ 0`. -/
theorem avgPow_nonneg (s : ℝ) (x : ℂ) : 0 ≤ avgPow s x := by
  rw [avgPow_eq]
  exact mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
    (integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- **Lemma 3.6**, lower bound: `|x|^ε` is subharmonic. -/
theorem rpow_le_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) : ‖x‖ ^ ε ≤ avgPow ε x := by
  obtain ⟨h0, hlim⟩ := approx_powA hε
  have hn : ∀ n : ℕ, LocallyIntegrable (powA ε (1 / ((n : ℝ) + 1))) volume := fun n ↦
    (contDiff_powA ε (by positivity) (n := 0)).continuous.locallyIntegrable
  have hmvi : ∀ n : ℕ, powA ε (1 / ((n : ℝ) + 1)) x ≤
      Real.pi⁻¹ * ∫ u in ball (0 : ℂ) 1, powA ε (1 / ((n : ℝ) + 1)) (x - u) := by
    intro n
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have ha0 : 0 < a := by positivity
    have hsm : ContDiff ℝ 2 (powA ε a) := contDiff_powA ε ha0
    have hΔ : ∀ y : ℂ, 0 ≤ Laplacian.laplacian (powA ε a) y := by
      intro y
      have ht : 0 < ‖y‖ ^ 2 + a := by positivity
      have hfd : ∀ v : ℂ, iteratedFDeriv ℝ 2 (powA ε a) y ![v, v] = powD2 ε a y v v := fun v ↦ by
        rw [iteratedFDeriv_two_apply, fderiv_powA ε ha0, (hasFDerivAt_powD ε ht).fderiv]
        simp
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [hfd, powD2_trace]
      rw [show ε / 2 - 1 = ε / 2 - 2 + 1 by ring, Real.rpow_add_one ht.ne']
      have h : 0 ≤ 2 * ε * (‖y‖ ^ 2 + a) + ε * (ε - 2) * ‖y‖ ^ 2 := by
        have h1 : 0 ≤ ε * a := by positivity
        have h2 : 0 ≤ ε ^ 2 * ‖y‖ ^ 2 := by positivity
        linarith
      exact (mul_nonneg (Real.rpow_nonneg ht.le (ε / 2 - 2)) h).trans_eq (by ring)
    have h := TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := (volume : Measure ℂ))
      (f := powA ε a) (x₀ := x) (R := 1) hsm.contDiffOn hsm.continuous.continuousOn
      (fun y _ ↦ hΔ y) one_pos
    rwa [setAverage_eq, smul_eq_mul, ← setIntegral_ball_comp_sub, volume_real_ball_one] at h
  have hL : Tendsto (fun n : ℕ ↦ powA ε (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (‖x‖ ^ ε)) := by
    rw [← powA_zero]
    have hc : ContinuousAt (fun a ↦ powA ε a x) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inr (by positivity))
    exact hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hR := ((tendstoUniformlyOn_setIntegral_ball_comp_sub hn h0 hlim (‖x‖ + 1)).tendsto_at
    (x := x) (by simp)).const_mul Real.pi⁻¹
  rw [avgPow_eq_powA]
  exact le_of_tendsto_of_tendsto' hL hR hmvi

/-- **Lemma 3.6**, upper bound. -/
theorem avgPow_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℂ) : avgPow ε x ≤ ‖x‖ ^ ε + 1 := by
  have hint : IntegrableOn (fun u ↦ ‖x - u‖ ^ ε) (ball (0 : ℂ) 1) :=
    integrableOn_ball_comp_sub (locallyIntegrable_norm_rpow (by linarith)) x
  have h : ∫ u in ball (0 : ℂ) 1, ‖x - u‖ ^ ε ≤ ∫ _ in ball (0 : ℂ) 1, (‖x‖ ^ ε + 1) := by
    refine setIntegral_mono_on hint (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun u hu ↦ ?_
    have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.1 hu).le
    calc ‖x - u‖ ^ ε ≤ (‖x‖ + ‖u‖) ^ ε :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hε.le
      _ ≤ ‖x‖ ^ ε + ‖u‖ ^ ε :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hε.le hε1
      _ ≤ ‖x‖ ^ ε + 1 := by
          gcongr
          exact Real.rpow_le_one (norm_nonneg _) hu1 hε.le
  rw [setIntegral_const, volume_real_ball_one, smul_eq_mul] at h
  rwa [avgPow_eq, inv_mul_le_iff₀ Real.pi_pos]

end WeightedFock
