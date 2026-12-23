/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.BergmanSpace
public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import AnalysisToolkit.Dbar.Hormander

/-!
# The theorems of Hörmander and Berndtsson (Theorems 3.4 and 3.5)

This file proves weighted `L²` estimates for the solution of `∂̄v = f` which is orthogonal to
`F²_φ`, following Theorems 3.4 and 3.5 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the
Bergman kernel of the weighted Fock space*, J. Geom. Anal. 19 (2009).  Theorem 3.4 (Hörmander) is
taken from `AnalysisToolkit`.

Theorem 3.5 is false as printed: for weights `e^{-2φ}` one has
`∂̄(v₀ e^{2ψ}) = e^{2ψ}(∂̄v₀ + 2 v₀ ∂̄ψ)`, so the condition is `4 A |∂ψ|² ≤ a² m` with `a < 1`,
where `A` is the constant in the estimate (13).  Moreover the proof needs `v₀ e^ψ ∈ L²(e^{-2φ})`,
which is not known when `ψ` is unbounded; this gap is filled by truncation.

The corrected statement for bounded `ψ` is `berndtsson_of_bounded`: the function `v₀ e^{2ψ}` differs
from Hörmander's solution of the same equation by a function in `F²_φ`, to which it is orthogonal in
`L²(e^{-2φ-2ψ})`, and the term `2 v₀ ∂̄ψ` is absorbed.  The form used later, `berndtsson`, is
obtained by applying it to the bounded truncations `N (1 - e^{-ψ/N})` and letting `N → ∞`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `‖f‖₂² = ∫ f²` for a real function `f`, as an integral in `ℝ≥0∞`. -/
private theorem eLpNorm_two_sq (f : ℂ → ℝ) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ z, ENNReal.ofReal (f z ^ 2) := by
  rw [TauCeti.eLpNorm_two_sq_eq_lintegral hf]
  exact lintegral_congr fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- A function is in `L²` if the integral of `‖f‖²` is finite. -/
private theorem memLp_two_of_lintegral_lt_top {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) < ∞) : MemLp f 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_norm f hf]
  rw [← eLpNorm_two_sq (fun z ↦ ‖f z‖) hf.norm] at h
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- Pythagoras inequality: if `F ⊥ H` in `L²`, then `‖F‖ ≤ ‖F - H‖`. -/
private theorem lintegral_norm_sq_le_of_orthogonal {F H : ℂ → ℂ} (hF : MemLp F 2 volume)
    (hH : MemLp H 2 volume) (h0 : ∫ z, F z * conj (H z) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ≤ ∫⁻ z, ENNReal.ofReal (‖F z - H z‖ ^ 2) := by
  have iF : Integrable (fun z ↦ ‖F z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have iD : Integrable (fun z ↦ ‖F z - H z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hF.sub hH).aestronglyMeasurable).1 (hF.sub hH)
  have iP : Integrable (fun z ↦ F z * conj (H z)) := hF.integrable_mul hH.star
  have iR : Integrable (fun z ↦ 2 * (F z * conj (H z)).re) := iP.re.const_mul 2
  have hR : ∫ z, 2 * (F z * conj (H z)).re = 0 := by
    have : ∫ z, (F z * conj (H z)).re = (∫ z, F z * conj (H z)).re := integral_re iP
    rw [integral_const_mul, this, h0, Complex.zero_re, mul_zero]
  have hle : ∫ z, ‖F z‖ ^ 2 ≤ ∫ z, ‖F z - H z‖ ^ 2 := by
    calc ∫ z, ‖F z‖ ^ 2 ≤ ∫ z, (‖F z - H z‖ ^ 2 + 2 * (F z * conj (H z)).re) := by
          refine integral_mono iF (iD.add iR) fun z ↦ ?_
          have e : ‖F z - H z‖ ^ 2 =
              ‖F z‖ ^ 2 + ‖H z‖ ^ 2 - 2 * (F z * conj (H z)).re := by
            simp only [Complex.sq_norm, Complex.normSq_sub]
          linarith [sq_nonneg ‖H z‖]
      _ = ∫ z, ‖F z - H z‖ ^ 2 := by rw [integral_add iD iR, hR, add_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal iF (.of_forall fun z ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal iD (.of_forall fun z ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- The absorption step: `X ≤ √A Y + a X` with `X < ∞` gives `X² ≤ A (1 - a)⁻² Y²`. -/
private theorem sq_le_of_le_add_mul {X Y : ℝ≥0∞} (hX : X ≠ ∞) (hY : Y ≠ ∞) {A a : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (ha1 : a < 1)
    (h : X ≤ ENNReal.ofReal (Real.sqrt A) * Y + ENNReal.ofReal a * X) :
    X ^ 2 ≤ ENNReal.ofReal (A / (1 - a) ^ 2) * Y ^ 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ X = ENNReal.ofReal x :=
    ⟨X.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hX).symm⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ Y = ENNReal.ofReal y :=
    ⟨Y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hY).symm⟩
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h1a : 0 < 1 - a := by linarith
  have h2 : x ≤ Real.sqrt A * y / (1 - a) := by
    rw [le_div_iff₀ h1a]
    linarith
  have h3 := pow_le_pow_left₀ hx h2 2
  rw [div_pow, mul_pow, Real.sq_sqrt hA] at h3
  rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h3.trans_eq ?_)
  ring

/-- `∂ (F ∘ ψ) = F'(ψ) ∂ψ` for real functions. -/
private theorem dz_cplx_comp {ψ : ℂ → ℝ} {F : ℝ → ℝ} {c : ℝ} {z : ℂ}
    (hψ : DifferentiableAt ℝ ψ z) (hF : HasDerivAt F c (ψ z)) :
    dz (cplx fun w ↦ F (ψ w)) z = (c : ℂ) * dz (cplx ψ) z := by
  have h1 : HasFDerivAt (cplx ψ) (Complex.ofRealCLM.comp (fderiv ℝ ψ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hψ.hasFDerivAt
  have h2 : HasFDerivAt (cplx fun w ↦ F (ψ w))
      (Complex.ofRealCLM.comp (c • fderiv ℝ ψ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hF.comp_hasFDerivAt z hψ.hasFDerivAt)
  simp only [dz, h1.fderiv, h2.fderiv]
  simp only [one_div, ContinuousLinearMap.comp_smulₛₗ, Real.ringHom_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, real_smul]
  ring

/-- `∂∂̄` of the truncation `N (1 - e^{-ψ/N})`. -/
private theorem ddbar_trunc {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) {N : ℝ} (hN : 0 < N) (z : ℂ) :
    ddbar (fun w ↦ N * (1 - Real.exp (-(ψ w / N)))) z =
      Real.exp (-(ψ z / N)) * (ddbar ψ z - ‖dz (cplx ψ) z‖ ^ 2 / N) := by
  have hψN : ContDiff ℝ 2 (fun w ↦ N⁻¹ * ψ w) := contDiff_const.mul hψ
  have h := ddbar_norm_sq_mul_exp_neg (h := fun _ ↦ (1 : ℂ)) (ψ := fun w ↦ N⁻¹ * ψ w) (z := z)
    analyticAt_const hψN.contDiffAt
  have hd : dz (cplx fun w ↦ N⁻¹ * ψ w) z = (N⁻¹ : ℂ) * dz (cplx ψ) z := by
    have := dz_cplx_comp (F := fun t ↦ N⁻¹ * t) (hψ.differentiable two_ne_zero z)
      ((hasDerivAt_id (ψ z)).const_mul N⁻¹)
    simpa using this
  have e : (fun w ↦ N * (1 - Real.exp (-(ψ w / N)))) =
      fun w ↦ N - N * (‖(1 : ℂ)‖ ^ 2 * Real.exp (-(N⁻¹ * ψ w))) := by
    ext w; simp only [div_eq_inv_mul, norm_one, one_pow, one_mul]; ring
  have hE : ContDiff ℝ 2 (fun w ↦ ‖(1 : ℂ)‖ ^ 2 * Real.exp (-(N⁻¹ * ψ w))) :=
    contDiff_const.mul (Real.contDiff_exp.comp hψN.neg)
  rw [e, ddbar_sub contDiff_const.contDiffAt (contDiff_const.mul hE).contDiffAt, ddbar_const,
    ddbar_const_mul, h, hd, ddbar_const_mul]
  simp only [deriv_const', one_mul, zero_sub, norm_neg, Complex.norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, mul_pow, inv_pow, norm_one, one_pow,
    div_eq_inv_mul]
  field_simp
  ring

/-- Hörmander's theorem for the weight `2Φ + 2ψ`, written with the weights `e^{-2φ-2ψ}`. -/
private theorem exists_solution_of_ddbar_le {φ Φ ψ : ℂ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hψ : ContDiff ℝ 2 ψ) {B : ℝ} (hB : ∀ z, |φ z - Φ z| ≤ B) (hΦ0 : ∀ z, 0 < ddbar Φ z)
    (hm : Continuous (ddbar Φ))
    (hdd : ∀ z, ddbar Φ z ≤ ddbar (fun w ↦ 2 * Φ w + 2 * ψ w) z) (g : ℂ → ℂ)
    (hg : AEStronglyMeasurable g volume)
    (hI : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z - 2 * ψ z)) < ∞) :
    ∃ v : ℂ → ℂ, IsWeakDbarSol univ v g ∧
      ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)) ≤
        ENNReal.ofReal (Real.exp (4 * B)) *
          ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z - 2 * ψ z)) := by
  have hexp (z : ℂ) : Real.exp (-(2 * Φ z + 2 * ψ z)) ≤
      Real.exp (2 * B) * Real.exp (-2 * φ z - 2 * ψ z) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(le_abs_self _).trans (hB z)])
  have hexp' (z : ℂ) : Real.exp (-2 * φ z - 2 * ψ z) ≤
      Real.exp (2 * B) * Real.exp (-(2 * Φ z + 2 * ψ z)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(neg_le_abs _).trans (hB z)])
  have hJ : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 * Real.exp (-(2 * Φ z + 2 * ψ z)) / ddbar Φ z) ≤
      ENNReal.ofReal (Real.exp (2 * B)) *
        ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z - 2 * ψ z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hΦ0 z
    calc ‖g z‖ ^ 2 * Real.exp (-(2 * Φ z + 2 * ψ z)) / ddbar Φ z
        ≤ ‖g z‖ ^ 2 * (Real.exp (2 * B) * Real.exp (-2 * φ z - 2 * ψ z)) / ddbar Φ z := by
          gcongr
          exact hexp z
      _ = _ := by ring
  have hW : ContDiff ℝ 2 (fun w ↦ 2 * Φ w + 2 * ψ w) :=
    (contDiff_const.mul hΦ).add (contDiff_const.mul hψ)
  obtain ⟨v, hsol, hv⟩ := exists_isWeakDbarSol_setLIntegral_le isOpen_univ hW.contDiffOn
    hm.continuousOn (fun z _ ↦ hΦ0 z) (fun z _ ↦ hdd z) (g := g)
    (by rwa [Measure.restrict_univ])
    (by
      rw [Measure.restrict_univ]
      exact hJ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI))
  rw [Measure.restrict_univ] at hv
  refine ⟨v, hsol, ?_⟩
  have h4 : Real.exp (4 * B) = Real.exp (2 * B) * Real.exp (2 * B) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hv.trans hJ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)
      ≤ ‖v z‖ ^ 2 * (Real.exp (2 * B) * Real.exp (-(2 * Φ z + 2 * ψ z))) := by
        gcongr
        exact hexp' z
    _ = _ := by ring

/-- The truncations `N (1 - e^{-t/N})` tend to `t`. -/
private theorem tendsto_trunc {t : ℝ} :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 - Real.exp (-(t / ((n : ℝ) + 1))))) atTop (𝓝 t) := by
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 1)) atTop (𝓝 0) := hN.const_div_atTop t
  have hlow : Tendsto (fun n : ℕ ↦ t * Real.exp (-(t / ((n : ℝ) + 1)))) atTop (𝓝 t) := by
    simpa using (h0.neg.rexp).const_mul t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) fun n ↦ ?_
  all_goals
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht : ((n : ℝ) + 1) * (t / ((n : ℝ) + 1)) = t := mul_div_cancel₀ t hn.ne'
    generalize t / ((n : ℝ) + 1) = x at ht ⊢
    subst ht
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hn.le
    linarith [Real.add_one_le_exp (-x)]

/-- `v₀ e^{2ψ}` is of class `C¹` if `v₀` and `ψ` are. -/
private theorem contDiff_mul_exp_two_mul {ψ : ℂ → ℝ} {v₀ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hv₀ : ContDiff ℝ 1 v₀) : ContDiff ℝ 1 fun w ↦ v₀ w * (Real.exp (2 * ψ w) : ℂ) :=
  hv₀.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul hψ)))

/-- `|c| e^{s+t} ≤ e^B |c e^s|` if `t ≤ B`. -/
private theorem norm_mul_exp_add_le (c : ℂ) (s : ℝ) {t B : ℝ} (ht : t ≤ B) :
    ‖c‖ * Real.exp (s + t) ≤ Real.exp B * ‖c * (Real.exp s : ℂ)‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
  calc ‖c‖ * (Real.exp s * Real.exp t) ≤ ‖c‖ * (Real.exp s * Real.exp B) := by gcongr
    _ = _ := by ring

/-- `∂̄(v₀ e^{2ψ}) = e^{2ψ}(∂̄v₀ + 2 v₀ ∂̄ψ)` for real `ψ`. -/
private theorem dbar_mul_exp_two_mul {ψ : ℂ → ℝ} {v₀ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hv₀ : ContDiff ℝ 1 v₀) (z : ℂ) :
    dbar (fun w ↦ v₀ w * (Real.exp (2 * ψ w) : ℂ)) z =
      (Real.exp (2 * ψ z) : ℂ) * (dbar v₀ z + 2 * v₀ z * dbar (cplx ψ) z) := by
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable one_ne_zero z
  have hE : HasDerivAt (fun t ↦ Real.exp (2 * t)) (Real.exp (2 * ψ z) * 2) (ψ z) := by
    simpa using ((hasDerivAt_id (ψ z)).const_mul 2).exp
  have hd : dbar (cplx fun w ↦ Real.exp (2 * ψ w)) z =
      ((Real.exp (2 * ψ z) * 2 : ℝ) : ℂ) * dbar (cplx ψ) z := by
    rw [dbar_cplx_eq_conj_dz, dbar_cplx_eq_conj_dz, dz_cplx_comp hψd hE, map_mul,
      Complex.conj_ofReal]
  have hdiff : DifferentiableAt ℝ (cplx fun w ↦ Real.exp (2 * ψ w)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hψd.const_mul 2).exp
  have : (fun w ↦ v₀ w * (Real.exp (2 * ψ w) : ℂ)) =
      fun y ↦ v₀ y * cplx (fun w ↦ Real.exp (2 * ψ w)) y := by
    ext y; simp only [cplx_apply]
  rw [this, dbar_mul (hv₀.differentiable one_ne_zero z) hdiff, hd, cplx_apply]
  push_cast
  ring

/-- The norm of the data `∂̄(v₀ e^{2ψ})` in `L²(m⁻¹ e^{-2φ-2ψ})` is at most the norm of `∂̄v₀` in
`L²(m⁻¹ e^{-2φ+2ψ})` plus `a/√A` times the norm of `v₀` in `L²(e^{-2φ+2ψ})`, if
`4 A |∂ψ|² ≤ a² m`. -/
private theorem eLpNorm_dbar_data_le {φ ψ m : ℂ → ℝ} {v₀ : ℂ → ℂ} (hφ : Continuous φ)
    (hψ : ContDiff ℝ 1 ψ) (hm : Continuous m) (hm0 : ∀ z, 0 < m z) {A a : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (hgrad : ∀ z, 4 * A * ‖dz (cplx ψ) z‖ ^ 2 ≤ a ^ 2 * m z)
    (hv₀ : ContDiff ℝ 1 v₀) :
    eLpNorm (fun z ↦ ‖dbar (fun w ↦ v₀ w * (Real.exp (2 * ψ w) : ℂ)) z‖ *
        Real.exp (-φ z - ψ z) / Real.sqrt (m z)) 2 volume ≤
      eLpNorm (fun z ↦ ‖dbar v₀ z‖ * Real.exp (-φ z + ψ z) / Real.sqrt (m z)) 2 volume +
        ENNReal.ofReal (a / Real.sqrt A) *
          eLpNorm (fun z ↦ ‖v₀ z‖ * Real.exp (-φ z + ψ z)) 2 volume := by
  set w : ℂ → ℂ := fun z ↦ v₀ z * (Real.exp (2 * ψ z) : ℂ) with hw
  set V : ℂ → ℝ := fun z ↦ ‖v₀ z‖ * Real.exp (-φ z + ψ z) with hV
  set F : ℂ → ℝ := fun z ↦ ‖dbar v₀ z‖ * Real.exp (-φ z + ψ z) / Real.sqrt (m z) with hF
  set G : ℂ → ℝ := fun z ↦ ‖dbar w z‖ * Real.exp (-φ z - ψ z) / Real.sqrt (m z) with hG
  have hψc : Continuous ψ := hψ.continuous
  have hwC : ContDiff ℝ 1 w := contDiff_mul_exp_two_mul hψ hv₀
  have hsm (z : ℂ) : 0 < Real.sqrt (m z) := Real.sqrt_pos.2 (hm0 z)
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hGm : AEStronglyMeasurable G volume := by
    have h1 : Continuous (dbar w) := continuous_dbar hwC
    exact (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ (hsm z).ne' :
      Continuous G).aestronglyMeasurable
  have hpt (z : ℂ) : ‖G z‖ ≤ ‖(F + (a / Real.sqrt A) • V) z‖ := by
    have hkey : 2 * ‖dz (cplx ψ) z‖ / Real.sqrt (m z) ≤ a / Real.sqrt A := by
      rw [div_le_div_iff₀ (hsm z) hsA]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt (hm0 z).le]
      linarith [hgrad z]
    have hGn : ‖dbar w z‖ ≤ Real.exp (2 * ψ z) *
        (‖dbar v₀ z‖ + 2 * ‖v₀ z‖ * ‖dz (cplx ψ) z‖) := by
      rw [hw, dbar_mul_exp_two_mul hψ hv₀, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, dbar_cplx_eq_conj_dz, RCLike.norm_conj, Complex.norm_ofNat]
    have hexp : Real.exp (2 * ψ z) * Real.exp (-φ z - ψ z) = Real.exp (-φ z + ψ z) := by
      rw [← Real.exp_add]; ring_nf
    have h0 : 0 ≤ G z := by positivity
    have h1 : 0 ≤ (F + (a / Real.sqrt A) • V) z := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF, hV]; positivity
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    calc G z ≤ Real.exp (2 * ψ z) * (‖dbar v₀ z‖ + 2 * ‖v₀ z‖ * ‖dz (cplx ψ) z‖) *
          Real.exp (-φ z - ψ z) / Real.sqrt (m z) := by
          simp only [hG]; gcongr
      _ = F z + (2 * ‖dz (cplx ψ) z‖ / Real.sqrt (m z)) * V z := by
          simp only [hF, hV, ← hexp]; ring
      _ ≤ F z + (a / Real.sqrt A) * V z := by
          have : 0 ≤ V z := by positivity
          gcongr
  refine (eLpNorm_mono hGm hpt).trans ((eLpNorm_add_le one_le_two).trans_eq ?_)
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]

/-- If `v₀` is orthogonal to `F²_φ`, `ψ` is bounded and `v` solves `∂̄v = ∂̄(v₀ e^{2ψ})` in
`L²(e^{-2φ-2ψ})`, then `‖v₀ e^{2ψ}‖ ≤ ‖v‖` in `L²(e^{-2φ-2ψ})`: the difference of the two
functions is in `F²_φ`, and `v₀ e^{2ψ}` is orthogonal to it. -/
private theorem lintegral_le_of_isWeakDbarSol_dbar_data {φ ψ : ℂ → ℝ} {v₀ v : ℂ → ℂ}
    (hφ : Continuous φ) (hψ : ContDiff ℝ 1 ψ) {B : ℝ} (hB : ∀ z, |ψ z| ≤ B)
    (hv₀ : ContDiff ℝ 1 v₀) (hv₀2 : MemLp (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (horth : ∀ h, MemFock φ 2 h → ∫ z, v₀ z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0)
    (hsolv : IsWeakDbarSol univ v (dbar fun w ↦ v₀ w * (Real.exp (2 * ψ w) : ℂ)))
    (hv : ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)) < ∞) :
    ∫⁻ z, ENNReal.ofReal ((‖v₀ z‖ * Real.exp (-φ z + ψ z)) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)) := by
  set w : ℂ → ℂ := fun z ↦ v₀ z * (Real.exp (2 * ψ z) : ℂ) with hw
  have hψc : Continuous ψ := hψ.continuous
  have hwC : ContDiff ℝ 1 w := contDiff_mul_exp_two_mul hψ hv₀
  have h0 : IsWeakDbarSol univ (w - v) 0 := by
    have := (isWeakDbarSol_of_contDiffOn isOpen_univ hwC.contDiffOn).sub hsolv
    rwa [sub_self] at this
  obtain ⟨h, hh, hae⟩ := h0.exists_differentiableOn_ae_eq isOpen_univ
  rw [Measure.restrict_univ] at hae
  have hhd : Differentiable ℂ h := differentiableOn_univ.1 hh
  have hvm : AEStronglyMeasurable v volume := by
    have := hsolv.1.aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  set P : ℂ → ℂ := fun z ↦ w z * (Real.exp (-φ z - ψ z) : ℂ) with hP
  set Q : ℂ → ℂ := fun z ↦ h z * (Real.exp (-φ z - ψ z) : ℂ) with hQ
  set R : ℂ → ℂ := fun z ↦ v z * (Real.exp (-φ z - ψ z) : ℂ) with hR
  have hexpm : Continuous fun z ↦ (Real.exp (-φ z - ψ z) : ℂ) := by fun_prop
  have hPm : AEStronglyMeasurable P volume :=
    (hwC.continuous.mul hexpm).aestronglyMeasurable
  have hPV (z : ℂ) : ‖P z‖ = ‖v₀ z‖ * Real.exp (-φ z + ψ z) := by
    simp only [hP, hw]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    ring_nf
  have hPL : MemLp P 2 volume := by
    refine hv₀2.of_le_mul (c := Real.exp B) hPm (.of_forall fun z ↦ ?_)
    rw [hPV]
    exact norm_mul_exp_add_le _ _ ((le_abs_self _).trans (hB z))
  have eR (z : ℂ) : ‖R z‖ ^ 2 = ‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z) := by
    simp only [hR, norm_mul_ofReal_exp_sq]; ring_nf
  have hRL : MemLp R 2 volume := by
    refine memLp_two_of_lintegral_lt_top (hvm.mul hexpm.aestronglyMeasurable) ?_
    simp only [eR]
    exact hv
  have hPQR : (fun z ↦ P z - Q z) =ᵐ[volume] R := by
    filter_upwards [hae] with z hz
    simp only [Pi.sub_apply] at hz
    simp only [hP, hQ, hR, ← hz]
    ring
  have hQL : MemLp Q 2 volume := by
    refine (memLp_congr_ae ?_).1 (hPL.sub hRL)
    filter_upwards [hPQR] with z hz
    rw [Pi.sub_apply, ← hz, sub_sub_cancel]
  have hexpφ : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) := by fun_prop
  have hhF : MemFock φ 2 h := by
    refine ⟨hhd, MemLp.of_le_mul (c := Real.exp B) hQL
      (hhd.continuous.mul hexpφ).aestronglyMeasurable (.of_forall fun z ↦ ?_)⟩
    simp only [hQ, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    have : Real.exp (-φ z) ≤ Real.exp B * Real.exp (-φ z - ψ z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(le_abs_self _).trans (hB z)])
    calc ‖h z‖ * Real.exp (-φ z) ≤ ‖h z‖ * (Real.exp B * Real.exp (-φ z - ψ z)) := by gcongr
      _ = _ := by ring
  have hPQ0 : ∫ z, P z * conj (Q z) = 0 := by
    rw [← horth h hhF]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have e : (Real.exp (2 * ψ z) : ℂ) * (Real.exp (-φ z - ψ z) : ℂ) *
        (Real.exp (-φ z - ψ z) : ℂ) = (Real.exp (-2 * φ z) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    simp only [hP, hQ, hw, map_mul, Complex.conj_ofReal, ← e]
    ring
  have h1 := lintegral_norm_sq_le_of_orthogonal hPL hQL hPQ0
  simp only [hPV] at h1
  refine h1.trans_eq (lintegral_congr_ae ?_)
  filter_upwards [hPQR] with z hz
  rw [hz, eR]

/-- **Berndtsson's theorem** (Theorem 3.5, corrected), for bounded `ψ`.  If the equation `∂̄v = g`
can be solved with `∫ |v|² e^{-2φ-2ψ} ≤ A ∫ |g|² m⁻¹ e^{-2φ-2ψ}` and `4 A |∂ψ|² ≤ a² m` with
`a < 1`, then `∫ |v₀|² e^{-2φ+2ψ} ≤ A (1 - a)⁻² ∫ |∂̄v₀|² m⁻¹ e^{-2φ+2ψ}` for every
`v₀ ∈ L²(e^{-2φ})` which is orthogonal to `F²_φ`. -/
theorem berndtsson_of_bounded {φ ψ m : ℂ → ℝ} (hφ : Continuous φ) (hψ : ContDiff ℝ 1 ψ)
    {B : ℝ} (hB : ∀ z, |ψ z| ≤ B) (hm : Continuous m) (hm0 : ∀ z, 0 < m z) {A a : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (ha1 : a < 1) (hgrad : ∀ z, 4 * A * ‖dz (cplx ψ) z‖ ^ 2 ≤ a ^ 2 * m z)
    (hsol : ∀ g : ℂ → ℂ, AEStronglyMeasurable g volume →
      ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / m z * Real.exp (-2 * φ z - 2 * ψ z)) < ∞ →
        ∃ v : ℂ → ℂ, IsWeakDbarSol univ v g ∧
          ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)) ≤
            ENNReal.ofReal A *
              ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / m z * Real.exp (-2 * φ z - 2 * ψ z)))
    {v₀ : ℂ → ℂ} (hv₀ : ContDiff ℝ 1 v₀)
    (hv₀2 : MemLp (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (horth : ∀ h, MemFock φ 2 h → ∫ z, v₀ z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)) ≤
      ENNReal.ofReal (A / (1 - a) ^ 2) *
        ∫⁻ z, ENNReal.ofReal (‖dbar v₀ z‖ ^ 2 / m z * Real.exp (-2 * φ z + 2 * ψ z)) := by
  have hψc : Continuous ψ := hψ.continuous
  set w : ℂ → ℂ := fun z ↦ v₀ z * (Real.exp (2 * ψ z) : ℂ)
  set V : ℂ → ℝ := fun z ↦ ‖v₀ z‖ * Real.exp (-φ z + ψ z) with hV
  set F : ℂ → ℝ := fun z ↦ ‖dbar v₀ z‖ * Real.exp (-φ z + ψ z) / Real.sqrt (m z) with hF
  set G : ℂ → ℝ := fun z ↦ ‖dbar w z‖ * Real.exp (-φ z - ψ z) / Real.sqrt (m z) with hG
  have hsq (s : ℝ) : Real.exp s ^ 2 = Real.exp (2 * s) := by
    rw [← Real.exp_natCast_mul]; norm_num
  have eV (z : ℂ) : ‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z) = V z ^ 2 := by
    simp only [hV, mul_pow, hsq]; ring_nf
  have eF (z : ℂ) : ‖dbar v₀ z‖ ^ 2 / m z * Real.exp (-2 * φ z + 2 * ψ z) = F z ^ 2 := by
    simp only [hF, div_pow, mul_pow, hsq, Real.sq_sqrt (hm0 z).le]; ring_nf
  have eG (z : ℂ) : ‖dbar w z‖ ^ 2 / m z * Real.exp (-2 * φ z - 2 * ψ z) = G z ^ 2 := by
    simp only [hG, div_pow, mul_pow, hsq, Real.sq_sqrt (hm0 z).le]; ring_nf
  have hsm (z : ℂ) : 0 < Real.sqrt (m z) := Real.sqrt_pos.2 (hm0 z)
  have hwC : ContDiff ℝ 1 w := contDiff_mul_exp_two_mul hψ hv₀
  have hgc : Continuous (dbar w) := continuous_dbar hwC
  have hFm : AEStronglyMeasurable F volume := by
    have h1 : Continuous (dbar v₀) := continuous_dbar hv₀
    exact (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ (hsm z).ne' :
      Continuous F).aestronglyMeasurable
  have hVm : AEStronglyMeasurable V volume := by
    have := hv₀.continuous
    exact (show Continuous V by fun_prop).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G volume :=
    (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ (hsm z).ne' :
      Continuous G).aestronglyMeasurable
  simp only [eV, eF]
  rw [← eLpNorm_two_sq V hVm, ← eLpNorm_two_sq F hFm]
  set X := eLpNorm V 2 volume with hX
  set Y := eLpNorm F 2 volume
  rcases eq_or_ne Y ∞ with hYt | hYt
  · rw [hYt, ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hA (pow_pos (sub_pos.2 ha1) 2))).ne']
    exact le_top
  have hXt : X ≠ ∞ := by
    have hle : X ≤ ENNReal.ofReal (Real.exp B) *
        eLpNorm (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hVm (.of_forall fun z ↦ ?_) 2
      simp only [hV]
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_mul_exp_add_le _ _ ((le_abs_self _).trans (hB z))
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv₀2.eLpNorm_lt_top)).ne
  -- Hörmander's solution for the data `∂̄w`
  have hGY : eLpNorm G 2 volume ≤ Y + ENNReal.ofReal (a / Real.sqrt A) * X :=
    eLpNorm_dbar_data_le hφ hψ hm hm0 hA ha hgrad hv₀
  have hGt : eLpNorm G 2 volume < ∞ :=
    hGY.trans_lt (ENNReal.add_lt_top.2 ⟨hYt.lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hXt.lt_top⟩)
  obtain ⟨v, hsolv, hv⟩ := hsol (dbar w) hgc.aestronglyMeasurable (by
    simp only [eG]
    rw [← eLpNorm_two_sq G hGm]
    exact ENNReal.pow_lt_top hGt)
  simp only [eG] at hv
  rw [← eLpNorm_two_sq G hGm] at hv
  -- orthogonality
  have hXv : X ^ 2 ≤ ENNReal.ofReal A * eLpNorm G 2 volume ^ 2 := by
    rw [hX, eLpNorm_two_sq V hVm]
    exact (lintegral_le_of_isWeakDbarSol_dbar_data hφ hψ hB hv₀ hv₀2 horth hsolv
      (hv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hGt)))).trans hv
  -- absorption
  refine sq_le_of_le_add_mul hXt hYt hA.le ha ha1 ?_
  have h2 : X ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm G 2 volume := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hXv.trans_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hA.le]
  refine h2.trans ((mul_le_mul_right hGY _).trans_eq ?_)
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hA).ne']

/-- The properties of the truncations `ψ_N = N (1 - e^{-ψ/N})`, `N ≥ 1`, of a subharmonic `ψ ≥ 0`
with `16 |∂ψ|² ≤ ∂∂̄Φ`: they are bounded by `N` and by `ψ`, `|∂ψ_N| ≤ |∂ψ|`, and
`∂∂̄(2Φ + 2ψ_N) ≥ ∂∂̄Φ`. -/
private theorem trunc_properties {Φ ψ : ℂ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hψ : ContDiff ℝ 2 ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψs : ∀ z, 0 ≤ ddbar ψ z)
    (hgrad : ∀ z, 16 * ‖dz (cplx ψ) z‖ ^ 2 ≤ ddbar Φ z) {N : ℝ} (hN : 1 ≤ N) {ψN : ℂ → ℝ}
    (hψN : ψN = fun z ↦ N * (1 - Real.exp (-(ψ z / N)))) :
    ContDiff ℝ 2 ψN ∧ (∀ z, |ψN z| ≤ N) ∧ (∀ z, ψN z ≤ ψ z) ∧
      (∀ z, ‖dz (cplx ψN) z‖ ≤ ‖dz (cplx ψ) z‖) ∧
        ∀ z, ddbar Φ z ≤ ddbar (fun w ↦ 2 * Φ w + 2 * ψN w) z := by
  have hN0 : 0 < N := by linarith
  have hC : ContDiff ℝ 2 ψN := by
    rw [hψN]
    exact contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (hψ.div_const N).neg))
  have hexp1 (z : ℂ) : Real.exp (-(ψ z / N)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (hψ0 z) hN0.le))
  have h0 (z : ℂ) : 0 ≤ ψN z := by
    rw [hψN]; exact mul_nonneg hN0.le (sub_nonneg.2 (hexp1 z))
  have hleN (z : ℂ) : ψN z ≤ N := by
    have := mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos (-(ψ z / N))).le) hN0.le
    simpa [hψN] using this
  refine ⟨hC, fun z ↦ (abs_of_nonneg (h0 z)).trans_le (hleN z), fun z ↦ ?_, fun z ↦ ?_,
    fun z ↦ ?_⟩
  · have h1 : 1 - Real.exp (-(ψ z / N)) ≤ ψ z / N := by
      linarith [Real.add_one_le_exp (-(ψ z / N))]
    have := mul_le_mul_of_nonneg_left h1 hN0.le
    rw [mul_div_cancel₀ _ hN0.ne'] at this
    simpa only [hψN] using this
  · have hF : HasDerivAt (fun t ↦ N * (1 - Real.exp (-(t / N))))
        (Real.exp (-(ψ z / N))) (ψ z) := by
      have := ((((hasDerivAt_id (ψ z)).div_const N).neg.exp).const_sub 1).const_mul N
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply, id]
      field_simp
    rw [hψN, dz_cplx_comp (hψ.differentiable two_ne_zero z) hF, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hexp1 z)
  · rw [ddbar_add (contDiff_const.mul hΦ).contDiffAt (contDiff_const.mul hC).contDiffAt,
      ddbar_const_mul, ddbar_const_mul, hψN, ddbar_trunc hψ hN0]
    have h1 : ‖dz (cplx ψ) z‖ ^ 2 / N ≤ ‖dz (cplx ψ) z‖ ^ 2 := div_le_self (sq_nonneg _) hN
    have h2 : -‖dz (cplx ψ) z‖ ^ 2 ≤
        Real.exp (-(ψ z / N)) * (ddbar ψ z - ‖dz (cplx ψ) z‖ ^ 2 / N) := by
      have h3 := mul_nonneg (Real.exp_pos (-(ψ z / N))).le (hψs z)
      have h4 := mul_le_mul (hexp1 z) h1 (by positivity) zero_le_one
      rw [mul_sub]
      linarith
    linarith [sq_nonneg ‖dz (cplx ψ) z‖, hgrad z]

/-- The form of Theorem 3.5 that is used: `ψ ≥ 0` is subharmonic of class `C²`, perhaps unbounded,
`Φ` is a regular weight with `|φ - Φ| ≤ B`, and `16 e^{4B} |∂ψ|² ≤ ∂∂̄Φ`. -/
theorem berndtsson {φ Φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hΦ : ContDiff ℝ 2 Φ)
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψs : ∀ z, 0 ≤ ddbar ψ z) {B : ℝ}
    (hB : ∀ z, |φ z - Φ z| ≤ B) (hΦ0 : ∀ z, 0 < ddbar Φ z)
    (hgrad : ∀ z, 16 * Real.exp (4 * B) * ‖dz (cplx ψ) z‖ ^ 2 ≤ ddbar Φ z)
    {v₀ : ℂ → ℂ} (hv₀ : ContDiff ℝ 1 v₀)
    (hv₀2 : MemLp (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (horth : ∀ h, MemFock φ 2 h → ∫ z, v₀ z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * B)) *
        ∫⁻ z, ENNReal.ofReal (‖dbar v₀ z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z + 2 * ψ z)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm : Continuous (ddbar Φ) :=
    continuousOn_univ.1 (continuousOn_ddbar isOpen_univ hΦ.contDiffOn)
  have h4B : 1 ≤ Real.exp (4 * B) := Real.one_le_exp (by linarith)
  have hgrad' (z : ℂ) : 16 * ‖dz (cplx ψ) z‖ ^ 2 ≤ ddbar Φ z := by
    refine le_trans ?_ (hgrad z)
    gcongr
    linarith
  -- the estimate for the truncations of `ψ`
  have key (N : ℝ) (hN : 1 ≤ N) :
      ∫⁻ z, ENNReal.ofReal (‖v₀ z‖ ^ 2 *
          Real.exp (-2 * φ z + 2 * (N * (1 - Real.exp (-(ψ z / N)))))) ≤
        ENNReal.ofReal (4 * Real.exp (4 * B)) *
          ∫⁻ z, ENNReal.ofReal (‖dbar v₀ z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z + 2 * ψ z)) := by
    set ψN : ℂ → ℝ := fun z ↦ N * (1 - Real.exp (-(ψ z / N))) with hψN
    obtain ⟨hC, hb, hleψ, hdz, hdd⟩ := trunc_properties hΦ hψ hψ0 hψs hgrad' hN hψN
    have hgradN (z : ℂ) :
        4 * Real.exp (4 * B) * ‖dz (cplx ψN) z‖ ^ 2 ≤ (1 / 2) ^ 2 * ddbar Φ z := by
      have : 4 * Real.exp (4 * B) * ‖dz (cplx ψN) z‖ ^ 2 ≤
          4 * Real.exp (4 * B) * ‖dz (cplx ψ) z‖ ^ 2 := by
        gcongr
        exact hdz z
      linarith [hgrad z]
    have h := berndtsson_of_bounded (a := 1 / 2) hφ (hC.of_le one_le_two) hb hm hΦ0
      (Real.exp_pos (4 * B)) (by norm_num) (by norm_num) hgradN
      (exists_solution_of_ddbar_le hΦ hC hB hΦ0 hm hdd) hv₀ hv₀2 horth
    have hc : Real.exp (4 * B) / (1 - 1 / 2) ^ 2 = 4 * Real.exp (4 * B) := by ring
    rw [hc] at h
    refine h.trans (mul_le_mul_right (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_) _)
    have := hΦ0 z
    gcongr
    exact hleψ z
  -- Fatou
  set f : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z +
    2 * (((n : ℝ) + 1) * (1 - Real.exp (-(ψ z / ((n : ℝ) + 1)))))))
  have hfm (n : ℕ) : Measurable (f n) := by
    have := hv₀.continuous
    have := hψ.continuous
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  have hlim (z : ℂ) : liminf (fun n ↦ f n z) atTop =
      ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)) :=
    (ENNReal.tendsto_ofReal (((tendsto_trunc.const_mul 2).const_add
      (-2 * φ z)).rexp.const_mul _)).liminf_eq
  rw [← lintegral_congr hlim]
  refine (lintegral_liminf_le hfm).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall fun n ↦ ?_))
  exact key _ (le_add_of_nonneg_left n.cast_nonneg)

end WeightedFock
