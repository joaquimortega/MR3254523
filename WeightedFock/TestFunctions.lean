/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel

/-!
# The canonical solutions `u_w = conj(z - w) k_w`

This file proves that `u_w` is the canonical solution of `∂̄u = k_w`, that `‖u_w e^{-φ}‖₂ ≃ ρ(w)`,
that `u_a` and `u_b` are almost orthogonal when `a` and `b` are far apart in the scale of `ρ`, and
that every sequence which tends to `∞` has a subsequence whose points are far apart in this sense.

These are the facts used in J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman
kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910, to show that `ρ → 0` is
necessary in Theorem 1.3 and that the operator of Proposition 1.4 is never compact.

## Implementation notes

* Orthogonality of `u_w` to `F²_φ` is proved by showing `P u_w = 0`. To see that
  `z ↦ (z - w) K(z, b)` belongs to `F²_φ` we write `z - w = (z - b) + (b - w)`, so that the two
  terms are controlled by `‖u_b‖` and `‖k_b‖`.
* The lower bound of `‖u_w‖` takes the value `k_w(w)` from `le_norm_normKernel`, instead of
  `|k_w(w)|² = K(w, w)` and Proposition 2.10.
* In `exists_subseq_far` the recursive choice is `exists_seq_of_forall_finset_exists`.
* NOTEBOOK: the paper prints `⟨u_j, k_w⟩ = ⟨(z - z_j) k_{z_j}, k_w⟩ = 0`; the middle term is in
  general not zero (it is a multiple of `(w - z_j) k_{z_j}(w)`). The correct identity is
  `⟨u_j, k_w⟩ = ⟨k_{z_j}, (z - z_j) k_w⟩ = 0`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The function `u_w(z) = conj(z - w) k_w(z)`. -/
def testSolution (K : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  conj (z - w) * normKernel K w z

/-- `|u_w(z)| = |z - w| |k_w(z)|`. -/
private lemma norm_testSolution (K : ℂ → ℂ → ℂ) (w z : ℂ) :
    ‖testSolution K w z‖ = dist z w * ‖normKernel K w z‖ := by
  rw [testSolution, norm_mul, RCLike.norm_conj, dist_eq_norm]

/-- `u_w` is continuous. -/
private lemma continuous_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) : Continuous (testSolution K w) :=
  (continuous_conj.comp (continuous_id.sub continuous_const)).mul
    (memFock_normKernel hφ hK w).1.1.continuous

/-- `u_w e^{-φ}` is continuous. -/
private lemma continuous_testSolution_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    Continuous fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ) := by
  have hφc : Continuous φ := hφ.continuous
  exact (continuous_testSolution hφ hK w).mul
    (continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))

private lemma enorm_mul_exp_sq (φ : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) :
    ‖u z * (Real.exp (-φ z) : ℂ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul]
  congr 3
  push_cast
  ring

/-- The `L²` norm of `u e^{-φ}` on a set, from the integral of `|u|² e^{-2φ}`. -/
private lemma eLpNorm_two_eq {φ : ℂ → ℝ} {u : ℂ → ℂ} {ν : Measure ℂ}
    (hu : AEStronglyMeasurable (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) ν) :
    eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 ν =
      (∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) ∂ν) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat]
  simp only [enorm_mul_exp_sq]

/-- `(B²)^{1/2} = B` in `ℝ≥0∞`. -/
private lemma ofReal_sq_rpow_half {B : ℝ} (hB : 0 ≤ B) :
    ENNReal.ofReal (B ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal B := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hB]

/-- If `∫ |F|² ≤ B²` then the `L²` norm of `F` is at most `B`. -/
theorem eLpNorm_two_le_of_lintegral_sq {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {F : α → ℂ} (hF : AEStronglyMeasurable F ν) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal (B ^ 2)) :
    eLpNorm F 2 ν ≤ ENNReal.ofReal B := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
    ENNReal.toReal_ofNat, ← ofReal_sq_rpow_half hB]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- `eLpNorm_two_le_of_lintegral_sq` for `u e^{-φ}`. -/
private lemma eLpNorm_two_le {φ : ℂ → ℝ} {u : ℂ → ℂ} {ν : Measure ℂ}
    (hu : AEStronglyMeasurable (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) ν) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * φ z)) ∂ν ≤ ENNReal.ofReal (B ^ 2)) :
    eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 ν ≤ ENNReal.ofReal B :=
  eLpNorm_two_le_of_lintegral_sq hu hB (by simpa only [enorm_mul_exp_sq] using h)

/-- `∫_S |u_w|² e^{-2φ}` is bounded by an integral against `dσ`. -/
private lemma exists_setLIntegral_testSolution_le (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ w, ∀ S : Set ℂ, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (‖testSolution K w z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal (C ^ 2) *
            ∫⁻ z in S, ENNReal.ofReal (dist z w ^ (2 : ℝ) *
              Real.exp (-(2 * phiDist μ z w ^ ε))) ∂sigmaMeasure μ := by
  obtain ⟨C, ε, hC, hε, -, h⟩ := norm_normKernel_le Cd
  refine ⟨C, ε, hC, hε, fun φ μ hφ hd K hK w S hS ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρm : Measurable (massRadius μ) := (continuous_massRadius μ).measurable
  have hdm : Measurable fun z ↦ phiDist μ z w :=
    ((continuous_phiDist hμ).comp (continuous_id.prodMk continuous_const)).measurable
  have hF : Measurable fun z ↦ ENNReal.ofReal (dist z w ^ (2 : ℝ) *
      Real.exp (-(2 * phiDist μ z w ^ ε))) := by fun_prop
  have hD : Measurable fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) := by fun_prop
  rw [sigmaMeasure, restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul _ hD hF,
    ← lintegral_const_mul _ (hD.mul hF)]
  refine lintegral_mono fun z ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk := pow_le_pow_left₀ (norm_nonneg _) (h φ μ hφ hd K hK w z) 2
  have he : Real.exp (φ z) ^ 2 * Real.exp (-2 * φ z) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have he' : Real.exp (-phiDist μ z w ^ ε) ^ 2 = Real.exp (-(2 * phiDist μ z w ^ ε)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [norm_testSolution, Real.rpow_two, mul_pow]
  calc dist z w ^ 2 * ‖normKernel K w z‖ ^ 2 * Real.exp (-2 * φ z)
      ≤ dist z w ^ 2 * (C * (massRadius μ z)⁻¹ * Real.exp (φ z) *
          Real.exp (-phiDist μ z w ^ ε)) ^ 2 * Real.exp (-2 * φ z) := by gcongr
    _ = C ^ 2 * ((massRadius μ z ^ 2)⁻¹ * (dist z w ^ 2 *
          Real.exp (-(2 * phiDist μ z w ^ ε)))) *
          (Real.exp (φ z) ^ 2 * Real.exp (-2 * φ z)) := by
        rw [← he', ← inv_pow]
        ring
    _ = _ := by rw [he, mul_one]

/-- `∫ |u_w|² e^{-2φ} ≤ B² ρ(w)²`. -/
private lemma exists_lintegral_testSolution_le (Cd : ℝ≥0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ w,
        ∫⁻ z, ENNReal.ofReal (‖testSolution K w z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal ((B * massRadius μ w) ^ 2) := by
  obtain ⟨C, ε, hC, hε, h⟩ := exists_setLIntegral_testSolution_le Cd
  obtain ⟨C₇, hC₇, h7⟩ := lemma2_7 Cd hε (two_pos : (0 : ℝ) < 2) (zero_le_two : (0 : ℝ) ≤ 2)
  refine ⟨C * Real.sqrt C₇, by positivity, fun φ μ hφ hd K hK w ↦ ?_⟩
  have h1 := h φ μ hφ hd K hK w univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h1
  refine h1.trans ((mul_le_mul_right (h7 μ (hφ.isDoublingMeasure hd) w).2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, Real.sq_sqrt hC₇.le,
    Real.rpow_two, mul_assoc]

/-- `u_w e^{-φ}` is in `L²`. -/
private lemma memLp_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    MemLp (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨B, hB, h⟩ := exists_lintegral_testSolution_le Cd
  have hm : AEStronglyMeasurable (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) volume :=
    (continuous_testSolution_mul hφ hK w).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (eLpNorm_two_le hm (mul_nonneg hB.le (massRadius_nonneg _ _))
    (h φ μ hφ hd K hK w)).trans_lt ENNReal.ofReal_lt_top

/-- The Bergman projection of `u_w` vanishes: `u_w` is orthogonal to the reproducing kernels. -/
private lemma bergmanProj_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w b : ℂ) :
    bergmanProj φ K (testSolution K w) b = 0 := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, hC, hdiag⟩ := proposition2_10 Cd
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos b
  have hKb : (Real.sqrt ‖K b b‖ : ℂ) ≠ 0 := by
    have : 0 < ‖K b b‖ := lt_of_lt_of_le (by positivity) (hdiag φ μ hφ hd K hK b).1
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have hsymm : ∀ z ζ, conj (K z ζ) = K ζ z := hK.conj_symm
  have hk := (memFock_normKernel hφ hK b).1
  set f : ℂ → ℂ := fun z ↦ (z - w) * K z b with hf
  have hKz : ∀ z, K z b = (Real.sqrt ‖K b b‖ : ℂ) * normKernel K b z := fun z ↦ by
    rw [normKernel, mul_div_cancel₀ _ hKb]
  have h1 : MemLp (fun z ↦ (z - b) * normKernel K b z * (Real.exp (-φ z) : ℂ)) 2 volume := by
    have hφc : Continuous φ := hφ.continuous
    have hm : Continuous fun z ↦ (z - b) * normKernel K b z * (Real.exp (-φ z) : ℂ) :=
      ((continuous_id.sub continuous_const).mul hk.1.continuous).mul
        (continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg))
    refine (memLp_testSolution hφ hK b).congr_norm hm.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    simp only [testSolution, norm_mul, RCLike.norm_conj]
  have hfF : MemFock φ 2 f := by
    refine ⟨?_, ?_⟩
    · have : f = fun z ↦ (z - w) * ((Real.sqrt ‖K b b‖ : ℂ) * normKernel K b z) := by
        funext z
        rw [hf, ← hKz]
      rw [this]
      exact (differentiable_id.sub_const w).mul (hk.1.const_mul _)
    · have h2 := (h1.add (hk.2.const_mul (b - w))).const_mul (Real.sqrt ‖K b b‖ : ℂ)
      refine h2.ae_eq (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, hf, hKz z]
      ring
  have hrep := hK.reproducing f hfF w
  have h0 : f w = 0 := by simp [hf]
  rw [h0] at hrep
  have key : conj (bergmanProj φ K (testSolution K w) b) = 0 := by
    have : ∀ ζ, conj (K b ζ * testSolution K w ζ * (Real.exp (-2 * φ ζ) : ℂ)) =
        f ζ * K w ζ * (Real.exp (-2 * φ ζ) : ℂ) / (Real.sqrt ‖K w w‖ : ℂ) := fun ζ ↦ by
      simp only [testSolution, normKernel, map_mul, map_div₀, conj_conj, conj_ofReal, hsymm, hf]
      ring
    rw [bergmanProj, ← integral_conj]
    simp only [this]
    rw [integral_div, ← hrep, zero_div]
  exact (map_eq_zero _).1 key

/-- `u_w` is the canonical solution of `∂̄u = k_w`. -/
theorem isCanonicalSolution_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    IsCanonicalSolution φ (normKernel K w) (testSolution K w) := by
  have hφc : Continuous φ := hφ.continuous
  have hk := (memFock_normKernel hφ hK w).1
  rw [isCanonicalSolution_iff hφc]
  refine ⟨?_, memLp_testSolution hφ hK w, fun h hh ↦ ?_⟩
  · have hc : ContDiff ℝ 1 fun z : ℂ ↦ conj (z - w) :=
      conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)
    have h1 := isWeakDbarSol_of_contDiffOn isOpen_univ hc.contDiffOn
    have h2 : dbar (fun z : ℂ ↦ conj (z - w)) = fun _ ↦ 1 := by
      funext z
      have hd : HasFDerivAt (fun z : ℂ ↦ conj (z - w))
          (conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ ℂ)) z :=
        conjCLE.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const w)
      simp only [dbar, hd.fderiv, ContinuousLinearMap.comp_id, ContinuousLinearEquiv.coe_coe,
        conjCLE_apply, map_one, conj_I, mul_neg, I_mul_I, neg_neg]
      norm_num
    have h3 := h1.mul_of_differentiableOn isOpen_univ hk.1.differentiableOn
    rw [h2] at h3
    simp only [mul_one] at h3
    have h4 : testSolution K w = fun z ↦ normKernel K w z * conj (z - w) := by
      funext z
      rw [testSolution, mul_comm]
    rw [h4]
    exact h3
  · have := hK.integral_sub_bergmanProj_mul_conj hφc (memLp_testSolution hφ hK w) hh
    simpa only [bergmanProj_testSolution hφ hK, sub_zero] using this

/-- The lower bound `∫ |u_w|² e^{-2φ} ≥ L² ρ(w)²`: the value `|k_w(w)|² e^{-2φ(w)} ≥ c² ρ(w)⁻²` is
controlled by the mean of `|k_w|² e^{-2φ}` over the annulus `ρ(w)/2 ≤ |z - w| < ρ(w)`, where
`|u_w| ≥ ρ(w) |k_w| / 2`. -/
private lemma exists_le_lintegral_testSolution (Cd : ℝ≥0) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ w,
        ENNReal.ofReal ((L * massRadius μ w) ^ 2) ≤
          ∫⁻ z, ENNReal.ofReal (‖testSolution K w z‖ ^ 2 * Real.exp (-2 * φ z)) := by
  obtain ⟨C₈, hC₈, h8⟩ := lemma2_8c Cd one_pos (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, c, hr, hc, hlow⟩ := le_norm_normKernel Cd
  set L : ℝ := c / (2 * Real.sqrt C₈) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L, hL0, fun φ μ hφ hd K hK w ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos w
  set A : Set ℂ := rhoBall μ w 1 \ rhoBall μ w (1 / 2) with hA
  have h1 := h8 φ μ hφ hd (normKernel K w) w
    (memFock_normKernel hφ hK w).1.1.differentiableOn
  rw [← hA] at h1
  have h2 : (c / massRadius μ w) ^ 2 ≤ ‖normKernel K w w‖ ^ 2 * Real.exp (-2 * φ w) := by
    have h3 := hlow φ μ hφ hd K hK w w (by rw [dist_self]; positivity)
    have h4 : c / massRadius μ w ≤ ‖normKernel K w w‖ * Real.exp (-φ w) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv]
      exact h3
    refine (pow_le_pow_left₀ (by positivity) h4 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have h5 : ENNReal.ofReal (massRadius μ w ^ 2 / 4) *
      ∫⁻ z in A, ENNReal.ofReal (‖normKernel K w z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
        ∫⁻ z, ENNReal.ofReal (‖testSolution K w z‖ ^ 2 * Real.exp (-2 * φ z)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
      fun z hz ↦ ?_) (setLIntegral_le_lintegral A _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz' : massRadius μ w / 2 ≤ dist z w := by
      have := hz.2
      rw [rhoBall, mem_ball, not_lt] at this
      linarith
    rw [norm_testSolution, mul_pow, mul_assoc,
      show massRadius μ w ^ 2 / 4 = (massRadius μ w / 2) ^ 2 by ring]
    gcongr
  refine le_trans ?_ h5
  have h6 := (ENNReal.ofReal_le_ofReal h2).trans h1
  have h7 : (L * massRadius μ w) ^ 2 = massRadius μ w ^ 2 / 4 *
      ((c / massRadius μ w) ^ 2 / (C₈ / massRadius μ w ^ 2)) := by
    have hsq := Real.sq_sqrt hC₈.le
    rw [hL]
    field_simp
    rw [hsq]
    ring
  rw [h7, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul' h6

/-- `‖u_w‖ ≃ ρ(w)` in `L²(e^{-2φ})`. -/
theorem eLpNorm_testSolution (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        ENNReal.ofReal (C⁻¹ * massRadius μ w) ≤
            eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume ∧
          eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
            ENNReal.ofReal (C * massRadius μ w) := by
  obtain ⟨B, hB, hup⟩ := exists_lintegral_testSolution_le Cd
  obtain ⟨L, hL0, hlow⟩ := exists_le_lintegral_testSolution Cd
  refine ⟨max B L⁻¹, lt_max_of_lt_left hB, fun φ μ hφ hd K hK w ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos w
  have hm : AEStronglyMeasurable (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) volume :=
    (continuous_testSolution_mul hφ hK w).aestronglyMeasurable
  refine ⟨?_, (eLpNorm_two_le hm (by positivity) (hup φ μ hφ hd K hK w)).trans
    (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))⟩
  have hCL : (max B L⁻¹)⁻¹ ≤ L := inv_le_of_inv_le₀ hL0 (le_max_right _ _)
  refine (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCL hρ.le)).trans ?_
  rw [eLpNorm_two_eq hm, ← ofReal_sq_rpow_half (by positivity : 0 ≤ L * massRadius μ w)]
  exact ENNReal.rpow_le_rpow (hlow φ μ hφ hd K hK w) (by norm_num)

/-- Outside a large disc of centre `w`, in the scale of `ρ(w)`, the norm of `u_w` is a small
multiple of `ρ(w)`. -/
private lemma exists_eLpNorm_testSolution_compl_le (Cd : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2
          (volume.restrict (rhoBall μ w r)ᶜ) ≤ ENNReal.ofReal (η * massRadius μ w) := by
  obtain ⟨C, ε, hC, hε, hS⟩ := exists_setLIntegral_testSolution_le Cd
  obtain ⟨r, hr, htail⟩ := lemma2_7_tail Cd hε (two_pos : (0 : ℝ) < 2)
    (zero_le_two : (0 : ℝ) ≤ 2) (η := (η / C) ^ 2) (by positivity)
  refine ⟨r, one_pos.trans_le hr, fun φ μ hφ hd K hK w ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos w
  refine eLpNorm_two_le (continuous_testSolution_mul hφ hK w).aestronglyMeasurable
    (by positivity) ?_
  have hms : MeasurableSet (rhoBall μ w r)ᶜ := measurableSet_ball.compl
  refine (hS φ μ hφ hd K hK w _ hms).trans ((mul_le_mul_right (htail μ hμ w) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
  congr 1
  field_simp

/-- `u_a` and `u_b` are almost orthogonal if `a` and `b` are far from each other. -/
theorem norm_inner_testSolution_le (Cd : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ a b, R * massRadius μ a ≤ dist a b →
        R * massRadius μ b ≤ dist a b →
          ‖∫ z, testSolution K a z * conj (testSolution K b z) * (Real.exp (-2 * φ z) : ℂ)‖ ≤
            η * (massRadius μ a * massRadius μ b) := by
  obtain ⟨B, hB, hup⟩ := exists_lintegral_testSolution_le Cd
  obtain ⟨r, hr, htail⟩ := exists_eLpNorm_testSolution_compl_le Cd
    (η := η / (2 * B)) (by positivity)
  refine ⟨2 * r, mul_pos two_pos hr, fun φ μ hφ hd K hK a b ha hb ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set g : ℂ → ℂ → ℂ := fun w z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ) with hg
  have hm : ∀ w (ν : Measure ℂ), AEStronglyMeasurable (g w) ν := fun w ν ↦
    (continuous_testSolution_mul hφ hK w).aestronglyMeasurable
  have hfull : ∀ w, eLpNorm (g w) 2 volume ≤ ENNReal.ofReal (B * massRadius μ w) := fun w ↦
    eLpNorm_two_le (hm w _) (mul_nonneg hB.le (massRadius_nonneg _ _)) (hup φ μ hφ hd K hK w)
  -- Cauchy–Schwarz on a set
  have hCS : ∀ (a b : ℂ) (S : Set ℂ), ∫⁻ z in S, ‖g a z‖ₑ * ‖g b z‖ₑ ≤
      eLpNorm (g a) 2 (volume.restrict S) * eLpNorm (g b) 2 (volume.restrict S) := fun a b S ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hm a _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hm b _),
      ENNReal.toReal_ofNat]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      (hm a _).eNorm (hm b _).eNorm
  have hcover : (univ : Set ℂ) ⊆ (rhoBall μ a r)ᶜ ∪ (rhoBall μ b r)ᶜ := fun z _ ↦ by
    rw [← compl_inter]
    rintro ⟨h1, h2⟩
    rw [rhoBall, mem_ball] at h1 h2
    have := dist_triangle_left a b z
    linarith
  -- each of the two complements contributes at most `η ρ(a) ρ(b) / 2`
  have hout : ∀ v w, ∫⁻ z in (rhoBall μ v r)ᶜ, ‖g v z‖ₑ * ‖g w z‖ₑ ≤
      ENNReal.ofReal (η / 2 * (massRadius μ v * massRadius μ w)) := fun v w ↦ by
    have hρv := hμ.massRadius_pos v
    refine (hCS v w _).trans ((mul_le_mul' (htail φ μ hφ hd K hK v)
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hfull w))).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hpt : ∀ z, ‖testSolution K a z * conj (testSolution K b z) *
      (Real.exp (-2 * φ z) : ℂ)‖ₑ = ‖g a z‖ₑ * ‖g b z‖ₑ := fun z ↦ by
    have he : Real.exp (-2 * φ z) = Real.exp (-φ z) * Real.exp (-φ z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hc : ‖conj (testSolution K b z)‖ₑ = ‖testSolution K b z‖ₑ := by
      rw [← ofReal_norm, RCLike.norm_conj, ofReal_norm]
    rw [he, ofReal_mul]
    simp only [hg, eNorm_mul, hc]
    ring
  have hρa := hμ.massRadius_pos a
  have hρb := hμ.massRadius_pos b
  have hB' : ∫⁻ z in (rhoBall μ b r)ᶜ, ‖g a z‖ₑ * ‖g b z‖ₑ ≤
      ENNReal.ofReal (η / 2 * (massRadius μ a * massRadius μ b)) := by
    simpa only [mul_comm ‖g b _‖ₑ, mul_comm (massRadius μ b)] using hout b a
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [hpt]
  rw [← setLIntegral_univ]
  refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add (hout a b) hB').trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- A canonical solution of `∂̄u = f`, where `f = k_w` almost everywhere, is `u_w` almost
everywhere. -/
theorem ae_eq_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {w : ℂ} {f u : ℂ → ℂ}
    (hu : IsCanonicalSolution φ f u) (hf : f =ᵐ[volume] normKernel K w) :
    u =ᵐ[volume] testSolution K w :=
  (hu.congr_ae hf .rfl).ae_eq hφ.continuous
    (isCanonicalSolution_testSolution hφ hK w)

/-- `ρ(z)/|z| → 0`, so a sequence that tends to `∞` has a subsequence whose points are far from each
other in the scale of `ρ`. -/
theorem exists_subseq_far {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (cocompact ℂ)) (R : ℝ) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i j, i ≠ j →
      R * massRadius μ (w (n i)) ≤ dist (w (n i)) (w (n j)) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, a, β, -, -, -, hβ, h5⟩ := remark1_five hμ
  set S : ℝ := max R 0
  have hS0 : 0 ≤ S := le_max_right _ _
  have hwn : Tendsto (fun n ↦ ‖w n‖) atTop atTop := tendsto_norm_cocompact_atTop.comp hw
  have hsmall : ∀ᶠ n in atTop, S * massRadius μ (w n) ≤ ‖w n‖ / 2 := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 - β)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    filter_upwards [(h1.comp hwn).eventually_ge_atTop (2 * S * C₀), hwn.eventually_gt_atTop 1]
      with n hn hn1
    have hpos : 0 < ‖w n‖ := by linarith
    have hsplit : ‖w n‖ ^ (1 - β) * ‖w n‖ ^ β = ‖w n‖ := by
      rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hpos.le β)
    rw [Function.comp_apply, hsplit] at h2
    have h3 := mul_le_mul_of_nonneg_left (h5 _ hn1).2 hS0
    nlinarith only [h2, h3]
  let P : ℕ → ℕ → Prop := fun m n ↦ m < n ∧ S * massRadius μ (w m) ≤ dist (w m) (w n) ∧
    S * massRadius μ (w n) ≤ dist (w m) (w n)
  have hP : ∀ m, ∀ᶠ n in atTop, P m n := fun m ↦ by
    filter_upwards [hsmall, eventually_gt_atTop m,
      hwn.eventually_ge_atTop (2 * ‖w m‖ + 2 * (S * massRadius μ (w m)))] with n h1 h2 h3
    have h4 : ‖w n‖ - ‖w m‖ ≤ dist (w m) (w n) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le _ _
    have h6 : 0 ≤ S * massRadius μ (w m) := mul_nonneg hS0 (massRadius_nonneg _ _)
    have h7 := norm_nonneg (w m)
    exact ⟨h2, by linarith, by linarith⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ i j, i < j → P (n i) (n j) := by
    have key : ∀ s : Finset ℕ, (∀ x ∈ s, True) → ∃ y, True ∧ ∀ x ∈ s, P x y := fun s _ ↦ by
      obtain ⟨y, hy⟩ := ((Finset.eventually_all s).2 fun x _ ↦ hP x).exists
      exact ⟨y, trivial, hy⟩
    obtain ⟨n, -, hn⟩ := exists_seq_of_forall_finset_exists (fun _ ↦ True) P key
    exact ⟨n, fun i j hij ↦ hn i j hij⟩
  refine ⟨n, fun i j hij ↦ (hn i j hij).1, fun i j hij ↦ ?_⟩
  have hR : R * massRadius μ (w (n i)) ≤ S * massRadius μ (w (n i)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (massRadius_nonneg _ _)
  refine hR.trans ?_
  rcases hij.lt_or_gt with h | h
  · exact (hn i j h).2.1
  · rw [dist_comm]
    exact (hn j i h).2.2

end WeightedFock
