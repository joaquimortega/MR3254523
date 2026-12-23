/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.BergmanSpace
public import MarcoMassanedaOrtega.Local
public import MarcoMassanedaOrtega.Appendix

/-!
# Estimates of the Bergman kernel near the diagonal (Lemma 2.8, Propositions 2.10 and 2.11)

We prove the sub-mean-value estimates of Lemma 2.8 for `p = 2`, the size of the Bergman kernel on
the diagonal, `K(z, z) ≃ e^{2φ(z)} / ρ(z)²` (Proposition 2.10), and the two estimates of
Proposition 2.11: `|K(z, ζ)| ≤ C e^{φ(z) + φ(ζ)} / (ρ(z) ρ(ζ))` everywhere, with the reverse
inequality when `|z - ζ| < r ρ(z)`.  These are in Section 2 of J. Marzo and J. Ortega-Cerdà,
*Pointwise estimates for the Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19**
(2009), 890–910.

The lower bound on the diagonal is obtained from the peak functions of `MMO.appendix_peak` and the
extremal property of the kernel; the upper bounds from the sub-mean-value inequality applied to
`K_z`; the lower bound near the diagonal from the small oscillation of `|f| e^{-φ}`.

Lemma 2.8(b), an estimate of the gradient of `|f| e^{-φ}`, is false when `φ` is not smooth
(`φ = |z|^b`, `0 < b < 1`, `f = 1`).  It is replaced by `MMO.oscillation_small`.

## Implementation notes

* NOTEBOOK: Lemma 2.8(b) of the paper is false for a non-smooth weight: `Δ|z|^b = b²|z|^{b-2}` is
  doubling and `|∇e^{-φ}| ≃ |z|^{b-1}` is unbounded at `0`, while the right-hand
  side stays bounded.
* NOTEBOOK: in the proof of Proposition 2.10 of the paper the factor `C c₀²` is missing in front of
  the integral in the first bound (the next line has it), and the exponent needs `M > 1`.
* The integral of the peak function is computed with `integrable_one_add_norm` and a change of
  variables, not with polar coordinates.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-! ### Auxiliary estimates -/

/-- On a subset of `D^R(z)` the measure `σ` is at most `M ρ(z)⁻² dm`. -/
private theorem setLIntegral_sigmaMeasure_le (Cd : ℝ≥0) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (S : Set ℂ),
      MeasurableSet S → S ⊆ rhoBall μ z R → ∀ g : ℂ → ℝ≥0∞,
        ∫⁻ w in S, g w ∂(sigmaMeasure μ) ≤
          ENNReal.ofReal (M / massRadius μ z ^ 2) * ∫⁻ w in S, g w := by
  obtain ⟨A, γ, hA, -, h⟩ := corollary3 Cd
  have hR1 : (0 : ℝ) < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  set B := A * max R 1 ^ γ with hB
  have hB0 : 0 < B := mul_pos (zero_lt_one.trans_le hA) (Real.rpow_pos_of_pos hR1 _)
  refine ⟨B ^ 2, by positivity, fun μ hμ z S hS hSR g ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hle : (sigmaMeasure μ).restrict S ≤
      ENNReal.ofReal (B ^ 2 / massRadius μ z ^ 2) • volume.restrict S := by
    rw [sigmaMeasure, restrict_withDensity hS, ← withDensity_const]
    refine withDensity_mono (ae_restrict_of_forall_mem hS fun w hw ↦ ?_)
    have hρw := hμ.massRadius_pos w
    have hw' : dist z w ≤ max R 1 * massRadius μ z := by
      rw [dist_comm]
      exact (mem_ball.1 (hSR hw)).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hρz.le)
    have h2 := (h μ hμ z w (max R 1) (le_max_right _ _) hw').2
    rw [← hB, div_le_iff₀ hρw] at h2
    refine ENNReal.ofReal_le_ofReal ?_
    calc (massRadius μ w ^ 2)⁻¹ = B ^ 2 / (B * massRadius μ w) ^ 2 := by
          field_simp
      _ ≤ B ^ 2 / massRadius μ z ^ 2 := by gcongr
  calc ∫⁻ w in S, g w ∂(sigmaMeasure μ)
      ≤ ∫⁻ w, g w ∂(ENNReal.ofReal (B ^ 2 / massRadius μ z ^ 2) • volume.restrict S) :=
        lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- `(a e^{-t})² = a² e^{-2t}`. -/
private theorem sq_mul_exp_neg (a t : ℝ) : (a * Real.exp (-t)) ^ 2 = a ^ 2 * Real.exp (-2 * t) := by
  rw [mul_pow, ← Real.exp_natCast_mul]
  ring_nf

/-- The weights `e^{2t}` and `e^{-2t}` cancel. -/
private theorem exp_two_mul_mul_exp_neg (t : ℝ) : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
  rw [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The norm of the weighted function `f e^{-φ}`. -/
private theorem norm_mul_exp_neg (a : ℂ) (t : ℝ) :
    ‖a * (Real.exp (-t) : ℂ)‖ = ‖a‖ * Real.exp (-t) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- The square of an `L²` norm as an integral. -/
private theorem eLpNorm_two_sq {g : ℂ → ℂ} {ν : Measure ℂ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ 2 = ∫⁻ w, ENNReal.ofReal (‖g w‖ ^ 2) ∂ν := by
  rw [TauCeti.eLpNorm_two_sq_eq_lintegral hg]
  exact lintegral_congr fun w ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Lemma 2.8(a)** for `p = 2` and the Lebesgue measure, for a function which is holomorphic only
on `D^r(z)`. -/
theorem lemma2_8a (Cd : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal (C / massRadius μ z ^ 2) *
            ∫⁻ w in rhoBall μ z r, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := by
  obtain ⟨C, hC, h⟩ := lemma19a_pow Cd r hr 2 one_le_two
  obtain ⟨M, hM, hσ⟩ := setLIntegral_sigmaMeasure_le Cd r
  refine ⟨C * M, mul_pos hC hM, fun φ μ hφ hd f z hf ↦ ?_⟩
  have e : ∀ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := fun w ↦ by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), sq_mul_exp_neg]
  have h1 := h φ μ hφ hd f z hf
  simp only [e] at h1
  refine h1.trans ?_
  refine (mul_le_mul_right (hσ μ (hφ.isDoublingMeasure hd) z (rhoBall μ z r)
    measurableSet_ball subset_rfl _) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_div_assoc]

/-- **Lemma 2.8(c)** for `p = 2` and the Lebesgue measure. -/
theorem lemma2_8c (Cd : ℝ≥0) {r s : ℝ} (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal (C / massRadius μ z ^ 2) * ∫⁻ w in rhoBall μ z s \ rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := by
  obtain ⟨C, hC, h⟩ := lemma19c Cd r s hs hrs
  obtain ⟨M, hM, hσ⟩ := setLIntegral_sigmaMeasure_le Cd s
  refine ⟨C ^ 2 * M, by positivity, fun φ μ hφ hd f z hf ↦ ?_⟩
  set S := rhoBall μ z s \ rhoBall μ z r
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hφc : Continuous φ := hφ.continuous
  have hg : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ))
      ((sigmaMeasure μ).restrict S) :=
    ((hf.continuousOn.mul (by fun_prop)).mono sdiff_subset).aestronglyMeasurable hS
  have h1 := pow_le_pow_left (h φ μ hφ hd 2 one_le_two f z hf) 2
  rw [mul_pow, eLpNorm_two_sq hg, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow hC.le, sq_mul_exp_neg] at h1
  simp only [norm_mul_exp_neg, sq_mul_exp_neg] at h1
  refine h1.trans ?_
  refine (mul_le_mul_right (hσ μ (hφ.isDoublingMeasure hd) z S hS sdiff_subset _) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_div_assoc]

/-- `‖K_z‖² = K(z, z)`, as a Lebesgue integral. -/
private theorem lintegral_kernel_sq {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (z : ℂ) :
    ∫⁻ w, ENNReal.ofReal (‖K z w‖ ^ 2 * Real.exp (-2 * φ w)) = ENNReal.ofReal ‖K z z‖ := by
  have h2 := (hK.memFock z).2
  have hi := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have e : (fun w ↦ ‖conj (K z w) * (Real.exp (-φ w) : ℂ)‖ ^ 2) =
      fun w ↦ ‖K z w‖ ^ 2 * Real.exp (-2 * φ w) := by
    funext w
    rw [norm_mul_exp_neg, RCLike.norm_conj, sq_mul_exp_neg]
  rw [e] at hi
  have h0 : 0 ≤ ∫ w, ‖K z w‖ ^ 2 * Real.exp (-2 * φ w) :=
    integral_nonneg fun w ↦ by positivity
  rw [hK.self_eq_integral z, Complex.norm_real, Real.norm_of_nonneg h0,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w ↦ by positivity)]

/-- `∫ (1 + |ζ - η| / ρ)⁻⁴ dm(ζ) = ρ² ∫ (1 + |u|)⁻⁴ dm(u)`, with integrability. -/
private theorem integral_peak (η : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun ζ ↦ (1 + dist ζ η / ρ) ^ (-4 : ℝ)) ∧
      ∫ ζ, (1 + dist ζ η / ρ) ^ (-4 : ℝ) = ρ ^ 2 * ∫ u : ℂ, (1 + ‖u‖) ^ (-4 : ℝ) := by
  have e : (fun ζ ↦ (1 + dist ζ η / ρ) ^ (-4 : ℝ)) =
      fun ζ ↦ (fun x : ℂ ↦ (1 + ‖ρ⁻¹ • x‖) ^ (-4 : ℝ)) (ζ - η) := by
    funext ζ
    simp only [dist_eq_norm, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
  have hi : Integrable fun u : ℂ ↦ (1 + ‖u‖) ^ (-4 : ℝ) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  rw [e]
  refine ⟨(hi.comp_smul (inv_ne_zero hρ.ne')).comp_sub_right η, ?_⟩
  rw [integral_sub_right_eq_self (fun x : ℂ ↦ (1 + ‖ρ⁻¹ • x‖) ^ (-4 : ℝ)) η,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun u : ℂ ↦ (1 + ‖u‖) ^ (-4 : ℝ)) hρ.le,
    Complex.finrank_real_complex, smul_eq_mul]

/-- The bound `|K(z, ζ)|² e^{-2φ(ζ)} ≤ C ρ(ζ)⁻² K(z, z)`. -/
private theorem norm_kernel_sq_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤ C / massRadius μ ζ ^ 2 * ‖K z z‖ := by
  obtain ⟨C, hC, h⟩ := lemma2_8a Cd one_pos
  refine ⟨C, hC, fun φ μ hφ hd K hK z ζ ↦ ?_⟩
  have h1 := h φ μ hφ hd _ ζ (hK.memFock z).1.differentiableOn
  simp only [RCLike.norm_conj] at h1
  have h2 := h1.trans (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_kernel_sq hK z)) _)
  have h0 : 0 ≤ C / massRadius μ ζ ^ 2 := by positivity
  rw [← ENNReal.ofReal_mul h0] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (norm_nonneg _))).1 h2

/-! ### The estimates -/

/-- The lower bound of Proposition 2.10, from the peak functions. -/
private theorem le_norm_kernel_self (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        C⁻¹ * (Real.exp (2 * φ z) / massRadius μ z ^ 2) ≤ ‖K z z‖ := by
  obtain ⟨P₀, hP₀, hpeak⟩ := appendix_peak Cd 2
  set I := max 1 (∫ u : ℂ, (1 + ‖u‖) ^ (-4 : ℝ))
  refine ⟨P₀ ^ 2 * I, by positivity, fun φ μ hφ hd K hK z ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  set ρ := massRadius μ z with hρdef
  have hE := exp_two_mul_mul_exp_neg (φ z)
  -- the lower bound, with the peak function
  obtain ⟨P, hPd, hP1, hPb⟩ := hpeak φ μ hφ hd z
  obtain ⟨hint, hval⟩ := integral_peak z hρ
  have hφc : Continuous φ := hφ.continuous
  have hPc := hPd.continuous
  have hbound : ∀ ζ, ‖P ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤
      P₀ ^ 2 * Real.exp (-2 * φ z) * (1 + dist ζ z / ρ) ^ (-4 : ℝ) := by
    intro ζ
    have hT : 0 < 1 + dist ζ z / ρ := by positivity
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hPb ζ) 2
    rw [← hρdef] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq ?_
    have h4 : ((1 + dist ζ z / ρ) ^ (-2 : ℝ)) ^ 2 = (1 + dist ζ z / ρ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_mul_natCast hT.le]
      norm_num
    have h5 : Real.exp (φ ζ - φ z) ^ 2 * Real.exp (-2 * φ ζ) = Real.exp (-2 * φ z) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      ring_nf
    rw [mul_pow, mul_pow, h4, ← h5]
    ring
  have hsqint : Integrable fun ζ ↦ ‖P ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
    refine (hint.const_mul (P₀ ^ 2 * Real.exp (-2 * φ z))).mono'
      (by fun_prop : Continuous fun ζ ↦ ‖P ζ‖ ^ 2 * Real.exp (-2 * φ ζ)).aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound ζ
  have hPmem : MemFock φ 2 P := by
    have hm : AEStronglyMeasurable (fun ζ ↦ P ζ * (Real.exp (-φ ζ) : ℂ)) volume :=
      (by fun_prop : Continuous fun ζ ↦ P ζ * (Real.exp (-φ ζ) : ℂ)).aestronglyMeasurable
    refine ⟨hPd, (memLp_two_iff_integrable_sq_norm hm).2 ?_⟩
    simpa only [norm_mul_exp_neg, sq_mul_exp_neg] using hsqint
  have hnorm : ∫ ζ, ‖P ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤
      P₀ ^ 2 * I * Real.exp (-2 * φ z) * ρ ^ 2 := by
    refine (integral_mono hsqint (hint.const_mul _) hbound).trans ?_
    rw [integral_const_mul, hval]
    calc P₀ ^ 2 * Real.exp (-2 * φ z) * (ρ ^ 2 * ∫ u : ℂ, (1 + ‖u‖) ^ (-4 : ℝ))
        ≤ P₀ ^ 2 * Real.exp (-2 * φ z) * (ρ ^ 2 * I) := by
          gcongr
          exact le_max_right _ _
      _ = P₀ ^ 2 * I * Real.exp (-2 * φ z) * ρ ^ 2 := by ring
  have h1 : 1 ≤ ‖K z z‖ * (P₀ ^ 2 * I * Real.exp (-2 * φ z) * ρ ^ 2) := by
    have h := hK.norm_sq_le hPmem z
    rw [hP1, norm_one, one_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hD : 0 < P₀ ^ 2 * I := by positivity
  rw [inv_mul_eq_div, div_le_iff₀ hD, div_le_iff₀ (by positivity)]
  calc Real.exp (2 * φ z) = Real.exp (2 * φ z) * 1 := (mul_one _).symm
    _ ≤ Real.exp (2 * φ z) * (‖K z z‖ * (P₀ ^ 2 * I * Real.exp (-2 * φ z) * ρ ^ 2)) := by
        gcongr
    _ = ‖K z z‖ * (P₀ ^ 2 * I) * ρ ^ 2 * (Real.exp (2 * φ z) * Real.exp (-2 * φ z)) := by
        ring
    _ = ‖K z z‖ * (P₀ ^ 2 * I) * ρ ^ 2 := by rw [hE, mul_one]
/-- **Proposition 2.10**: `K(z, z) ≃ e^{2φ(z)} / ρ(z)²`. -/
theorem proposition2_10 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        C⁻¹ * (Real.exp (2 * φ z) / massRadius μ z ^ 2) ≤ ‖K z z‖ ∧
          ‖K z z‖ ≤ C * (Real.exp (2 * φ z) / massRadius μ z ^ 2) := by
  obtain ⟨C₀, hC₀, hlow⟩ := le_norm_kernel_self Cd
  obtain ⟨C, hC, hsq⟩ := norm_kernel_sq_le Cd
  refine ⟨max C C₀, lt_max_of_lt_left hC, fun φ μ hφ hd K hK z ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos z
  have hlowz := hlow φ μ hφ hd K hK z
  set ρ := massRadius μ z with hρdef
  have hE := exp_two_mul_mul_exp_neg (φ z)
  have hX : 0 < Real.exp (2 * φ z) / ρ ^ 2 := by positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₀ (le_max_right _ _))
    hX.le) hlowz, le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)⟩
  -- the upper bound, from the estimate at `ζ = z`
  have hpos : 0 < ‖K z z‖ := lt_of_lt_of_le (mul_pos (inv_pos.2 hC₀) hX) hlowz
  have h2 := hsq φ μ hφ hd K hK z z
  rw [← hρdef, sq, mul_assoc, mul_comm (C / ρ ^ 2)] at h2
  have h3 := le_of_mul_le_mul_left h2 hpos
  calc ‖K z z‖ = ‖K z z‖ * Real.exp (-2 * φ z) * Real.exp (2 * φ z) := by
        rw [mul_assoc, mul_comm (Real.exp (-2 * φ z)), hE, mul_one]
    _ ≤ C / ρ ^ 2 * Real.exp (2 * φ z) := by gcongr
    _ = C * (Real.exp (2 * φ z) / ρ ^ 2) := by ring

/-- **Proposition 2.11**, the coarse estimate (8). -/
theorem proposition2_11 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) := by
  obtain ⟨C, hC, hsq⟩ := norm_kernel_sq_le Cd
  obtain ⟨C₁, -, hdiag⟩ := proposition2_10 Cd
  refine ⟨max C C₁, lt_max_of_lt_left hC, fun φ μ hφ hd K hK z ζ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hz := hμ.massRadius_pos z
  have hζ := hμ.massRadius_pos ζ
  set M := max C C₁
  have hM0 : 0 < M := lt_max_of_lt_left hC
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hE : Real.exp (-2 * φ ζ) * Real.exp (2 * φ ζ) = 1 :=
    (mul_comm _ _).trans (exp_two_mul_mul_exp_neg _)
  have hE2 : Real.exp (φ z + φ ζ) ^ 2 = Real.exp (2 * φ z) * Real.exp (2 * φ ζ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    ring_nf
  calc ‖K z ζ‖ ^ 2 = ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) * Real.exp (2 * φ ζ) := by
        rw [mul_assoc, hE, mul_one]
    _ ≤ C / massRadius μ ζ ^ 2 * ‖K z z‖ * Real.exp (2 * φ ζ) :=
        mul_le_mul_of_nonneg_right (hsq φ μ hφ hd K hK z ζ) (Real.exp_nonneg _)
    _ ≤ M / massRadius μ ζ ^ 2 * (M * (Real.exp (2 * φ z) / massRadius μ z ^ 2)) *
          Real.exp (2 * φ ζ) := by
        gcongr
        · exact le_max_left _ _
        · exact (hdiag φ μ hφ hd K hK z).2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = (M * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ))) ^ 2 := by
        rw [mul_pow, div_pow, hE2]
        field_simp

/-- Near the diagonal `|K(z, ζ)| e^{-φ(ζ)}` is at least a constant times `e^{φ(z)} / ρ(z)²`. -/
private theorem le_norm_kernel_mul_exp_neg (Cd : ℝ≥0) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ z ζ, dist ζ z ≤ δ * massRadius μ z →
        c * (Real.exp (φ z) / massRadius μ z ^ 2) ≤ ‖K z ζ‖ * Real.exp (-φ ζ) := by
  obtain ⟨C, hC, hdiag⟩ := proposition2_10 Cd
  obtain ⟨M, hM, hσ⟩ := setLIntegral_sigmaMeasure_le Cd 1
  set B := Real.sqrt (M * C) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (mul_pos hM hC)
  set ε := C⁻¹ / (2 * B) with hε
  obtain ⟨δ, hδ, hosc⟩ := oscillation_small Cd 1 one_pos ε (by positivity)
  refine ⟨δ, C⁻¹ / 2, hδ, by positivity, fun φ μ hφ hd K hK z ζ hdist ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hz := hμ.massRadius_pos z
  set ρ := massRadius μ z
  have hφc : Continuous φ := hφ.continuous
  set f : ℂ → ℂ := fun w ↦ conj (K z w) with hf
  have hfd : Differentiable ℂ f := (hK.memFock z).1
  have hfc := hfd.continuous
  have hg : Continuous fun w ↦ f w * (Real.exp (-φ w) : ℂ) := by fun_prop
  set N := eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) 2
    ((sigmaMeasure μ).restrict (rhoBall μ z 1)) with hNdef
  -- the norm of `K_z` on `D(z)`
  have hN : N ≤ ENNReal.ofReal (B * (Real.exp (φ z) / ρ ^ 2)) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [hNdef, eLpNorm_two_sq hg.aestronglyMeasurable, ← ENNReal.ofReal_pow (by positivity)]
    simp only [norm_mul_exp_neg, sq_mul_exp_neg, hf, RCLike.norm_conj]
    refine (hσ μ hμ z _ (show MeasurableSet (rhoBall μ z 1) from measurableSet_ball)
      subset_rfl _).trans ?_
    refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_kernel_sq hK z)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc M / ρ ^ 2 * ‖K z z‖ ≤ M / ρ ^ 2 * (C * (Real.exp (2 * φ z) / ρ ^ 2)) := by
          gcongr
          exact (hdiag φ μ hφ hd K hK z).2
      _ = (B * (Real.exp (φ z) / ρ ^ 2)) ^ 2 := by
          rw [mul_pow, div_pow, hB, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
            Nat.cast_ofNat]
          ring
  have h1 := (hosc φ μ hφ hd 2 one_le_two f z hfd.differentiableOn ζ hdist).trans
    (mul_le_mul_right hN _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : ε * (B * (Real.exp (φ z) / ρ ^ 2)) = C⁻¹ / 2 * (Real.exp (φ z) / ρ ^ 2) := by
    rw [hε]
    field_simp
  have h3 : C⁻¹ * (Real.exp (φ z) / ρ ^ 2) ≤ ‖f z‖ * Real.exp (-φ z) := by
    have h := mul_le_mul_of_nonneg_right (hdiag φ μ hφ hd K hK z).1 (Real.exp_nonneg (-φ z))
    have e : Real.exp (2 * φ z) * Real.exp (-φ z) = Real.exp (φ z) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hf, RCLike.norm_conj]
    refine le_trans (le_of_eq ?_) h
    rw [← e]
    ring
  have h5 := (abs_le.1 (h1.trans_eq h2)).1
  have h6 : ‖f ζ‖ = ‖K z ζ‖ := RCLike.norm_conj _
  rw [h6] at h5
  linarith
/-- **Proposition 2.11**, the lower estimate (9) near the diagonal. -/
theorem proposition2_11_lower (Cd : ℝ≥0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ K, IsBergmanKernel φ K → ∀ z ζ, dist z ζ < r * massRadius μ z →
        c * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) ≤ ‖K z ζ‖ := by
  obtain ⟨δ, c, hδ, hc, hnear⟩ := le_norm_kernel_mul_exp_neg Cd
  obtain ⟨A, γ, hA, -, hcor⟩ := corollary3 Cd
  refine ⟨min δ 1, c / A, lt_min hδ one_pos, by positivity,
    fun φ μ hφ hd K hK z ζ hzζ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hz := hμ.massRadius_pos z
  have hζ := hμ.massRadius_pos ζ
  have hdist : dist ζ z ≤ δ * massRadius μ z := by
    rw [dist_comm]
    exact hzζ.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hz.le)
  have h4 := hnear φ μ hφ hd K hK z ζ hdist
  set ρ := massRadius μ z
  -- comparison of the radii
  have hρζ : ρ ≤ A * massRadius μ ζ := by
    have hd1 : dist z ζ ≤ 1 * massRadius μ z :=
      hzζ.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hz.le)
    have h := (hcor μ hμ z ζ 1 le_rfl hd1).2
    rwa [Real.one_rpow, mul_one, div_le_iff₀ hζ] at h
  have hE : Real.exp (-φ ζ) * Real.exp (φ ζ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc c / A * (Real.exp (φ z + φ ζ) / (ρ * massRadius μ ζ))
      = c * (Real.exp (φ z) / (ρ * (A * massRadius μ ζ))) * Real.exp (φ ζ) := by
        rw [Real.exp_add]
        field_simp
    _ ≤ c * (Real.exp (φ z) / ρ ^ 2) * Real.exp (φ ζ) := by
        rw [sq]
        gcongr
    _ ≤ ‖K z ζ‖ * Real.exp (-φ ζ) * Real.exp (φ ζ) := by gcongr
    _ = ‖K z ζ‖ := by rw [mul_assoc, hE, mul_one]

end WeightedFock
