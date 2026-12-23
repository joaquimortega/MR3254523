/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel.Growth

/-!
# The Bergman projection of admissible data and the identity `C = G - P G`

For the second part of Theorem 1.2 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the
Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009).  Let `f` be admissible and
`v = kernelOp φ G f`, where `G` satisfies `HasKernelBound`.  Then `v` is admissible
(`isAdmissible_kernelOp`), its Bergman projection `P v` converges at every point and solves
`∂̄(P v) = 0` (`integrable_bergmanProj`, `isWeakDbarSol_bergmanProj`), and
`kernelOp φ (canonicalKernel φ K G) f = v - P v` almost everywhere
(`kernelOp_canonicalKernel_ae`).

Each statement is an application of Fubini's theorem or of dominated convergence, with the decay of
`G` and `K` against the weights `(1 + |ξ|)^{-N}` from `CanonicalKernel.Growth`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {K G : ℂ → ℂ → ℂ} {C ε : ℝ} {f g : ℂ → ℂ}

/-- The double integral of `|G(ξ, ζ) f(ζ)| e^{-φ(ζ)}` against a large negative power of
`1 + |ξ|` converges. -/
private theorem exists_integrable_weight_prod (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hε : 0 < ε)
    (hG : HasKernelBound μ C ε G) (hf : IsAdmissible φ f) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ N, N₀ ≤ N → Integrable
      (fun p : ℂ × ℂ ↦ (1 + ‖p.1‖) ^ (-N) * (‖G p.1 p.2‖ * (‖f p.2‖ * Real.exp (-φ p.2))))
      (volume.prod volume) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have h := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨M, hM0, hM⟩ := hf.exists_integrable hφc
  obtain ⟨N₀, C', hN₀, -, H⟩ := exists_lintegral_weight_kernel_le h hC hε hG hM0
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hfm := hf.aestronglyMeasurable hφc
  have hGm : Measurable fun p : ℂ × ℂ ↦ G p.1 p.2 := hG.measurable
  have hm : AEStronglyMeasurable
      (fun p : ℂ × ℂ ↦ (1 + ‖p.1‖) ^ (-N) * (‖G p.1 p.2‖ * (‖f p.2‖ * Real.exp (-φ p.2))))
      (volume.prod volume) := by
    refine ((continuous_one_add_norm_rpow _).comp continuous_fst).aestronglyMeasurable.mul
      (hGm.norm.aestronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_))
    · exact hfm.norm.comp_snd
    · exact (Real.continuous_exp.comp (hφc.comp continuous_snd).neg).aestronglyMeasurable
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ by positivity)).2 ?_⟩
  rw [lintegral_prod_symm _ hm.aemeasurable.ennreal_ofReal]
  have hint : Integrable fun ζ ↦ C' * (‖f ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M)) :=
    (hM M le_rfl).const_mul C'
  refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) hint.lintegral_lt_top
  have e : ∀ ξ : ℂ, ENNReal.ofReal
      ((1 + ‖ξ‖) ^ (-N) * (‖G ξ ζ‖ * (‖f ζ‖ * Real.exp (-φ ζ)))) =
      ENNReal.ofReal (‖f ζ‖ * Real.exp (-φ ζ)) *
        ENNReal.ofReal ((1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖) := by
    intro ξ
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖) ≤
      ENNReal.ofReal (C' * (1 + ‖ζ‖) ^ (-M)) :=
    le_trans (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (appendix_one_add_rpow_neg_le (norm_nonneg _) hN)
        (norm_nonneg _))) (H ζ)
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- `|kernelOp φ G f| e^{-φ}` is bounded by the integral of the norm. -/
private theorem norm_kernelOp_mul_exp_le (φ : ℂ → ℝ) (G : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (ξ : ℂ) :
    ‖kernelOp φ G f ξ‖ * Real.exp (-φ ξ) ≤ ∫ ζ, ‖G ξ ζ‖ * (‖f ζ‖ * Real.exp (-φ ζ)) := by
  have e : ∀ ζ, ‖(Real.exp (φ ξ - φ ζ) : ℂ) * G ξ ζ * f ζ‖ =
      Real.exp (φ ξ) * (‖G ξ ζ‖ * (‖f ζ‖ * Real.exp (-φ ζ))) := by
    intro ζ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      sub_eq_add_neg, Real.exp_add]
    ring
  have h := norm_integral_le_integral_norm (μ := volume)
    fun ζ ↦ (Real.exp (φ ξ - φ ζ) : ℂ) * G ξ ζ * f ζ
  simp only [e, integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- `kernelOp φ G f` is admissible if `f` is. -/
theorem isAdmissible_kernelOp (hφ : IsDoublingWeight φ μ) (hC : 0 < C) (hε : 0 < ε)
    (hG : HasKernelBound μ C ε G) (hf : IsAdmissible φ f) :
    IsAdmissible φ (kernelOp φ G f) := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨N, -, H⟩ := exists_integrable_weight_prod hφ hC hε hG hf
  have hm := (integrable_kernelOp hφ hε hG hf).2.2.aestronglyMeasurable
  have hint := (H N le_rfl).integral_prod_left
  simp only [integral_const_mul] at hint
  refine isAdmissible_of_integrable hφc hm (M := N) (hint.mono' ?_ (.of_forall fun ξ ↦ ?_))
  · exact aestronglyMeasurable_norm_mul_weight hφc hm N
  · rw [Real.norm_of_nonneg (by positivity), mul_comm ((1 + ‖ξ‖) ^ (-N))]
    exact mul_le_mul_of_nonneg_right (norm_kernelOp_mul_exp_le φ G f ξ) (by positivity)

private theorem norm_bergman_integrand (φ : ℂ → ℝ) (a b : ℂ) (ξ : ℂ) :
    ‖a * b * (Real.exp (-2 * φ ξ) : ℂ)‖ =
      (‖a‖ * Real.exp (-φ ξ)) * (‖b‖ * Real.exp (-φ ξ)) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -2 * φ ξ = -φ ξ + -φ ξ by ring, Real.exp_add]
  ring

/-- For admissible `g` the integral of the Bergman projection converges at every point. -/
theorem integrable_bergmanProj (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : IsAdmissible φ g) (z : ℂ) :
    Integrable fun ξ ↦ K z ξ * g ξ * (Real.exp (-2 * φ ξ) : ℂ) := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨N, hN, H⟩ := hg.exists_integrable hφc
  obtain ⟨B, -, -, hB⟩ := exists_norm_bergmanKernel_le hφ hK hN
  have hKc : Continuous fun ξ ↦ K z ξ :=
    (hK.continuous hφc).comp (continuous_const.prodMk continuous_id)
  refine ((H N le_rfl).const_mul (B z)).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (hKc.aestronglyMeasurable.mul (hg.aestronglyMeasurable hφc)).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hφc))).aestronglyMeasurable
  · rw [norm_bergman_integrand]
    refine (mul_le_mul_of_nonneg_right (hB z ξ) (by positivity)).trans_eq ?_
    ring

/-- The Bergman projection of admissible data solves `∂̄h = 0`. -/
theorem isWeakDbarSol_bergmanProj (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hg : IsAdmissible φ g) : IsWeakDbarSol univ (bergmanProj φ K g) 0 := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨N, hN, H⟩ := hg.exists_integrable hφc
  obtain ⟨B, hBc, -, hB⟩ := exists_norm_bergmanKernel_le hφ hK hN
  have hgm := hg.aestronglyMeasurable hφc
  have hKc := hK.continuous hφc
  have hec : Continuous fun ξ ↦ (Real.exp (-2 * φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hφc))
  set w : ℂ → ℝ := fun ξ ↦ ‖g ξ‖ * Real.exp (-φ ξ) * (1 + ‖ξ‖) ^ (-N) with hw
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ by positivity
  have hbound : ∀ z ξ, ‖K z ξ * g ξ * (Real.exp (-2 * φ ξ) : ℂ)‖ ≤ B z * w ξ := by
    intro z ξ
    rw [norm_bergman_integrand]
    refine (mul_le_mul_of_nonneg_right (hB z ξ) (by positivity)).trans_eq ?_
    rw [hw]
    ring
  have hcont : Continuous (bergmanProj φ K g) := by
    refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun ξ ↦ (B z₀ + 1) * w ξ)
      (.of_forall fun z ↦ (integrable_bergmanProj hφ hK hg z).aestronglyMeasurable) ?_
      ((H N le_rfl).const_mul _) (.of_forall fun ξ ↦ ?_)
    · filter_upwards [hBc.continuousAt.eventually_lt_const (lt_add_one (B z₀))] with z hz
      exact .of_forall fun ξ ↦ (hbound z ξ).trans (mul_le_mul_of_nonneg_right hz.le (hw0 ξ))
    · exact (((hKc.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
        continuous_const).continuousAt
  refine ⟨hcont.locallyIntegrable.locallyIntegrableOn _, locallyIntegrableOn_zero,
    fun α hα hc _ ↦ ?_⟩
  have hdc : Continuous (dbar α) := continuous_dbar (hα.of_le (by exact_mod_cast le_top))
  have hds : HasCompactSupport (dbar α) := hasCompactSupport_dbar hc
  let F : ℂ → ℂ → ℂ := fun z ξ ↦ K z ξ * g ξ * (Real.exp (-2 * φ ξ) : ℂ) * dbar α z
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable fun z ↦ B z * ‖dbar α z‖ :=
      (hBc.mul hdc.norm).integrable_of_hasCompactSupport hds.norm.mul_left
    refine (h1.mul_prod (H N le_rfl)).mono' ?_ (.of_forall fun p ↦ ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_
      · exact hKc.aestronglyMeasurable.mul hgm.comp_snd
      · exact (hec.comp continuous_snd).aestronglyMeasurable
      · exact (hdc.comp continuous_fst).aestronglyMeasurable
    · change ‖K p.1 p.2 * g p.2 * (Real.exp (-2 * φ p.2) : ℂ) * dbar α p.1‖ ≤
        B p.1 * ‖dbar α p.1‖ * w p.2
      rw [norm_mul, mul_right_comm (B p.1)]
      exact mul_le_mul_of_nonneg_right (hbound _ _) (norm_nonneg _)
  have hentire : ∀ ξ, Differentiable ℂ fun z ↦ K z ξ := by
    intro ξ
    have h1 := (hK.memFock ξ).1
    simpa only [hK.conj_symm] using h1
  have hzero : ∀ ξ, ∫ z, F z ξ = 0 := by
    intro ξ
    have h1 := ((hentire ξ).differentiableOn.isWeakDbarSol_zero isOpen_univ).2.2 α hα hc
      (subset_univ _)
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h1
    have e : ∀ z, F z ξ = (g ξ * (Real.exp (-2 * φ ξ) : ℂ)) * (K z ξ * dbar α z) :=
      fun z ↦ by simp only [F]; ring
    simp only [e, integral_const_mul, h1, mul_zero]
  have e : ∀ z, bergmanProj φ K g z * dbar α z = ∫ ξ, F z ξ := fun z ↦
    (integral_mul_const _ _).symm
  simp only [e, Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  rw [integral_integral_swap hF]
  simp only [hzero, integral_zero]

/-- The kernel `C` is `G` minus its Bergman projection: for admissible `f`,
`kernelOp φ C f = v - P v` almost everywhere, where `v = kernelOp φ G f`. -/
theorem kernelOp_canonicalKernel_ae (hφ : IsDoublingWeight φ μ) (hK : IsBergmanKernel φ K)
    (hC : 0 < C) (hε : 0 < ε) (hG : HasKernelBound μ C ε G) (hf : IsAdmissible φ f) :
    kernelOp φ (canonicalKernel φ K G) f =ᵐ[volume]
      fun z ↦ kernelOp φ G f z - bergmanProj φ K (kernelOp φ G f) z := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨N, hN, H⟩ := exists_integrable_weight_prod hφ hC hε hG hf
  obtain ⟨B, -, -, hB⟩ := exists_norm_bergmanKernel_le hφ hK hN
  have hfm := hf.aestronglyMeasurable hφc
  have hKc := hK.continuous hφc
  have hGm : Measurable fun p : ℂ × ℂ ↦ G p.1 p.2 := hG.measurable
  have hec : Continuous fun ξ ↦ (Real.exp (-φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  filter_upwards [(integrable_kernelOp hφ hε hG hf).2.1] with z hz
  let F : ℂ → ℂ → ℂ := fun ξ ζ ↦
    K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ) * ((Real.exp (-φ ζ) : ℂ) * f ζ)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((H N le_rfl).const_mul (B z)).mono' ?_ (.of_forall fun p ↦ ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_
      · exact (hKc.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
          hGm.aestronglyMeasurable
      · exact (hec.comp continuous_fst).aestronglyMeasurable
      · exact (hec.comp continuous_snd).aestronglyMeasurable.mul hfm.comp_snd
    · change ‖F p.1 p.2‖ ≤
        B z * ((1 + ‖p.1‖) ^ (-N) * (‖G p.1 p.2‖ * (‖f p.2‖ * Real.exp (-φ p.2))))
      have e : ‖F p.1 p.2‖ = (‖K z p.1‖ * Real.exp (-φ p.1)) *
          (‖G p.1 p.2‖ * (‖f p.2‖ * Real.exp (-φ p.2))) := by
        simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        ring
      rw [e, ← mul_assoc (B z)]
      exact mul_le_mul_of_nonneg_right (hB z p.1) (by positivity)
  have key : ∀ ζ, (Real.exp (φ z - φ ζ) : ℂ) * canonicalKernel φ K G z ζ * f ζ =
      (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ - ∫ ξ, F ξ ζ := by
    intro ζ
    simp only [F, canonicalKernel, integral_mul_const]
    have e : (Real.exp (φ z - φ ζ) : ℂ) * (Real.exp (-φ z) : ℂ) = (Real.exp (-φ ζ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    rw [← e]
    ring
  have hinner : ∀ ξ, ∫ ζ, F ξ ζ =
      K z ξ * kernelOp φ G f ξ * (Real.exp (-2 * φ ξ) : ℂ) := by
    intro ξ
    rw [kernelOp, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    have e : (Real.exp (-φ ξ) : ℂ) * (Real.exp (-φ ζ) : ℂ) =
        (Real.exp (φ ξ - φ ζ) : ℂ) * (Real.exp (-2 * φ ξ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination (K z ξ * G ξ ζ * f ζ) * e
  calc kernelOp φ (canonicalKernel φ K G) f z
      = ∫ ζ, ((Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ - ∫ ξ, F ξ ζ) :=
        integral_congr_ae (.of_forall key)
    _ = kernelOp φ G f z - ∫ ζ, ∫ ξ, F ξ ζ := integral_sub hz hF.integral_prod_right
    _ = kernelOp φ G f z - bergmanProj φ K (kernelOp φ G f) z := by
        rw [← integral_integral_swap hF]
        simp only [hinner, bergmanProj]

end WeightedFock
