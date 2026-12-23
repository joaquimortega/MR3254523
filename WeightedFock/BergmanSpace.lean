/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import AnalysisToolkit.Complex.WeakDbar

/-!
# The space `F²_φ`, its Bergman kernel and projection, and the canonical solution

For a continuous weight `φ`, `F²_φ` is the space of entire functions in `L²(e^{-2φ} dm)`.  This
file proves that it has a unique Bergman kernel `K` (`existsUnique_isBergmanKernel`), which is
hermitian and continuous, that the Bergman projection `bergmanProj` given by `K` is the orthogonal
projection of `L²(e^{-2φ} dm)` onto `F²_φ`, and that the canonical solution of `∂̄u = f` is the
solution which is orthogonal to `F²_φ` (`isCanonicalSolution_iff`).  See the introduction of
J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. 19 (2009).

The space `F²_φ` is identified with the weighted Bergman space of Tau Ceti on the whole plane, which
is a reproducing kernel Hilbert space: this gives the kernel and the projection.  The dictionary
between `L²(fockMeasure φ)` and `u e^{-φ} ∈ L²(dm)` is `memLp_fockMeasure_iff`,
`eLpNorm_fockMeasure`, `integral_fockMeasure` and `inner_toLp_fockMeasure`.  Weyl's lemma shows that
two solutions of the same equation differ by an entire function.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

variable {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ}

/-! ### The dictionary between `L²(e^{-2φ} dm)` and `u e^{-φ} ∈ L²(dm)` -/

private theorem exp_neg_mul_exp_neg (z : ℂ) :
    (Real.exp (-φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = (Real.exp (-2 * φ z) : ℂ) := by
  rw [← ofReal_mul, ← Real.exp_add]; ring_nf

private theorem mul_conj_exp (f g : ℂ → ℂ) (z : ℂ) :
    (f z * (Real.exp (-φ z) : ℂ)) * conj (g z * (Real.exp (-φ z) : ℂ)) =
      f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ) := by
  rw [map_mul, conj_ofReal, ← exp_neg_mul_exp_neg]; ring

/-- `|c e^s|² = |c|² e^{2s}` for a complex number `c` and a real number `s`. -/
theorem norm_mul_ofReal_exp_sq (c : ℂ) (s : ℝ) :
    ‖c * (Real.exp s : ℂ)‖ ^ 2 = ‖c‖ ^ 2 * Real.exp (2 * s) := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
  norm_num

private theorem norm_mul_exp_sq (f : ℂ → ℂ) (z : ℂ) :
    ‖f z * (Real.exp (-φ z) : ℂ)‖ ^ 2 = ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by
  rw [norm_mul_ofReal_exp_sq]; ring_nf

/-- `f \bar g e^{-2φ}` is integrable if `f e^{-φ}` and `g e^{-φ}` are square integrable. -/
theorem integrable_mul_conj_exp {f g : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    Integrable fun z ↦ f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ) :=
  (hf.integrable_mul hg.star).congr (.of_forall fun z ↦ mul_conj_exp f g z)

/-- `e^{-2φ} dm` is absolutely continuous with respect to Lebesgue measure. -/
theorem fockMeasure_absolutelyContinuous (φ : ℂ → ℝ) : fockMeasure φ ≪ volume :=
  withDensity_absolutelyContinuous _ _

private theorem measurable_fockDensity (hφ : Continuous φ) :
    Measurable fun z ↦ ENNReal.ofReal (Real.exp (-2 * φ z)) := by fun_prop

/-- Lebesgue measure is absolutely continuous with respect to `e^{-2φ} dm`. -/
theorem volume_absolutelyContinuous_fockMeasure (hφ : Continuous φ) :
    volume ≪ fockMeasure φ :=
  withDensity_absolutelyContinuous' (measurable_fockDensity hφ).aemeasurable
    (.of_forall fun _ ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

/-- `∫ F e^{-2φ} dm` is the integral of `F` against `fockMeasure φ`. -/
theorem integral_fockMeasure (hφ : Continuous φ) (F : ℂ → ℂ) :
    ∫ z, F z ∂fockMeasure φ = ∫ z, F z * (Real.exp (-2 * φ z) : ℂ) := by
  rw [fockMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_fockDensity hφ)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, real_smul, mul_comm]

/-- A function is a.e. strongly measurable for `e^{-2φ} dm` iff `g e^{-φ}` is so for `dm`. -/
theorem aestronglyMeasurable_fockMeasure_iff (hφ : Continuous φ) {g : ℂ → ℂ} :
    AEStronglyMeasurable g (fockMeasure φ) ↔
      AEStronglyMeasurable (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) volume := by
  have he : Continuous fun z ↦ (Real.exp (-φ z) : ℂ) := by fun_prop
  have he' : Continuous fun z ↦ (Real.exp (φ z) : ℂ) := by fun_prop
  constructor
  · intro h
    exact (h.mono_ac (volume_absolutelyContinuous_fockMeasure hφ)).mul he.aestronglyMeasurable
  · intro h
    refine ((h.mul he'.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)).mono_ac
      (fockMeasure_absolutelyContinuous φ)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
      mul_one]

/-- The `L²(e^{-2φ} dm)` norm of `g` is the `L²(dm)` norm of `g e^{-φ}`. -/
theorem eLpNorm_fockMeasure (hφ : Continuous φ) (g : ℂ → ℂ) :
    eLpNorm g 2 (fockMeasure φ) = eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  by_cases hg : AEStronglyMeasurable g (fockMeasure φ)
  · have hg' := (aestronglyMeasurable_fockMeasure_iff hφ).1 hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg']
    congr 1
    rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_fockDensity hφ) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul_exp_sq, mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  · rw [eLpNorm_of_not_aestronglyMeasurable hg,
      eLpNorm_of_not_aestronglyMeasurable (mt (aestronglyMeasurable_fockMeasure_iff hφ).2 hg)]

/-- `g ∈ L²(e^{-2φ} dm)` iff `g e^{-φ} ∈ L²(dm)`. -/
theorem memLp_fockMeasure_iff (hφ : Continuous φ) {g : ℂ → ℂ} :
    MemLp g 2 (fockMeasure φ) ↔
      MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_fockMeasure hφ]

/-- `F²_φ` consists of the entire functions in `L²(e^{-2φ} dm)`. -/
theorem memFock_two_iff (hφ : Continuous φ) {f : ℂ → ℂ} :
    MemFock φ 2 f ↔ Differentiable ℂ f ∧ MemLp f 2 (fockMeasure φ) := by
  rw [MemFock, memLp_fockMeasure_iff hφ]

/-- The inner product of `L²(e^{-2φ} dm)`, written as an integral against `dm`. -/
theorem inner_toLp_fockMeasure (hφ : Continuous φ) {f g : ℂ → ℂ}
    (hf : MemLp f 2 (fockMeasure φ)) (hg : MemLp g 2 (fockMeasure φ)) :
    inner ℂ (hf.toLp f) (hg.toLp g) =
      ∫ z, g z * conj (f z) * (Real.exp (-2 * φ z) : ℂ) := by
  rw [L2.inner_def, ← integral_fockMeasure hφ fun z ↦ g z * conj (f z)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- `e^{-2φ} dm` is a Bergman measure on `ℂ` for continuous `φ`. -/
theorem isBergmanMeasure_fockMeasure (hφ : Continuous φ) :
    TauCeti.IsBergmanMeasure ⊤ (fockMeasure φ) := by
  have h : fockMeasure φ =
      TauCeti.weightedAreaMeasure ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ)
        fun z ↦ Real.exp (-2 * φ z) := by
    rw [TauCeti.weightedAreaMeasure_eq_withDensity, TopologicalSpace.Opens.coe_top,
      Measure.restrict_univ, fockMeasure]
  rw [h]
  exact TauCeti.isBergmanMeasure_weightedAreaMeasure (by fun_prop) fun _ _ ↦ Real.exp_pos _

/-! ### The Bergman space as a reproducing kernel Hilbert space -/

/-- `F²_φ` as a closed subspace of `L²(e^{-2φ} dm)`. -/
local notation "H" φ => TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure φ)

private theorem differentiable_representative (u : H φ) :
    Differentiable ℂ (TauCeti.WeightedBergmanSpace.representative u) :=
  differentiableOn_univ.1 (TauCeti.WeightedBergmanSpace.differentiableOn_representative u)

private theorem memFock_representative (hφ : Continuous φ) (u : H φ) :
    MemFock φ 2 (TauCeti.WeightedBergmanSpace.representative u) :=
  (memFock_two_iff hφ).2 ⟨differentiable_representative u,
    (Lp.memLp (u : Lp ℂ 2 (fockMeasure φ))).ae_eq
      (TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative u)⟩

/-- An entire function in `L²(e^{-2φ} dm)` defines an element of the Bergman space `F²_φ`. -/
theorem MemFock.toLp_mem_weightedBergmanSpace {h : ℂ → ℂ}
    (hh : MemFock φ 2 h) (hh' : MemLp h 2 (fockMeasure φ)) :
    hh'.toLp h ∈ H φ :=
  (TauCeti.mem_weightedBergmanSpace_iff _ _ _).2 ⟨h, hh.1.differentiableOn, hh'.coeFn_toLp⟩

private theorem toLp_representative (u : H φ)
    (hu : MemLp (TauCeti.WeightedBergmanSpace.representative u) 2 (fockMeasure φ)) :
    hu.toLp _ = (u : Lp ℂ 2 (fockMeasure φ)) :=
  Lp.ext (hu.coeFn_toLp.trans
    (TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative u).symm)

/-- The kernel given by the reproducing kernel Hilbert space structure of `F²_φ`. -/
private theorem isBergmanKernel_rkhs (hφ : Continuous φ)
    [TauCeti.IsBergmanMeasure ⊤ (fockMeasure φ)] :
    IsBergmanKernel φ fun z ζ ↦
      conj (TauCeti.WeightedBergmanSpace.representative (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1) ζ) where
  memFock z := by
    simpa only [conj_conj] using
      memFock_representative hφ (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1)
  reproducing f hf z := by
    obtain ⟨hd, hm⟩ := (memFock_two_iff hφ).1 hf
    have hd' : DifferentiableOn ℂ f (⊤ : TopologicalSpace.Opens ℂ) := hd.differentiableOn
    have h := TauCeti.WeightedBergmanSpace.kerFun_one_inner (μ := fockMeasure φ) ⟨z, trivial⟩
      (TauCeti.WeightedBergmanSpace.of f hd' hm)
    rw [TauCeti.WeightedBergmanSpace.representative_of f hd' hm (TopologicalSpace.Opens.mem_top z),
      Submodule.coe_inner, L2.inner_def] at h
    rw [← h, ← integral_fockMeasure hφ fun ζ ↦
      f ζ * conj (TauCeti.WeightedBergmanSpace.representative (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1) ζ)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.WeightedBergmanSpace.coeFn_of f hd' hm,
      TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative
        (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1)] with ζ h1 h2
    rw [h1, h2, RCLike.inner_apply]

/-- **The Bergman kernel exists and is unique.** -/
theorem existsUnique_isBergmanKernel (hφ : Continuous φ) : ∃! K, IsBergmanKernel φ K := by
  have := isBergmanMeasure_fockMeasure hφ
  refine ⟨_, isBergmanKernel_rkhs hφ, fun K hK ↦ ?_⟩
  set K' := fun z ζ ↦
    conj (TauCeti.WeightedBergmanSpace.representative (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1) ζ)
  have hK' : IsBergmanKernel φ K' := isBergmanKernel_rkhs hφ
  funext z ζ
  set h := fun w ↦ conj (K z w) - conj (K' z w) with hh
  have hhF : MemFock φ 2 h := by
    refine ⟨(hK.memFock z).1.sub (hK'.memFock z).1, ?_⟩
    simpa only [hh, sub_mul, Pi.sub_def] using (hK.memFock z).2.sub (hK'.memFock z).2
  have key : ∫ w, h w * conj (h w) * (Real.exp (-2 * φ w) : ℂ) = 0 := by
    have i1 := integrable_mul_conj_exp hhF.2 (hK.memFock z).2
    have i2 := integrable_mul_conj_exp hhF.2 (hK'.memFock z).2
    simp only [conj_conj] at i1 i2
    have e : (fun w ↦ h w * conj (h w) * (Real.exp (-2 * φ w) : ℂ)) = fun w ↦
        h w * K z w * (Real.exp (-2 * φ w) : ℂ) -
          h w * K' z w * (Real.exp (-2 * φ w) : ℂ) := by
      funext w
      simp only [hh, map_sub, conj_conj]; ring
    rw [e, integral_sub i1 i2, ← hK.reproducing h hhF z, ← hK'.reproducing h hhF z, sub_self]
  have hm := (memFock_two_iff hφ).1 hhF
  have h0 : hm.2.toLp h = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_toLp_fockMeasure hφ]
    exact key
  have hae : h =ᵐ[volume] 0 :=
    (volume_absolutelyContinuous_fockMeasure hφ).ae_eq
      ((MemLp.toLp_eq_toLp_iff hm.2 MemLp.zero).1 (h0.trans (MemLp.toLp_zero _).symm))
  have h1 : h = 0 := (Continuous.ae_eq_iff_eq volume hm.1.continuous continuous_const).1 hae
  exact (starRingEnd ℂ).injective (sub_eq_zero.1 (congrFun h1 ζ))

/-- `K(ζ, z) = conj K(z, ζ)`. -/
theorem IsBergmanKernel.conj_symm (hK : IsBergmanKernel φ K) (z ζ : ℂ) :
    conj (K z ζ) = K ζ z := by
  have h1 := hK.reproducing _ (hK.memFock z) ζ
  have h2 := hK.reproducing _ (hK.memFock ζ) z
  rw [← conj_conj (K ζ z), h2, ← integral_conj, h1]
  congr 1; ext w
  simp only [map_mul, conj_conj, conj_ofReal]; ring

/-- The Bergman kernel is the reproducing kernel of the Hilbert space `F²_φ`. -/
private theorem IsBergmanKernel.eq_conj_representative (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) [TauCeti.IsBergmanMeasure ⊤ (fockMeasure φ)] (z ζ : ℂ) :
    K z ζ =
      conj (TauCeti.WeightedBergmanSpace.representative (RKHS.kerFun (H φ) ⟨z, trivial⟩ 1) ζ) :=
  congrFun₂ ((existsUnique_isBergmanKernel hφ).unique hK (isBergmanKernel_rkhs hφ)) z ζ

/-- The Bergman kernel is jointly continuous. -/
theorem IsBergmanKernel.continuous (hφ : Continuous φ) (hK : IsBergmanKernel φ K) :
    Continuous (Function.uncurry K) := by
  have := isBergmanMeasure_fockMeasure hφ
  have e : Function.uncurry K = fun p : ℂ × ℂ ↦
      RKHS.kernel (H φ) ⟨p.1, trivial⟩ ⟨p.2, trivial⟩ 1 := by
    funext ⟨z, ζ⟩
    rw [Function.uncurry_apply_pair, ← hK.conj_symm ζ z, hK.eq_conj_representative hφ, conj_conj]
    exact TauCeti.WeightedBergmanSpace.representative_kerFun (μ := fockMeasure φ) ⟨z, trivial⟩
      ⟨ζ, trivial⟩
  rw [e]
  have hi : Continuous fun p : ℂ × ℂ ↦
      ((⟨p.1, trivial⟩ : (⊤ : TopologicalSpace.Opens ℂ)),
        (⟨p.2, trivial⟩ : (⊤ : TopologicalSpace.Opens ℂ))) := by fun_prop
  exact (TauCeti.WeightedBergmanSpace.continuous_kernel.comp hi).clm_apply continuous_const

/-- `K(z, z) = ‖K_z‖² = ∫ |K(z, ζ)|² e^{-2φ(ζ)} dm(ζ)`; in particular it is real and `≥ 0`. -/
theorem IsBergmanKernel.self_eq_integral (hK : IsBergmanKernel φ K) (z : ℂ) :
    K z z = ((∫ ζ, ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) : ℝ) : ℂ) := by
  have h1 := hK.reproducing _ (hK.memFock z) z
  rw [hK.conj_symm] at h1
  rw [h1, ← integral_complex_ofReal]
  congr 1; ext w
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- `|f(z)|² ≤ K(z, z) ‖f‖²` for `f ∈ F²_φ`. -/
theorem IsBergmanKernel.norm_sq_le (hK : IsBergmanKernel φ K) {f : ℂ → ℂ} (hf : MemFock φ 2 f)
    (z : ℂ) : ‖f z‖ ^ 2 ≤ ‖K z z‖ * ∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
  set a := fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ with ha
  set b := fun ζ ↦ ‖conj (K z ζ) * (Real.exp (-φ ζ) : ℂ)‖ with hb
  have ea : ∫ ζ, a ζ ^ (2 : ℝ) = ∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
    simp only [ha, Real.rpow_two, norm_mul_exp_sq]
  have eb : ∫ ζ, b ζ ^ (2 : ℝ) = ‖K z z‖ := by
    have : ∫ ζ, b ζ ^ (2 : ℝ) = ∫ ζ, ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
      simp only [hb, Real.rpow_two, norm_mul_exp_sq fun ζ ↦ conj (K z ζ), RCLike.norm_conj]
    rw [this, hK.self_eq_integral z, norm_real, Real.norm_of_nonneg]
    exact integral_nonneg fun _ ↦ by positivity
  have hle : ‖f z‖ ≤ ∫ ζ, a ζ * b ζ := by
    rw [hK.reproducing f hf z]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ζ ↦ ?_))
    simp only [ha, hb, ← exp_neg_mul_exp_neg, norm_mul, RCLike.norm_conj]
    ring
  have two : ENNReal.ofReal 2 = 2 := by norm_num
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := a) (g := b)
    Real.HolderConjugate.two_two (.of_forall fun _ ↦ norm_nonneg _)
    (.of_forall fun _ ↦ norm_nonneg _) (two ▸ hf.2.norm) (two ▸ (hK.memFock z).2.norm)
  rw [ea, eb, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at holder
  have hI : 0 ≤ ∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := integral_nonneg fun _ ↦ by positivity
  calc ‖f z‖ ^ 2 ≤ (√(∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ)) * √‖K z z‖) ^ 2 := by
        gcongr
        exact hle.trans holder
    _ = ‖K z z‖ * ∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
        rw [mul_pow, Real.sq_sqrt hI, Real.sq_sqrt (norm_nonneg _), mul_comm]

/-- The Bergman projection `P g(z) = ∫ K(z, ζ) g(ζ) e^{-2φ(ζ)} dm(ζ)`. -/
def bergmanProj (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, K z ζ * g ζ * (Real.exp (-2 * φ ζ) : ℂ)

/-- The Bergman projection `P g` of `g ∈ L²(e^{-2φ} dm)` is, at every point, the holomorphic
representative of the orthogonal projection of the class of `g` onto the Bergman space `F²_φ`. -/
theorem IsBergmanKernel.bergmanProj_eq_representative (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) [TauCeti.IsBergmanMeasure ⊤ (fockMeasure φ)] {g : ℂ → ℂ}
    (hg : MemLp g 2 (fockMeasure φ)) :
    bergmanProj φ K g =
      TauCeti.WeightedBergmanSpace.representative ((H φ).orthogonalProjectionOnto (hg.toLp g)) := by
  funext z
  rw [TauCeti.WeightedBergmanSpace.representative_orthogonalProjectionOnto (μ := fockMeasure φ)
      (hg.toLp g) ⟨z, trivial⟩,
    bergmanProj, ← integral_fockMeasure hφ fun ζ ↦ K z ζ * g ζ]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with ζ h
  rw [h, hK.eq_conj_representative hφ]

/-- `P g ∈ F²_φ` for `g ∈ L²(e^{-2φ})`. -/
theorem IsBergmanKernel.memFock_bergmanProj (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {g : ℂ → ℂ} (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    MemFock φ 2 (bergmanProj φ K g) := by
  have := isBergmanMeasure_fockMeasure hφ
  rw [hK.bergmanProj_eq_representative hφ ((memLp_fockMeasure_iff hφ).2 hg)]
  exact memFock_representative hφ _

/-- `g - P g` is orthogonal to `F²_φ`. -/
theorem IsBergmanKernel.integral_sub_bergmanProj_mul_conj (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) {g h : ℂ → ℂ}
    (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) (hh : MemFock φ 2 h) :
    ∫ z, (g z - bergmanProj φ K g z) * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
  have := isBergmanMeasure_fockMeasure hφ
  have hg' := (memLp_fockMeasure_iff hφ).2 hg
  have hh' := ((memFock_two_iff hφ).1 hh).2
  set u := (H φ).orthogonalProjectionOnto (hg'.toLp g) with hu
  have hP := (memFock_two_iff hφ).1 (hK.memFock_bergmanProj hφ hg)
  have hPu : hP.2.toLp _ = (u : Lp ℂ 2 (fockMeasure φ)) := by
    refine Lp.ext (hP.2.coeFn_toLp.trans ?_)
    rw [hK.bergmanProj_eq_representative hφ hg']
    exact (TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative u).symm
  have horth := (H φ).starProjection_inner_eq_zero (hg'.toLp g) _
    (hh.toLp_mem_weightedBergmanSpace hh')
  rw [Submodule.starProjection_apply, ← hu, ← hPu, ← MemLp.toLp_sub hg' hP.2,
    inner_eq_zero_symm, inner_toLp_fockMeasure hφ] at horth
  exact horth

/-- `P` is a contraction of `L²(e^{-2φ})`. -/
theorem IsBergmanKernel.eLpNorm_bergmanProj_le (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {g : ℂ → ℂ} (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    eLpNorm (fun z ↦ bergmanProj φ K g z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
      eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  have := isBergmanMeasure_fockMeasure hφ
  have hg' := (memLp_fockMeasure_iff hφ).2 hg
  rw [← eLpNorm_fockMeasure hφ, ← eLpNorm_fockMeasure hφ,
    hK.bergmanProj_eq_representative hφ hg', TauCeti.WeightedBergmanSpace.eLpNorm_representative,
    ← Lp.eNorm_toLp hg', ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((H φ).norm_orthogonalProjectionOnto_apply_le _)

/-- `IsCanonicalSolution` depends only on the classes of `f` and `u` modulo null sets. -/
theorem IsCanonicalSolution.congr_ae {f g u v : ℂ → ℂ} (h : IsCanonicalSolution φ f u)
    (hf : f =ᵐ[volume] g) (hu : u =ᵐ[volume] v) : IsCanonicalSolution φ g v := by
  have e : (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ v z * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [hu] with z hz
    rw [hz]
  have cg : ∀ {a b a' b' : ℂ → ℂ}, IsWeakDbarSol univ a b → a =ᵐ[volume] a' →
      b =ᵐ[volume] b' → IsWeakDbarSol univ a' b' := fun hab ha hb ↦
    hab.congr_ae (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
  refine ⟨cg h.isWeakDbarSol hu hf, h.memLp.ae_eq e, fun w hw ↦ ?_⟩
  rw [← eLpNorm_congr_ae e]
  exact h.minimal w (cg hw .rfl hf.symm)

/-- Weyl's lemma for the difference of two solutions of the same equation. -/
private theorem exists_entire_ae_eq_sub {f u v : ℂ → ℂ} (hu : IsWeakDbarSol univ u f)
    (hv : IsWeakDbarSol univ v f) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ u - v =ᵐ[volume] h := by
  have hw := hu.sub hv
  rw [sub_self] at hw
  obtain ⟨h, hd, he⟩ := hw.exists_differentiableOn_ae_eq isOpen_univ
  rw [Measure.restrict_univ] at he
  exact ⟨h, differentiableOn_univ.1 hd, he⟩

/-- The canonical solution is the solution in `L²(e^{-2φ})` which is orthogonal to `F²_φ`. -/
theorem isCanonicalSolution_iff (hφ : Continuous φ) {f u : ℂ → ℂ} :
    IsCanonicalSolution φ f u ↔ IsWeakDbarSol univ u f ∧
      MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume ∧
        ∀ h, MemFock φ 2 h → ∫ z, u z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
  have := isBergmanMeasure_fockMeasure hφ
  constructor
  · intro hu
    have hu' := (memLp_fockMeasure_iff hφ).2 hu.memLp
    refine ⟨hu.isWeakDbarSol, hu.memLp, fun h hh ↦ ?_⟩
    have hh' := ((memFock_two_iff hφ).1 hh).2
    set U := hu'.toLp u with hU
    set Q := (H φ).starProjection U with hQ
    set q := (H φ).orthogonalProjectionOnto U
    have hqF := memFock_representative hφ q
    obtain ⟨hqd, hq'⟩ := (memFock_two_iff hφ).1 hqF
    have hqQ : hq'.toLp _ = Q := toLp_representative q hq'
    have hv : IsWeakDbarSol univ (u - TauCeti.WeightedBergmanSpace.representative q) f := by
      simpa using hu.isWeakDbarSol.sub
        (hqd.differentiableOn.isWeakDbarSol_zero (Ω := univ) isOpen_univ)
    have hmin := hu.minimal _ hv
    rw [← eLpNorm_fockMeasure hφ, ← eLpNorm_fockMeasure hφ,
      ← Lp.eNorm_toLp hu', ← Lp.eNorm_toLp (hu'.sub hq'), MemLp.toLp_sub hu' hq', hqQ, ← hU,
      ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hmin
    have horth : inner ℂ (U - Q) Q = 0 :=
      (H φ).starProjection_inner_eq_zero U Q (Submodule.starProjection_apply_mem _ _)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
    rw [sub_add_cancel] at hpyth
    have hQ0 : Q = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg Q, norm_nonneg (U - Q), norm_nonneg U]
    have := (H φ).starProjection_inner_eq_zero U _ (hh.toLp_mem_weightedBergmanSpace hh')
    rw [← hQ, hQ0, sub_zero, inner_eq_zero_symm, hU, inner_toLp_fockMeasure hφ] at this
    exact this
  · rintro ⟨hsol, hmem, horth⟩
    refine ⟨hsol, hmem, fun v hv ↦ ?_⟩
    by_cases hv2 : MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume
    swap
    · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt_top_iff] at hv2
      rw [hv2]
      exact le_top
    have hu' := (memLp_fockMeasure_iff hφ).2 hmem
    have hv' := (memLp_fockMeasure_iff hφ).2 hv2
    obtain ⟨h, hhd, he⟩ := exists_entire_ae_eq_sub hv hsol
    have he' := (fockMeasure_absolutelyContinuous φ).ae_eq he
    have hh' : MemLp h 2 (fockMeasure φ) := (hv'.sub hu').ae_eq he'
    have hperp : inner ℂ (hu'.toLp u) (hh'.toLp h) = 0 := by
      rw [inner_eq_zero_symm, inner_toLp_fockMeasure hφ]
      exact horth h ((memFock_two_iff hφ).2 ⟨hhd, hh'⟩)
    have hsum : hv'.toLp v = hu'.toLp u + hh'.toLp h := by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [he'] with z hz
      rw [Pi.add_apply, ← hz, Pi.sub_apply, add_sub_cancel]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hperp
    rw [← hsum] at hpyth
    rw [← eLpNorm_fockMeasure hφ, ← eLpNorm_fockMeasure hφ, ← Lp.eNorm_toLp hu',
      ← Lp.eNorm_toLp hv', ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [norm_nonneg (hu'.toLp u), norm_nonneg (hh'.toLp h), norm_nonneg (hv'.toLp v)]

/-- The canonical solution is unique almost everywhere. -/
theorem IsCanonicalSolution.ae_eq (hφ : Continuous φ) {f u v : ℂ → ℂ}
    (hu : IsCanonicalSolution φ f u) (hv : IsCanonicalSolution φ f v) : u =ᵐ[volume] v := by
  obtain ⟨-, hu2, hou⟩ := (isCanonicalSolution_iff hφ).1 hu
  obtain ⟨-, hv2, hov⟩ := (isCanonicalSolution_iff hφ).1 hv
  have hu' := (memLp_fockMeasure_iff hφ).2 hu2
  have hv' := (memLp_fockMeasure_iff hφ).2 hv2
  obtain ⟨h, hhd, he⟩ := exists_entire_ae_eq_sub hu.isWeakDbarSol hv.isWeakDbarSol
  have he' := (fockMeasure_absolutelyContinuous φ).ae_eq he
  have hh' : MemLp h 2 (fockMeasure φ) := (hu'.sub hv').ae_eq he'
  have hhF := (memFock_two_iff hφ).2 ⟨hhd, hh'⟩
  have hsub : hh'.toLp h = hu'.toLp u - hv'.toLp v := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ he'.symm
  have h0 : hh'.toLp h = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rw 2 [hsub]
    rw [inner_sub_right, inner_toLp_fockMeasure hφ, inner_toLp_fockMeasure hφ, hou h hhF,
      hov h hhF, sub_self]
  have huv : u =ᵐ[fockMeasure φ] v :=
    (MemLp.toLp_eq_toLp_iff hu' hv').1 (sub_eq_zero.1 (hsub.symm.trans h0))
  exact (volume_absolutelyContinuous_fockMeasure hφ).ae_eq huv

/-- `N f = v - P v` for every solution `v ∈ L²(e^{-2φ})` of `∂̄v = f`. -/
theorem isCanonicalSolution_sub_bergmanProj (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {f v : ℂ → ℂ} (hv : IsWeakDbarSol univ v f)
    (hv2 : MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    IsCanonicalSolution φ f fun z ↦ v z - bergmanProj φ K v z := by
  have hP := hK.memFock_bergmanProj hφ hv2
  refine (isCanonicalSolution_iff hφ).2 ⟨?_, ?_, fun h hh ↦
    hK.integral_sub_bergmanProj_mul_conj hφ hv2 hh⟩
  · have h := hv.sub (hP.1.differentiableOn.isWeakDbarSol_zero (Ω := univ) isOpen_univ)
    rwa [sub_zero] at h
  · simpa only [sub_mul, Pi.sub_def] using hv2.sub hP.2

end WeightedFock
