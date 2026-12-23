/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.TestFunctions
public import TauCeti.MeasureTheory.Integral.SchurTest
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt

/-!
# Theorem 1.3: compactness of the canonical solution operator

The canonical solution operator is bounded on `L²(e^{-2φ})` if and only if `ρ` is bounded
(`bounded_canonicalOperator_iff`), and it is compact if and only if `ρ(z) → 0` when `|z| → ∞`
(`theorem1_3`): J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910, Theorem 1.3.

## Implementation notes

* Necessity uses the functions `u_w` of `WeightedFock.TestFunctions`. The argument is stated once,
  in `not_isCompactOperator_of_testSolution`, which also gives the last part of Proposition 1.4:
  after division by `ρ(w)`, bounded data have images which are uniformly separated.
* Sufficiency: if `ρ` is bounded, a kernel with the estimates of Theorem 1.2 gives a bounded
  operator (`exists_clm_kernelOp`). If `ρ → 0`, this operator is a limit in norm of
  Hilbert–Schmidt operators (`isCompactOperator_of_kernelOp`); the remainder is estimated with
  Schur's test.
* The canonical operator is then given by the canonical kernel in
  `bounded_canonicalOperator_iff`, and in `theorem1_3` it is obtained by subtracting the orthogonal
  projection onto `F²_φ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-! ### Auxiliary lemmas -/

private theorem ae_volume_of_ae_fock {φ : ℂ → ℝ} (hφ : Continuous φ) {f g : ℂ → ℂ}
    (h : f =ᵐ[fockMeasure φ] g) : f =ᵐ[volume] g :=
  (volume_absolutelyContinuous_fockMeasure hφ).ae_eq h

private theorem norm_eq_toReal_eLpNorm {φ : ℂ → ℝ} (hφ : Continuous φ)
    (u : Lp ℂ 2 (fockMeasure φ)) :
    ‖u‖ = (eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume).toReal := by
  rw [Lp.norm_def, eLpNorm_fockMeasure hφ]

private theorem memLp_coeFn_mul_exp {φ : ℂ → ℝ} (hφ : Continuous φ)
    (u : Lp ℂ 2 (fockMeasure φ)) :
    MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume :=
  (memLp_fockMeasure_iff hφ).1 (Lp.memLp u)

/-- If `ρ ≤ B` then `f e^{-φ} ρ ∈ L²` with norm at most `B ‖f‖`. -/
private theorem memLp_mul_massRadius {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : Continuous φ) {B : ℝ}
    (hB : ∀ z, massRadius μ z ≤ B) (f : Lp ℂ 2 (fockMeasure φ)) :
    MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume ∧
      eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume ≤
        ENNReal.ofReal B * eLpNorm (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  have hf := memLp_coeFn_mul_exp hφ f
  have e : (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) =
      fun z ↦ (f z * (Real.exp (-φ z) : ℂ)) * (massRadius μ z : ℂ) := by
    funext z; push_cast; ring
  have hm : AEStronglyMeasurable
      (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) volume := by
    rw [e]
    exact hf.aestronglyMeasurable.mul
      (continuous_ofReal.comp (AnalysisToolkit.continuous_massRadius μ)).aestronglyMeasurable
  have hle : ∀ᵐ z, ‖f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)‖ ≤
      B * ‖f z * (Real.exp (-φ z) : ℂ)‖ := .of_forall fun z ↦ by
    rw [congrFun e z, norm_mul, mul_comm, norm_real,
      Real.norm_of_nonneg (AnalysisToolkit.massRadius_nonneg μ z)]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  exact ⟨hf.of_le_mul hm hle, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle 2⟩

private theorem exists_massRadius_le {μ : Measure ℂ}
    (hρ : Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0)) : ∃ B : ℝ, ∀ z, massRadius μ z ≤ B := by
  obtain ⟨s, hs, hsub⟩ := mem_cocompact.1 (hρ.eventually_le_const one_pos)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn
    (AnalysisToolkit.continuous_massRadius μ).continuousOn
  refine ⟨max B 1, fun z ↦ ?_⟩
  by_cases hz : z ∈ s
  · exact ((Real.le_norm_self _).trans (hB z hz)).trans (le_max_left _ _)
  · exact (show massRadius μ z ≤ 1 from hsub hz).trans (le_max_right _ _)

/-- The orthogonal projection of `L²(e^{-2φ})` onto `F²_φ` is the Bergman projection. -/
private theorem bergmanProj_ae_eq_starProjection {φ : ℂ → ℝ} (hφ : Continuous φ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    [TauCeti.IsBergmanMeasure ⊤ (fockMeasure φ)] (g : Lp ℂ 2 (fockMeasure φ)) :
    ((TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure φ)).starProjection g : ℂ → ℂ) =ᵐ[volume]
      bergmanProj φ K g := by
  rw [hK.bergmanProj_eq_representative hφ (Lp.memLp g), Lp.toLp_coeFn,
    Submodule.starProjection_apply]
  exact (volume_absolutelyContinuous_fockMeasure hφ).ae_eq
    (TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative _)

/-- The class of `k_w` has norm one, and an operator which is canonical on the data with a
holomorphic representative sends it to `u_w`. -/
private theorem exists_toLp_normKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ f =ᵐ[volume] g) →
      IsCanonicalSolution φ f (T f)) (w : ℂ) :
    ∃ f : Lp ℂ 2 (fockMeasure φ), ‖f‖ = 1 ∧ (T f : ℂ → ℂ) =ᵐ[volume] testSolution K w := by
  have hc := hφ.continuous
  obtain ⟨hk, hk1⟩ := memFock_normKernel hφ hK w
  have hm := (memLp_fockMeasure_iff hc).2 hk.2
  have hae : (hm.toLp _ : ℂ → ℂ) =ᵐ[volume] normKernel K w := ae_volume_of_ae_fock hc hm.coeFn_toLp
  refine ⟨hm.toLp _, ?_, ae_eq_testSolution hφ hK (hT _ ⟨_, hk.1, hae⟩) hae⟩
  rw [Lp.norm_toLp, eLpNorm_fockMeasure hc, hk1, ENNReal.toReal_one]

/-- The norm of `u_w` in `L²(e^{-2φ})` is at least `C⁻¹ ρ(w)`. -/
private theorem le_norm_of_ae_eq_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} {C : ℝ} {w : ℂ}
    (h : ENNReal.ofReal (C⁻¹ * massRadius μ w) ≤
      eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume)
    {u : Lp ℂ 2 (fockMeasure φ)} (hu : (u : ℂ → ℂ) =ᵐ[volume] testSolution K w) :
    C⁻¹ * massRadius μ w ≤ ‖u‖ := by
  have hc := hφ.continuous
  have e : (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [hu] with z hz
    rw [hz]
  rw [norm_eq_toReal_eLpNorm hc]
  refine (ENNReal.ofReal_le_iff_le_toReal (memLp_coeFn_mul_exp hc u).eLpNorm_ne_top).1 ?_
  rwa [eLpNorm_congr_ae e]

/-- An operator into `L²(e^{-2φ})` is not compact if it sends data `f_i`, with
`‖f_i‖ ≤ B ρ(w_i)`, to the functions `u_{w_i}`, where `w_i → ∞`. -/
theorem not_isCompactOperator_of_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] Lp ℂ 2 (fockMeasure φ)) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (cocompact ℂ)) {B : ℝ} (f : ℕ → E)
    (hf : ∀ i, ‖f i‖ ≤ B * massRadius μ (w i))
    (hTf : ∀ i, (T (f i) : ℂ → ℂ) =ᵐ[volume] testSolution K (w i)) : ¬ IsCompactOperator T := by
  intro hT
  have hc := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hρ : ∀ z, 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos
  obtain ⟨C, hC, hnorm⟩ := eLpNorm_testSolution Cd
  obtain ⟨R, -, horth⟩ := norm_inner_testSolution_le Cd (η := (C⁻¹) ^ 2 / 2) (by positivity)
  obtain ⟨n, -, hfar⟩ := exists_subseq_far hφ hw R
  set r : ℕ → ℝ := fun i ↦ massRadius μ (w (n i))
  have hr : ∀ i, 0 < r i := fun i ↦ hρ _
  have hinv : ∀ i, ‖((r i)⁻¹ : ℂ)‖ = (r i)⁻¹ := fun i ↦ by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (hr i).le]
  -- the normalised data `g_i = f_i / ρ(w_i)` are bounded, and their images are `v_i`
  set g : ℕ → E := fun i ↦ ((r i)⁻¹ : ℂ) • f (n i) with hg
  set v : ℕ → Lp ℂ 2 (fockMeasure φ) := fun i ↦ ((r i)⁻¹ : ℂ) • T (f (n i)) with hv
  have hTg : ∀ i, T (g i) = v i := fun i ↦ map_smul _ _ _
  have hgle : ∀ i, ‖g i‖ ≤ B := fun i ↦ by
    rw [hg, norm_smul, hinv, inv_mul_le_iff₀ (hr i), mul_comm]
    exact hf (n i)
  have hvge : ∀ i, C⁻¹ ≤ ‖v i‖ := fun i ↦ by
    rw [hv, norm_smul, hinv, le_inv_mul_iff₀ (hr i), mul_comm]
    exact le_norm_of_ae_eq_testSolution hφ (hnorm φ μ hφ hd K hK _).1 (hTf (n i))
  have hinner : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ (C⁻¹) ^ 2 / 2 := fun i j hij ↦ by
    have h : ‖inner ℂ (T (f (n i))) (T (f (n j)))‖ ≤ (C⁻¹) ^ 2 / 2 * (r j * r i) := by
      have e : inner ℂ (T (f (n i))) (T (f (n j))) = ∫ z, testSolution K (w (n j)) z *
          conj (testSolution K (w (n i)) z) * (Real.exp (-2 * φ z) : ℂ) := by
        have := inner_toLp_fockMeasure hc (Lp.memLp (T (f (n i)))) (Lp.memLp (T (f (n j))))
        rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at this
        rw [this]
        refine integral_congr_ae ?_
        filter_upwards [hTf (n i), hTf (n j)] with z hi hj
        rw [hi, hj]
      rw [e]
      exact horth φ μ hφ hd K hK _ _ (hfar j i hij.symm)
        ((hfar i j hij).trans_eq (dist_comm _ _))
    rw [hv, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hinv, hinv,
      ← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (mul_pos (hr i) (hr j))]
    exact h.trans_eq (by ring)
  have hsep : ∀ i j, i ≠ j → C⁻¹ ≤ dist (v i) (v j) := fun i j hij ↦ by
    have h1 := pow_le_pow_left₀ (inv_pos.2 hC).le (hvge i) 2
    have h2 := pow_le_pow_left₀ (inv_pos.2 hC).le (hvge j) 2
    have h3 := (RCLike.re_le_norm (inner ℂ (v i) (v j))).trans (hinner i j hij)
    rw [dist_eq_norm, ← pow_le_pow_iff_left₀ (inv_pos.2 hC).le (norm_nonneg _) two_ne_zero,
      norm_sub_sq (𝕜 := ℂ)]
    linarith
  -- no subsequence of the images converges
  have hmem : ∀ i, v i ∈ closure (T '' closedBall 0 B) := fun i ↦
    subset_closure ⟨g i, mem_closedBall_zero_iff.2 (hgle i), hTg i⟩
  obtain ⟨x, -, m, hm, hlim⟩ := (hT.isCompact_closure_image_closedBall B).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq C⁻¹ (inv_pos.2 hC)
  exact (hN N le_rfl (N + 1) N.le_succ).not_ge (hsep _ _ (hm N.lt_succ_self).ne)

/-- If the canonical solution operator is bounded on `L²(e^{-2φ})` then `ρ` is bounded. -/
theorem massRadius_bounded_of_bounded {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) :
    ∃ B : ℝ, ∀ z, massRadius μ z ≤ B := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφ.continuous
  obtain ⟨C, hC, h⟩ := eLpNorm_testSolution Cd
  refine ⟨C * ‖T‖, fun w ↦ ?_⟩
  obtain ⟨f, hf1, hf⟩ := exists_toLp_normKernel hφ hK T (fun f _ ↦ hT f) w
  have h1 := (le_norm_of_ae_eq_testSolution hφ (h φ μ hφ hd K hK w).1 hf).trans
    (T.le_opNorm f)
  rwa [hf1, mul_one, inv_mul_le_iff₀ hC] at h1

/-- The bounded operator `L²(ν) → L²(e^{-2φ})` defined by `kernelOp φ G`, from the integrability
of the integrand and the estimate of the norm. -/
theorem exists_clm_of_eLpNorm_kernelOp_le {φ : ℂ → ℝ} (hφ : Continuous φ) {ν : Measure ℂ}
    (hν : volume ≪ ν) {G : ℂ → ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hint : ∀ f : Lp ℂ 2 ν,
      ∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ)
    (hle : ∀ f : Lp ℂ 2 ν,
      eLpNorm (kernelOp φ G f) 2 (fockMeasure φ) ≤ ENNReal.ofReal A * eLpNorm f 2 ν) :
    ∃ M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (fockMeasure φ),
      ‖M‖ ≤ A ∧ ∀ f, (M f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f := by
  have hmem : ∀ f : Lp ℂ 2 ν, MemLp (kernelOp φ G f) 2 (fockMeasure φ) := fun f ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <| (hle f).trans_lt <|
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top
  have hcongr : ∀ {f g : ℂ → ℂ}, f =ᵐ[volume] g → kernelOp φ G f = kernelOp φ G g := by
    intro f g hfg
    funext z
    refine integral_congr_ae ?_
    filter_upwards [hfg] with ζ hζ
    rw [hζ]
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ) :=
    { toFun := fun f ↦ (hmem f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ((fockMeasure_absolutelyContinuous φ).ae_eq ?_)
        rw [hcongr (hν.ae_eq (Lp.coeFn_add f g))]
        filter_upwards [hint f, hint g] with z h1 h2
        simp only [Pi.add_apply, kernelOp, mul_add]
        exact integral_add h1 h2
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ((fockMeasure_absolutelyContinuous φ).ae_eq ?_)
        rw [hcongr (hν.ae_eq (Lp.coeFn_smul a f))]
        refine .of_forall fun z ↦ ?_
        simp only [Pi.smul_apply, kernelOp, smul_eq_mul, mul_left_comm _ a]
        exact integral_const_mul a _ }
  have hL : ∀ f, ‖L f‖ ≤ A * ‖f‖ := fun f ↦ by
    change ‖(hmem f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hA, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) (hle f)
  exact ⟨L.mkContinuous A hL, L.mkContinuous_norm_le hA hL,
    fun f ↦ ae_volume_of_ae_fock hφ (hmem f).coeFn_toLp⟩

/-- If `ρ` is bounded, a kernel with the estimates of Theorem 1.2 defines a bounded operator on
`L²(e^{-2φ})`. -/
theorem exists_clm_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {B : ℝ}
    (hB : ∀ z, massRadius μ z ≤ B) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) :
    ∃ M : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
      ∀ f, (M f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f := by
  have hc := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨A, hA, h⟩ := eLpNorm_kernelOp_le Cd hC hε
  have hL := fun f : Lp ℂ 2 (fockMeasure φ) ↦
    h φ μ hφ hd G hG 2 one_le_two f
      (memLp_mul_massRadius hc (fun z ↦ (hB z).trans (le_max_left B 0)) f).1
  obtain ⟨M, -, hM⟩ := exists_clm_of_eLpNorm_kernelOp_le hc
    (volume_absolutelyContinuous_fockMeasure hc) (G := G) (A := A * max B 0)
    (mul_nonneg hA.le (le_max_right _ _))
    (fun f ↦ (integrable_kernelOp hφ hε hG
      (isAdmissible_of_memLp one_le_two (memLp_coeFn_mul_exp hc f))).2.1)
    (fun f ↦ by
      rw [eLpNorm_fockMeasure hc, eLpNorm_fockMeasure hc, ENNReal.ofReal_mul hA.le, mul_assoc]
      refine (hL f).2.trans ?_
      gcongr
      exact (memLp_mul_massRadius hc (fun z ↦ (hB z).trans (le_max_left B 0)) f).2)
  exact ⟨M, hM⟩

/-- An integral operator with kernel in `L²(μ × ν)` is compact: its kernel is the sum of its
expansion in a product basis, and the partial sums have finite rank. -/
theorem isCompactOperator_integralOperatorL2 {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) : IsCompactOperator (TauCeti.integralOperatorL2 μ ν K) := by
  obtain ⟨_, a, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  have h := ((HilbertBasis.prod a b).hasSum_repr K).mapL (TauCeti.integralOperatorL2 μ ν)
  refine isCompactOperator_of_tendsto h (.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem (compactOperator (RingHom.id ℂ) (Lp ℂ 2 ν) (Lp ℂ 2 μ)) fun p _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [HilbertBasis.prod_apply, ← star_star (b p.2), TauCeti.integralOperatorL2_prodMul_star]
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ (star (b p.2)))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (a p.1))

/-- A kernel with the estimates of Theorem 1.2 keeps them when it is restricted to a measurable
set. -/
private theorem hasKernelBound_indicator {μ : Measure ℂ} {C ε : ℝ} {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) :
    HasKernelBound μ C ε (Function.curry (S.indicator (Function.uncurry G))) where
  measurable := hG.measurable.indicator hS
  near z ζ h h' :=
    (norm_indicator_le_norm_self (Function.uncurry G) (z, ζ)).trans (hG.near z ζ h h')
  far z ζ h := (norm_indicator_le_norm_self (Function.uncurry G) (z, ζ)).trans (hG.far z ζ h)

/-- Schur's test for the operator with kernel `e^{φ(z) - φ(ζ)} G(z, ζ)` on `L²(e^{-2φ})`. -/
private theorem opNorm_le_of_schur {φ : ℂ → ℝ} (hφ : Continuous φ) {G : ℂ → ℂ → ℂ}
    (hG : Measurable (Function.uncurry G))
    (D : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hD : ∀ f, (D f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f) {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ z, ∫⁻ ζ, ‖G z ζ‖ₑ ≤ ENNReal.ofReal η)
    (hcol : ∀ ζ, ∫⁻ z, ‖G z ζ‖ₑ ≤ ENNReal.ofReal η) : ‖D‖ ≤ η := by
  refine D.opNorm_le_bound hη fun f ↦ ?_
  have hf := memLp_coeFn_mul_exp hφ f
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ * (Real.exp (-φ ζ) : ℂ)‖ₑ with hg
  have hle : eLpNorm (fun z ↦ D f z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
      eLpNorm (fun z ↦ ∫⁻ ζ, ‖G z ζ‖ₑ * g ζ) 2 volume := by
    refine eLpNorm_mono_eNorm_ae (memLp_coeFn_mul_exp hφ (D f)).aestronglyMeasurable ?_
    filter_upwards [hD f] with z hz
    have e : kernelOp φ G f z * (Real.exp (-φ z) : ℂ) =
        ∫ ζ, G z ζ * (f ζ * (Real.exp (-φ ζ) : ℂ)) := by
      rw [kernelOp, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      have : Real.exp (φ z - φ ζ) * Real.exp (-φ z) = Real.exp (-φ ζ) := by
        rw [← Real.exp_add]; ring_nf
      simp only [← this, ofReal_mul]
      ring
    rw [hz, e, eNorm_eq_self]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp only [eNorm_mul, hg])
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := volume) (ν := volume)
    (k := fun z ζ ↦ ‖G z ζ‖ₑ) hG.eNorm.aemeasurable (g := g) hf.aestronglyMeasurable.eNorm
    (p := 2) one_le_two (.of_forall hrow) (.of_forall hcol)
  have hpow : ENNReal.ofReal η ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) *
      ENNReal.ofReal η ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal η := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by positivity), sub_add_cancel,
      ENNReal.rpow_one]
  have hgf : eLpNorm g 2 volume =
      eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) 2 volume :=
    eLpNorm_eNorm _ hf.aestronglyMeasurable
  rw [hpow, hgf] at hschur
  rw [norm_eq_toReal_eLpNorm hφ, norm_eq_toReal_eLpNorm hφ f]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (hle.trans hschur)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη]

/-- An operator with a square integrable kernel `G` is a Hilbert–Schmidt operator on
`L²(e^{-2φ})`, hence compact. -/
private theorem isCompactOperator_of_lintegral_sq {φ : ℂ → ℝ} (hφ : Continuous φ) {G : ℂ → ℂ → ℂ}
    (hG : Measurable (Function.uncurry G))
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f, (T f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f)
    (hfin : ∫⁻ z, ∫⁻ ζ, ‖G z ζ‖ₑ ^ 2 < ∞) : IsCompactOperator T := by
  have : SigmaFinite (fockMeasure φ) := by unfold fockMeasure; infer_instance
  set h : ℂ × ℂ → ℂ := fun p ↦ (Real.exp (φ p.1 + φ p.2) : ℂ) * G p.1 p.2 with hh
  have hhm : Measurable h := by
    have : Measurable fun p : ℂ × ℂ ↦ G p.1 p.2 := hG
    have := hφ.measurable
    fun_prop
  have hdm : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-2 * φ z)) := by
    have := hφ.measurable
    fun_prop
  have hmem : MemLp h 2 ((fockMeasure φ).prod (fockMeasure φ)) := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hhm.aestronglyMeasurable).2 ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [lintegral_prod _ (by fun_prop)]
    refine lt_of_eq_of_lt ?_ hfin
    have hsq : Measurable fun p : ℂ × ℂ ↦ ‖h p‖ₑ ^ 2 := by fun_prop
    rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hdm
      hsq.lintegral_prod_right']
    refine lintegral_congr fun z ↦ ?_
    rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ hdm (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ζ ↦ ?_
    have e : Real.exp (-2 * φ z) * (Real.exp (-2 * φ ζ) * Real.exp (φ z + φ ζ) ^ 2) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      push_cast; ring_nf
    have e' : ‖h (z, ζ)‖ₑ = ENNReal.ofReal (Real.exp (φ z + φ ζ)) * ‖G z ζ‖ₑ := by
      rw [hh, eNorm_mul, ← ofReal_norm, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [Pi.mul_apply, e', mul_pow]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← mul_assoc (ENNReal.ofReal (Real.exp (-2 * φ ζ))), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, e, ENNReal.ofReal_one, one_mul]
  have e : T = TauCeti.integralOperatorL2 (fockMeasure φ) (fockMeasure φ) (hmem.toLp h) := by
    refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    have h1 := (fockMeasure_absolutelyContinuous φ).ae_eq (hT f)
    have h2 := TauCeti.coeFn_integralOperatorL2 (μ := fockMeasure φ) (ν := fockMeasure φ)
      (hmem.toLp h) f
    filter_upwards [h1, h2, Measure.ae_ae_of_ae_prod hmem.coeFn_toLp] with z a b c
    rw [a, b, integral_congr_ae (g := fun ζ ↦ h (z, ζ) * f ζ)
      (by filter_upwards [c] with ζ c; rw [c]), integral_fockMeasure hφ, kernelOp]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    have : Real.exp (φ z + φ ζ) * Real.exp (-2 * φ ζ) = Real.exp (φ z - φ ζ) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hh, ← this, ofReal_mul]
    ring
  rw [e]
  exact isCompactOperator_integralOperatorL2 (fockMeasure φ) (fockMeasure φ) _

/-- Where `d_φ(z, ζ)` is small, `ζ` is close to `z` in the scale of `ρ(z)`. -/
private theorem exists_dist_le_of_phiDist_le (Cd : ℝ≥0) :
    ∃ δ₀ A : ℝ, 0 < δ₀ ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      ∀ δ ≤ δ₀, phiDist μ z ζ ≤ δ →
        dist z ζ ≤ massRadius μ z ∧ dist z ζ ≤ A * δ * massRadius μ z := by
  obtain ⟨e, he, -, hfar⟩ := lemma2_6_far Cd
  obtain ⟨C₁, hC₁, h1⟩ := hfar 1 one_pos
  obtain ⟨C₂, hC₂, h2⟩ := lemma2_6_near Cd 1
  refine ⟨C₁⁻¹ / 2, C₂, by positivity, hC₂, fun μ hμ z ζ δ hδ hd ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hnear : dist z ζ ≤ massRadius μ z := by
    by_contra! h
    have h' := (h1 μ hμ z ζ (by rwa [one_mul])).1
    have : 1 ≤ (dist z ζ / massRadius μ z) ^ e :=
      Real.one_le_rpow ((one_le_div hρ).2 h.le) he.le
    have : C₁⁻¹ * 1 ≤ C₁⁻¹ * (dist z ζ / massRadius μ z) ^ e := by gcongr
    have : 0 < C₁⁻¹ := inv_pos.2 hC₁
    linarith
  refine ⟨hnear, ?_⟩
  have h' := (h2 μ hμ z ζ (by rwa [one_mul])).1.trans hd
  rwa [inv_mul_le_iff₀ hC₂, div_le_iff₀ hρ] at h'

/-- The part of the kernel near the diagonal has small rows and columns. -/
private theorem exists_lintegral_near_le (Cd : ℝ≥0) {C ε B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∀ η > 0, ∃ δ > 0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → (∀ z, massRadius μ z ≤ B) →
      ∀ G : ℂ → ℂ → ℂ, HasKernelBound μ C ε G →
        (∀ z, ∫⁻ ζ, {p : ℂ × ℂ | phiDist μ p.1 p.2 ≤ δ}.indicator
            (fun p ↦ ‖G p.1 p.2‖ₑ) (z, ζ) ≤ ENNReal.ofReal η) ∧
          ∀ ζ, ∫⁻ z, {p : ℂ × ℂ | phiDist μ p.1 p.2 ≤ δ}.indicator
            (fun p ↦ ‖G p.1 p.2‖ₑ) (z, ζ) ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨δ₀, A, hδ₀, hA, h⟩ := exists_dist_le_of_phiDist_le Cd
  set L := C * (2 * Real.pi * (A * B + 1)) with hL
  have hL0 : 0 < L := by positivity
  set δ := min δ₀ (min 1 (η / L))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min one_pos (by positivity))
  set r := (A * B + 1) * δ with hr
  refine ⟨δ, hδ, fun μ hμ hρB G hG ↦ ?_⟩
  have hsmall : ∀ z ζ, z ≠ ζ → phiDist μ z ζ ≤ δ →
      dist z ζ < r ∧ ‖G z ζ‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal (dist z ζ)⁻¹ := by
    intro z ζ hne hd
    obtain ⟨h1, h2⟩ := h μ hμ z ζ δ (min_le_left _ _) hd
    refine ⟨h2.trans_lt ?_, ?_⟩
    · have : A * δ * massRadius μ z ≤ A * δ * B := by
        have := hρB z
        gcongr
      rw [hr]
      linarith [show A * δ * B = A * B * δ by ring]
    · rw [← ofReal_norm, ← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal (hG.near z ζ hne h1)
  have hfinal : ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi * r) ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : δ ≤ η / L := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hL0] at this
    calc C * (2 * Real.pi * r) = δ * L := by rw [hr, hL]; ring
      _ ≤ η := this
  have key : ∀ (a : ℂ) (F : ℂ → ℝ≥0∞),
      (∀ x, x ≠ a → F x ≤ (ball a r).indicator
        (fun x ↦ ENNReal.ofReal C * ENNReal.ofReal (dist a x)⁻¹) x) →
        ∫⁻ x, F x ≤ ENNReal.ofReal η := by
    intro a F hF
    calc ∫⁻ x, F x ≤ ∫⁻ x, (ball a r).indicator
          (fun x ↦ ENNReal.ofReal C * ENNReal.ofReal (dist a x)⁻¹) x := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.ae_ne volume a] with x hx using hF x hx
      _ = ENNReal.ofReal C * ∫⁻ x in ball a r, ENNReal.ofReal (dist a x)⁻¹ := by
          rw [lintegral_indicator measurableSet_ball,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal η := le_trans (by gcongr; exact lintegral_ball_inv_dist_le a a r) hfinal
  constructor
  · intro z
    refine key z _ fun ζ hζ ↦ indicator_apply_le' (fun hd ↦ ?_) fun _ ↦ zero_le
    obtain ⟨h1, h2⟩ := hsmall z ζ hζ.symm hd
    rwa [indicator_of_mem (mem_ball'.2 h1)]
  · intro ζ
    refine key ζ _ fun z hz ↦ indicator_apply_le' (fun hd ↦ ?_) fun _ ↦ zero_le
    obtain ⟨h1, h2⟩ := hsmall z ζ hz hd
    rwa [indicator_of_mem (mem_ball.2 h1), dist_comm ζ]

/-- The part of the kernel where `ρ(z) ≤ s` has rows and columns of size `O(s)`. -/
private theorem exists_lintegral_far_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ η > 0, ∃ s > 0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G → ∀ R : ℝ, (∀ z : ℂ, R ≤ ‖z‖ → massRadius μ z ≤ s) →
        (∀ z, ∫⁻ ζ, {p : ℂ × ℂ | R ≤ ‖p.1‖}.indicator (fun p ↦ ‖G p.1 p.2‖ₑ) (z, ζ) ≤
            ENNReal.ofReal η) ∧
          ∀ ζ, ∫⁻ z, {p : ℂ × ℂ | R ≤ ‖p.1‖}.indicator (fun p ↦ ‖G p.1 p.2‖ₑ) (z, ζ) ≤
            ENNReal.ofReal η := by
  intro η hη
  obtain ⟨A, hA, h⟩ := lintegral_kernel_le Cd hC hε
  refine ⟨η / A, by positivity, fun μ hμ G hG R hR ↦ ?_⟩
  obtain ⟨hrow, hcol⟩ := h μ hμ G hG
  have hpt : ∀ z ζ : ℂ, R ≤ ‖z‖ → ‖G z ζ‖ₑ ≤ ENNReal.ofReal (η / A) *
      ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) := by
    intro z ζ hz
    have hm : 0 < min (massRadius μ z) (massRadius μ ζ) :=
      lt_min (hμ.massRadius_pos z) (hμ.massRadius_pos ζ)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖G z ζ‖ = min (massRadius μ z) (massRadius μ ζ) *
          (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) := (mul_div_cancel₀ _ hm.ne').symm
      _ ≤ η / A * (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) := by
          gcongr
          exact (min_le_left _ _).trans (hR z hz)
  have hfinal : ENNReal.ofReal (η / A) * ENNReal.ofReal A = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hA.ne']
  constructor
  · intro z
    refine le_trans (lintegral_mono (g := fun ζ ↦ ENNReal.ofReal (η / A) *
      ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ))) fun ζ ↦
      indicator_apply_le' (fun hz ↦ hpt z ζ hz) fun _ ↦ zero_le) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hfinal]
    gcongr
    exact hrow z
  · intro ζ
    refine le_trans (lintegral_mono (g := fun z ↦ ENNReal.ofReal (η / A) *
      ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ))) fun z ↦
      indicator_apply_le' (fun hz ↦ hpt z ζ hz) fun _ ↦ zero_le) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hfinal]
    gcongr
    exact hcol ζ

/-- For `|z| < R` and `d_φ(z, ζ) > δ` the kernel is bounded by a multiple of
`exp(-d_φ(z, ζ)^ε)`, also near the diagonal. -/
private theorem exists_norm_le_of_lt_phiDist {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ z ζ : ℂ, ‖z‖ < R → δ < phiDist μ z ζ →
      ‖G z ζ‖ ≤ L * Real.exp (-phiDist μ z ζ ^ ε) := by
  obtain ⟨C₂, hC₂, h2⟩ := lemma2_6_near Cd 1
  obtain ⟨m, hm, hmρ⟩ : ∃ m > 0, ∀ z : ℂ, ‖z‖ < R → m ≤ massRadius μ z := by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_isMinOn
      (nonempty_closedBall.2 (le_max_right _ _))
      (AnalysisToolkit.continuous_massRadius μ).continuousOn
    exact ⟨_, hμ.massRadius_pos x, fun z hz ↦
      hx (mem_closedBall_zero_iff.2 (hz.le.trans (le_max_left _ _)))⟩
  set c := min 1 (δ / C₂)
  have hc : 0 < c := lt_min one_pos (by positivity)
  set L := max (C / (c * m) * Real.exp (C₂ ^ ε)) (C / m)
  refine ⟨L, ?_⟩
  intro z ζ hz hd
  have hρ := hμ.massRadius_pos z
  have hmz := hmρ z hz
  rcases le_or_gt (dist z ζ) (massRadius μ z) with h | h
  · have h' := (h2 μ hμ z ζ (by rwa [one_mul])).2
    have hcρ : c * massRadius μ z ≤ dist z ζ := by
      have : δ / C₂ ≤ dist z ζ / massRadius μ z := by
        rw [div_le_iff₀ hC₂, mul_comm]
        exact hd.le.trans h'
      rw [← le_div_iff₀ hρ]
      exact (min_le_right _ _).trans this
    have hcm : c * m ≤ dist z ζ := le_trans (by gcongr) hcρ
    have hne : z ≠ ζ := dist_pos.1 ((mul_pos hc hm).trans_le hcm)
    have hdC : phiDist μ z ζ ≤ C₂ := by
      refine h'.trans (mul_le_of_le_one_right hC₂.le ?_)
      exact (div_le_one hρ).2 h
    have hexp : 1 ≤ Real.exp (C₂ ^ ε) * Real.exp (-phiDist μ z ζ ^ ε) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := Real.rpow_le_rpow (phiDist_nonneg μ z ζ) hdC hε.le
      linarith
    calc ‖G z ζ‖ ≤ C * (dist z ζ)⁻¹ := hG.near z ζ hne h
      _ ≤ C / (c * m) := by
          rw [div_eq_mul_inv]
          gcongr
      _ ≤ C / (c * m) * (Real.exp (C₂ ^ ε) * Real.exp (-phiDist μ z ζ ^ ε)) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ ≤ L * Real.exp (-phiDist μ z ζ ^ ε) := by
          rw [← mul_assoc]
          gcongr
          exact le_max_left _ _
  · refine (hG.far z ζ h.le).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    refine le_trans ?_ (le_max_right _ _)
    rw [div_eq_mul_inv]
    gcongr

/-- The part of the kernel with `|z| < R` and `d_φ(z, ζ) > δ` is square integrable. -/
private theorem lintegral_sq_indicator_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {B : ℝ} (hB : ∀ z, massRadius μ z ≤ B) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, ∫⁻ ζ, ‖({p : ℂ × ℂ | ‖p.1‖ < R ∧ δ < phiDist μ p.1 p.2}.indicator
      (Function.uncurry G)) (z, ζ)‖ₑ ^ 2 < ∞ := by
  obtain ⟨C₇, -, h7⟩ := lemma2_7 Cd (c := 2) (k := 0) hε two_pos le_rfl
  obtain ⟨L, hbound⟩ := exists_norm_le_of_lt_phiDist hμ hC hε hG R hδ
  have hinner : ∀ z, ∫⁻ ζ, ‖({p : ℂ × ℂ | ‖p.1‖ < R ∧ δ < phiDist μ p.1 p.2}.indicator
      (Function.uncurry G)) (z, ζ)‖ₑ ^ 2 ≤
      (ball (0 : ℂ) R).indicator
        (fun _ ↦ ENNReal.ofReal (L ^ 2 * B ^ 2) * ENNReal.ofReal C₇) z := by
    intro z
    by_cases hz : ‖z‖ < R
    swap
    · simp [hz]
    rw [indicator_of_mem (mem_ball_zero_iff.2 hz)]
    have hpt : ∀ ζ, ‖({p : ℂ × ℂ | ‖p.1‖ < R ∧ δ < phiDist μ p.1 p.2}.indicator
        (Function.uncurry G)) (z, ζ)‖ₑ ^ 2 ≤ ENNReal.ofReal (L ^ 2 * B ^ 2) *
          (ENNReal.ofReal (massRadius μ ζ ^ 2)⁻¹ *
            ENNReal.ofReal (dist ζ z ^ (0 : ℝ) * Real.exp (-(2 * phiDist μ ζ z ^ ε)))) := by
      intro ζ
      by_cases h : δ < phiDist μ z ζ
      swap
      · simp [h]
      have hρ := hμ.massRadius_pos ζ
      have h1 : 1 ≤ B ^ 2 * (massRadius μ ζ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hρ.le (hB ζ) 2
      have h2 : ‖G z ζ‖ ^ 2 ≤ L ^ 2 * Real.exp (-(2 * phiDist μ z ζ ^ ε)) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hbound z ζ hz h) 2).trans_eq ?_
        rw [mul_pow, ← Real.exp_natCast_mul]
        push_cast; ring_nf
      rw [indicator_of_mem (show (z, ζ) ∈ {p : ℂ × ℂ | ‖p.1‖ < R ∧ δ < phiDist μ p.1 p.2} from
        ⟨hz, h⟩), Function.uncurry_apply_pair, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_zero, one_mul, phiDist_comm μ ζ z]
      refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
      calc L ^ 2 * Real.exp (-(2 * phiDist μ z ζ ^ ε))
          ≤ L ^ 2 * Real.exp (-(2 * phiDist μ z ζ ^ ε)) * (B ^ 2 * (massRadius μ ζ ^ 2)⁻¹) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    have hρm : Measurable fun ζ ↦ ENNReal.ofReal (massRadius μ ζ ^ 2)⁻¹ := by
      have := (AnalysisToolkit.continuous_massRadius μ).measurable
      fun_prop
    have := (h7 μ hμ z).2
    rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), Real.rpow_zero, mul_one] at this
    exact this
  refine (lintegral_mono hinner).trans_lt ?_
  rw [lintegral_indicator_const measurableSet_ball]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    measure_ball_lt_top

/-- If `ρ → 0` at infinity, the operator is compact: it is the limit of the Hilbert–Schmidt
operators with kernel `χ_{|z| < R} χ_{δ < d_φ(z, ζ)} G(z, ζ)`. -/
theorem isCompactOperator_of_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (hρ : Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0)) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (M : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hM : ∀ f, (M f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f) : IsCompactOperator M := by
  have hc := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨B, hB⟩ := exists_massRadius_le hρ
  have hB0 : 0 < B := (hμ.massRadius_pos 0).trans_le (hB 0)
  have hdm : Measurable fun p : ℂ × ℂ ↦ phiDist μ p.1 p.2 := (continuous_phiDist hμ).measurable
  suffices M ∈ closure {T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ) |
      IsCompactOperator T} by
    rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at this
  refine Metric.mem_closure_iff.2 fun e he ↦ ?_
  obtain ⟨δ, hδ, hnear⟩ := exists_lintegral_near_le (ε := ε) Cd hC hB0 (e / 4) (by positivity)
  obtain ⟨s, hs, hfar⟩ := exists_lintegral_far_le Cd hC hε (e / 4) (by positivity)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → massRadius μ z ≤ s := by
    have h := hρ.eventually_le_const hs
    rw [← Metric.cobounded_eq_cocompact] at h
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
    exact ⟨R, fun z hz ↦ hR hz⟩
  set S : Set (ℂ × ℂ) := {p | ‖p.1‖ < R ∧ δ < phiDist μ p.1 p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst.norm measurable_const).inter
      (measurableSet_lt measurable_const hdm)
  have hH := hasKernelBound_indicator hG hS
  have hD := hasKernelBound_indicator hG hS.compl
  obtain ⟨TH, hTH⟩ := exists_clm_kernelOp hφ hB hC hε hH
  have hcompact : IsCompactOperator TH :=
    isCompactOperator_of_lintegral_sq hc hH.measurable TH hTH
      (lintegral_sq_indicator_lt_top hμ hB hC hε hG R hδ)
  have hdiff : ∀ f, ((M - TH) f : ℂ → ℂ) =ᵐ[volume]
      kernelOp φ (Function.curry (Sᶜ.indicator (Function.uncurry G))) f := by
    intro f
    have hf := isAdmissible_of_memLp one_le_two (memLp_coeFn_mul_exp hc f)
    have hsub : ((M - TH) f : ℂ → ℂ) =ᵐ[volume] fun z ↦ M f z - TH f z :=
      ae_volume_of_ae_fock hc (Lp.coeFn_sub (M f) (TH f))
    filter_upwards [hsub, hM f, hTH f, (integrable_kernelOp hφ hε hH hf).2.1,
      (integrable_kernelOp hφ hε hD hf).2.1] with z h0 h1 h2 h3 h4
    rw [h0, h1, h2, sub_eq_iff_eq_add', kernelOp, kernelOp, kernelOp, ← integral_add h3 h4]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    have := congrFun (indicator_self_add_compl S (Function.uncurry G)) (z, ζ)
    simp only [Pi.add_apply, Function.uncurry_apply_pair] at this
    simp only [Function.curry_apply, ← add_mul, ← mul_add, this]
  have hpt : ∀ p : ℂ × ℂ, ‖Sᶜ.indicator (Function.uncurry G) p‖ₑ ≤
      {p : ℂ × ℂ | phiDist μ p.1 p.2 ≤ δ}.indicator (fun p ↦ ‖G p.1 p.2‖ₑ) p +
        {p : ℂ × ℂ | R ≤ ‖p.1‖}.indicator (fun p ↦ ‖G p.1 p.2‖ₑ) p := by
    intro p
    by_cases hp : p ∈ S
    · simp [indicator_of_notMem (show p ∉ Sᶜ from fun h ↦ h hp)]
    rw [indicator_of_mem (show p ∈ Sᶜ from hp)]
    rcases le_or_gt (phiDist μ p.1 p.2) δ with h | h
    · rw [indicator_of_mem (s := {p : ℂ × ℂ | phiDist μ p.1 p.2 ≤ δ}) h]
      exact le_self_add
    · have h' : R ≤ ‖p.1‖ := not_lt.1 fun h' ↦ hp ⟨h', h⟩
      rw [indicator_of_mem (s := {p : ℂ × ℂ | R ≤ ‖p.1‖}) h']
      exact le_add_self
  have hsum : ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) = ENNReal.ofReal (e / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hgm : Measurable fun p : ℂ × ℂ ↦ ‖G p.1 p.2‖ₑ := hG.measurable.eNorm
  have hnm := hgm.indicator (measurableSet_le hdm (measurable_const (a := δ)))
  have hle : ‖M - TH‖ ≤ e / 2 := by
    refine opNorm_le_of_schur hc hD.measurable _ hdiff (by positivity) (fun z ↦ ?_) fun ζ ↦ ?_
    · refine (lintegral_mono fun ζ ↦ hpt (z, ζ)).trans ?_
      rw [lintegral_add_left (by exact hnm.comp measurable_prodMk_left), ← hsum]
      exact add_le_add ((hnear μ hμ hB G hG).1 z) ((hfar μ hμ G hG R hR).1 z)
    · refine (lintegral_mono fun z ↦ hpt (z, ζ)).trans ?_
      rw [lintegral_add_left (by exact hnm.comp measurable_prodMk_right), ← hsum]
      exact add_le_add ((hnear μ hμ hB G hG).2 ζ) ((hfar μ hμ G hG R hR).2 ζ)
  exact ⟨TH, hcompact, by rw [dist_eq_norm]; linarith⟩

/-- The canonical solution operator is bounded on `L²(e^{-2φ})` if and only if `ρ` is bounded. -/
theorem bounded_canonicalOperator_iff (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ↔
      ∃ B : ℝ, ∀ z, massRadius μ z ≤ B := by
  refine ⟨fun ⟨T, hT⟩ ↦ massRadius_bounded_of_bounded hφ T hT, fun ⟨B, hB⟩ ↦ ?_⟩
  have hc := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hc
  obtain ⟨C, ε, hC, hε, -, h⟩ := exists_solutionKernel Cd
  obtain ⟨G, hG, hsol⟩ := h φ μ hφ hd
  obtain ⟨C', ε', hC', hε', h'⟩ := hasKernelBound_canonicalKernel Cd hC hε
  obtain ⟨M, hM⟩ := exists_clm_kernelOp hφ hB hC' hε' (h' φ μ hφ hd K hK G hG)
  exact ⟨M, fun f ↦ (isCanonicalSolution_kernelOp hφ hK hC hε hG hsol
    (memLp_mul_massRadius hc hB f).1).congr_ae .rfl (hM f).symm⟩

/-- If the canonical solution operator is bounded then the condition (1) of Christ holds:
`inf_z μ(D(z, 1)) > 0`. -/
theorem exists_le_measure_ball_of_bounded {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ENNReal.ofReal c ≤ μ (ball z 1) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨B, hB⟩ := massRadius_bounded_of_bounded hφ T hT
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B one_lt_two
  have hD : (0 : ℝ) < ((Cd : ℝ) + 1) ^ k := by positivity
  refine ⟨(((Cd : ℝ) + 1) ^ k)⁻¹, inv_pos.2 hD, fun z ↦ ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((Cd : ℝ) + 1) ^ k) * μ (ball z 1) := calc
    (1 : ℝ≥0∞) = μ (ball z (massRadius μ z)) := (hμ.measure_ball_massRadius z).symm
    _ ≤ μ (ball z (2 ^ k * 1)) :=
      measure_mono (ball_subset_ball (by rw [mul_one]; exact (hB z).trans hk.le))
    _ ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z 1) := hμ.measure_ball_two_pow_le z 1 k
    _ ≤ ENNReal.ofReal (((Cd : ℝ) + 1) ^ k) * μ (ball z 1) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add Cd.coe_nonneg zero_le_one,
        ENNReal.ofReal_coe_nnreal]
      gcongr
      exact le_self_add
  rw [ENNReal.ofReal_inv_of_pos hD]
  exact ENNReal.inv_le_iff_le_mul (fun _ ↦ (ENNReal.ofReal_pos.2 hD).ne')
    (fun h ↦ (ENNReal.ofReal_ne_top h).elim) |>.2 h1

/-- **The remark after Theorem 1.3**: compactness is needed only for data with a holomorphic
representative. -/
theorem tendsto_massRadius_of_isCompactOperator {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hc : IsCompactOperator T)
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ f =ᵐ[volume] g) →
      IsCanonicalSolution φ f (T f)) : Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0) := by
  have hc' := hφ.continuous
  by_contra hcon
  obtain ⟨c, hc0, hfreq⟩ : ∃ c : ℝ, 0 < c ∧ ∃ᶠ z in cocompact ℂ, c ≤ massRadius μ z := by
    by_contra! h
    refine hcon (Metric.tendsto_nhds.2 fun e he ↦ ?_)
    refine (h e he).mono fun z hz ↦ ?_
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (AnalysisToolkit.massRadius_nonneg μ z)]
  have : (cocompact ℂ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]; infer_instance
  obtain ⟨w, hw, hwc⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hc'
  choose f hf1 hf using fun i ↦ exists_toLp_normKernel hφ hK T hT (w i)
  -- the data have norm one, and `ρ(w_i) ≥ c`
  refine not_isCompactOperator_of_testSolution hφ hK T hw (B := c⁻¹) f (fun i ↦ ?_) hf hc
  rw [hf1, le_inv_mul_iff₀ hc0, mul_one]
  exact hwc i

/-- **Theorem 1.3.**  The canonical solution operator is a bounded compact operator from
`L²(e^{-2φ})` to itself if and only if `ρ(z) → 0` when `|z| → ∞`. -/
theorem theorem1_3 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsCompactOperator T ∧ ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ↔
      Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0) := by
  refine ⟨fun ⟨T, hc, hT⟩ ↦ tendsto_massRadius_of_isCompactOperator hφ T hc fun f _ ↦ hT f,
    fun hρ ↦ ?_⟩
  have hc := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨B, hB⟩ := exists_massRadius_le hρ
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hc
  obtain ⟨C, ε, hC, hε, -, h⟩ := exists_solutionKernel Cd
  obtain ⟨G, hG, hsol⟩ := h φ μ hφ hd
  obtain ⟨M, hM⟩ := exists_clm_kernelOp hφ hB hC hε hG
  have hMc := isCompactOperator_of_kernelOp hφ hρ hC hε hG M hM
  have := isBergmanMeasure_fockMeasure hc
  set P := (TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure φ)).starProjection
  refine ⟨M - P.comp M, hMc.sub (hMc.clm_comp P), fun f ↦ ?_⟩
  have hv : IsWeakDbarSol univ (M f) f :=
    (hsol f (isAdmissible_of_memLp one_le_two (memLp_coeFn_mul_exp hc f))).congr_ae
      (by rw [Measure.restrict_univ]; exact (hM f).symm) .rfl
  refine (isCanonicalSolution_sub_bergmanProj hc hK hv
    (memLp_coeFn_mul_exp hc (M f))).congr_ae .rfl ?_
  have hsub : ((M - P.comp M) f : ℂ → ℂ) =ᵐ[volume] fun z ↦ M f z - P (M f) z :=
    ae_volume_of_ae_fock hc (Lp.coeFn_sub (M f) (P (M f)))
  filter_upwards [hsub, bergmanProj_ae_eq_starProjection hc hK (M f)] with z h1 h2
  rw [h1, h2]

end WeightedFock
