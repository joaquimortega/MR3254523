/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Compactness

/-!
# Proposition 1.4: the estimate with the weight `ρ`

For the canonical solution `u` of `∂̄u = f`, `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p`, `1 ≤ p ≤ ∞`
(`proposition1_4`). Hence the canonical solution operator is bounded from `L²(e^{-2φ} ρ²)` to
`L²(e^{-2φ})` (`proposition1_4_bounded`), and it is never compact (`proposition1_4_not_compact`):
J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009), 890–910, Proposition 1.4.

## Implementation notes

* The dictionary between `L²(rhoFockMeasure φ μ)` and `u e^{-φ} ρ ∈ L²(dm)` is that of
  `fockMeasure` for the continuous weight `ψ = φ - log ρ` (`eLpNorm_rhoFockMeasure`,
  `memLp_rhoFockMeasure_iff`, `volume_absolutelyContinuous_rhoFockMeasure`).
* The first two parts use the canonical kernel of `theorem1_2`; the `L²` solution which it requires
  is `u` in the first part and the output of the kernel itself in the second.
* Third part: `‖k_w e^{-φ} ρ‖₂ ≤ C ρ(w)` and `T k_w = u_w`, so that
  `not_isCompactOperator_of_testSolution` applies with `w = 0, 1, 2, …`. That lemma takes a
  subsequence on which the centres are far apart, so that the images of `k_w / ρ(w)` are uniformly
  separated, where the paper takes disjoint discs and a limit in `j` for fixed `k`.
* NOTEBOOK: in the norm of `f_w` in `L²(e^{-2φ} ρ²)` the weight is `ρ²`; the paper's proof has `ρ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-! ### The dictionary between `L²(e^{-2φ} ρ²)` and `u e^{-φ} ρ ∈ L²(dm)` -/

/-- The weight `ψ = φ - log ρ` is continuous, `e^{-2φ} ρ² dm` is `e^{-2ψ} dm`, and
`e^{-ψ} = e^{-φ} ρ`. -/
private theorem exists_rhoWeight {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ ψ : ℂ → ℝ, Continuous ψ ∧ rhoFockMeasure φ μ = fockMeasure ψ ∧
      ∀ z, Real.exp (-ψ z) = Real.exp (-φ z) * massRadius μ z := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have h := hφ.isDoublingMeasure hd
  have hρ : ∀ z, 0 < massRadius μ z := h.massRadius_pos
  have hc : Continuous φ := hφ.continuous
  refine ⟨fun z ↦ φ z - Real.log (massRadius μ z),
    hc.sub (h.continuous_massRadius.log fun z ↦ (hρ z).ne'), ?_, fun z ↦ ?_⟩
  · refine congrArg volume.withDensity (funext fun z ↦ congrArg ENNReal.ofReal ?_)
    have e : -2 * (φ z - Real.log (massRadius μ z)) =
        -2 * φ z + (Real.log (massRadius μ z) + Real.log (massRadius μ z)) := by ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log (hρ z), sq]
  · rw [neg_sub, Real.exp_sub, Real.exp_log (hρ z), Real.exp_neg, div_eq_inv_mul]

/-- The `L²(e^{-2φ} ρ² dm)` norm of `g` is the `L²(dm)` norm of `g e^{-φ} ρ`. -/
theorem eLpNorm_rhoFockMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (g : ℂ → ℂ) :
    eLpNorm g 2 (rhoFockMeasure φ μ) =
      eLpNorm (fun z ↦ g z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume := by
  obtain ⟨ψ, hψ, h, he⟩ := exists_rhoWeight hφ
  simp only [h, eLpNorm_fockMeasure hψ, he]

/-- `g ∈ L²(e^{-2φ} ρ² dm)` iff `g e^{-φ} ρ ∈ L²(dm)`. -/
theorem memLp_rhoFockMeasure_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} :
    MemLp g 2 (rhoFockMeasure φ μ) ↔
      MemLp (fun z ↦ g z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_rhoFockMeasure hφ]

/-- Lebesgue measure is absolutely continuous with respect to `e^{-2φ} ρ² dm`. -/
theorem volume_absolutelyContinuous_rhoFockMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : volume ≪ rhoFockMeasure φ μ := by
  obtain ⟨ψ, hψ, h, -⟩ := exists_rhoWeight hφ
  exact h ▸ volume_absolutelyContinuous_fockMeasure hψ

/-! ### Proposition 1.4 -/

/-- **Proposition 1.4**, first part: `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p`, `1 ≤ p ≤ ∞`, for the
solution `u` of minimal norm in `L²(e^{-2φ})`. -/
theorem proposition1_4 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f u : ℂ → ℂ, IsCanonicalSolution φ f u →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
          ENNReal.ofReal C *
            eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume := by
  obtain ⟨C, ε, hC, hε, h12⟩ := theorem1_2 Cd
  obtain ⟨A, hA, hLp⟩ := eLpNorm_kernelOp_le Cd hC hε
  refine ⟨A, hA, fun φ μ hφ hd p hp f u hu ↦ ?_⟩
  by_cases htop :
      eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hA).ne']
    exact le_top
  have hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 htop)
  obtain ⟨G, Cφ, -, hCφ, hsol⟩ := h12 φ μ hφ hd
  have hcan : IsCanonicalSolution φ f (kernelOp φ Cφ f) :=
    (hsol f (isAdmissible_of_memLp_mul_massRadius hφ hp hf)).2.2.2.2
      ⟨u, hu.isWeakDbarSol, hu.memLp⟩
  have hae := hu.ae_eq hφ.continuous hcan
  have he : (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ kernelOp φ Cφ f z * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [hae] with z hz
    rw [hz]
  rw [eLpNorm_congr_ae he]
  exact (hLp φ μ hφ hd Cφ hCφ p hp f hf).2

/-- **Proposition 1.4**, second part: the canonical solution operator is bounded from
`L²(e^{-2φ} ρ²)` to `L²(e^{-2φ})`, with norm at most a constant that depends only on the doubling
constant. -/
theorem proposition1_4_bounded (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        ‖T‖ ≤ C ∧ ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f) := by
  obtain ⟨C, ε, hC, hε, h12⟩ := theorem1_2 Cd
  obtain ⟨A, hA, hLp⟩ := eLpNorm_kernelOp_le Cd hC hε
  refine ⟨A, hA, fun φ μ hφ hd ↦ ?_⟩
  obtain ⟨G, Cφ, -, hCφ, hsol⟩ := h12 φ μ hφ hd
  have hφc : Continuous φ := hφ.continuous
  -- the data in `L²(e^{-2φ} ρ²)`
  have hmem : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ),
      MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume :=
    fun f ↦ (memLp_rhoFockMeasure_iff hφ).1 (Lp.memLp f)
  have hadm : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsAdmissible φ f :=
    fun f ↦ isAdmissible_of_memLp_mul_massRadius hφ one_le_two (hmem f)
  have hout : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ),
      MemLp (kernelOp φ Cφ f) 2 (fockMeasure φ) := fun f ↦
    (memLp_fockMeasure_iff hφc).2 (hLp φ μ hφ hd Cφ hCφ 2 one_le_two f (hmem f)).1
  obtain ⟨T, hT, hTf⟩ := exists_clm_of_eLpNorm_kernelOp_le hφc
    (volume_absolutelyContinuous_rhoFockMeasure hφ) (G := Cφ) hA.le
    (fun f ↦ (integrable_kernelOp hφ hε hCφ (hadm f)).2.1)
    (fun f ↦ by
      rw [eLpNorm_fockMeasure hφc, eLpNorm_rhoFockMeasure hφ]
      exact (hLp φ μ hφ hd Cφ hCφ 2 one_le_two f (hmem f)).2)
  refine ⟨T, hT, fun f ↦ ?_⟩
  have hcan : IsCanonicalSolution φ f (kernelOp φ Cφ f) :=
    (hsol f (hadm f)).2.2.2.2 ⟨kernelOp φ Cφ f, (hsol f (hadm f)).2.2.2.1,
      (memLp_fockMeasure_iff hφc).1 (hout f)⟩
  exact hcan.congr_ae .rfl (hTf f).symm

/-- `‖k_w e^{-φ} ρ‖₂ ≤ C ρ(w)`. -/
private theorem eLpNorm_normKernel_mul_massRadius_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        eLpNorm (fun z ↦ normKernel K w z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2
          volume ≤ ENNReal.ofReal (C * massRadius μ w) := by
  obtain ⟨C, ε, hC, hε, -, hk⟩ := norm_normKernel_le Cd
  obtain ⟨C1, hC1, h1⟩ := massRadius_rpow_mul_exp_le Cd hε two_pos 2
  obtain ⟨C2, hC2, h2⟩ := lemma2_7 Cd hε one_pos le_rfl
  refine ⟨C * Real.sqrt (C1 * C2), mul_pos hC (Real.sqrt_pos.2 (mul_pos hC1 hC2)),
    fun φ μ hφ hd K hK w ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hρc : Continuous (massRadius μ) := hμ.continuous_massRadius
  have hφc : Continuous φ := hφ.continuous
  set F := fun z ↦ normKernel K w z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ) with hF
  have hFm : AEStronglyMeasurable F volume := by
    have hkc : Continuous (normKernel K w) := (memFock_normKernel hφ hK w).1.1.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hFle : ∀ z, ‖F z‖ ≤ C * Real.exp (-phiDist μ z w ^ ε) := fun z ↦ by
    have hz := (hρ z).ne'
    rw [hF, norm_mul, norm_real, Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (hρ z)).le]
    refine (mul_le_mul_of_nonneg_right (hk φ μ hφ hd K hK w z)
      (mul_pos (Real.exp_pos _) (hρ z)).le).trans_eq ?_
    rw [Real.exp_neg (φ z)]
    field_simp
  have hpt : ∀ z, ‖F z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ 2) *
      (ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) *
        ENNReal.ofReal (C1 * massRadius μ w ^ 2 * Real.exp (-(1 * phiDist μ z w ^ ε)))) := by
    intro z
    have hz := hρ z
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hFle z) 2).trans ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
    rw [le_inv_mul_iff₀ (pow_pos hz 2)]
    have h := h1 μ hμ w z
    rw [Real.rpow_two, Real.rpow_two, phiDist_comm μ w z, div_self two_ne_zero] at h
    refine le_of_eq_of_le ?_ h
    congr 2
    push_cast
    ring
  have hint : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((C * Real.sqrt (C1 * C2) * massRadius μ w) ^ 2) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have e : ∫⁻ z, ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) *
          ENNReal.ofReal (C1 * massRadius μ w ^ 2 * Real.exp (-(1 * phiDist μ z w ^ ε))) =
        ∫⁻ z, ENNReal.ofReal (C1 * massRadius μ w ^ 2 * Real.exp (-(1 * phiDist μ z w ^ ε)))
          ∂sigmaMeasure μ := by
      rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      rfl
    have h := (h2 μ hμ w).2
    simp only [Real.rpow_zero, one_mul, mul_one] at h e
    simp only [one_mul]
    rw [e]
    simp only [ENNReal.ofReal_mul (show 0 ≤ C1 * massRadius μ w ^ 2 by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (mul_le_mul_right h _) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt (mul_pos hC1 hC2).le]
    congr 1
    ring
  exact eLpNorm_two_le_of_lintegral_sq hFm
    (mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) (hρ w).le) hint

/-- **Proposition 1.4**, third part: this operator is never compact. -/
theorem proposition1_4_not_compact (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f)) :
    ¬ IsCompactOperator T := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel (φ := φ) hφ.continuous
  obtain ⟨C, hC, hk⟩ := eLpNorm_normKernel_mul_massRadius_le Cd
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos
  have hw : Tendsto (fun n : ℕ ↦ (n : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  -- the data `k_n`, `n ∈ ℕ`
  have hg : ∀ n : ℕ, MemLp (normKernel K n) 2 (rhoFockMeasure φ μ) := fun n ↦
    (memLp_rhoFockMeasure_iff hφ).2 <| (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (hk φ μ hφ hd K hK n).trans_lt ENNReal.ofReal_lt_top
  refine not_isCompactOperator_of_testSolution hφ hK T hw (B := C) (fun n ↦ (hg n).toLp _)
    (fun n ↦ ?_) fun n ↦ ae_eq_testSolution hφ hK (hT _)
      ((volume_absolutelyContinuous_rhoFockMeasure hφ).ae_eq (hg n).coeFn_toLp)
  rw [Lp.norm_toLp, eLpNorm_rhoFockMeasure hφ]
  exact ENNReal.toReal_le_of_le_ofReal (mul_pos hC (hρ _)).le (hk φ μ hφ hd K hK n)

end WeightedFock
