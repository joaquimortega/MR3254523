/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel.Projection

/-!
# Theorem 1.2, second part: the kernel of the canonical solution

Theorem 1.2 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009) (`theorem1_2`).  With `G` the solution kernel of
`exists_solutionKernel`, the kernel of the second statement is `canonicalKernel φ K G`; its
estimates are `hasKernelBound_canonicalKernel` (in `CanonicalKernel.Bound`).

* For data with `f e^{-φ} ρ ∈ L²`, `kernelOp φ (canonicalKernel φ K G) f = v - P v`, where
  `v = kernelOp φ G f`, is the canonical solution (`isCanonicalSolution_kernelOp`).
* An entire admissible function is its own Bergman projection: apply the previous statement to
  `h ∂̄χ_n` for cutoffs `χ_n` and let `n → ∞`.
* For admissible `f` with a solution `v ∈ L²(e^{-2φ})`, the difference `kernelOp φ G f - v` is such
  an entire function, so `v - P v = kernelOp φ (canonicalKernel φ K G) f`
  (`isCanonicalSolution_kernelOp_of_exists`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `N = M - P M` for data with `f e^{-φ} ρ ∈ L²`: the canonical kernel gives the canonical
solution. -/
theorem isCanonicalSolution_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume) :
    IsCanonicalSolution φ f (kernelOp φ (canonicalKernel φ K G) f) := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hadm : IsAdmissible φ f := isAdmissible_of_memLp_mul_massRadius hφ one_le_two hf
  obtain ⟨A, -, HA⟩ := eLpNorm_kernelOp_le Cd hC hε
  have hv := (HA φ μ hφ hd G hG 2 one_le_two f hf).1
  exact (isCanonicalSolution_sub_bergmanProj hφc hK (hsol f hadm) hv).congr_ae .rfl
    (kernelOp_canonicalKernel_ae hφ hK hC hε hG hadm).symm

/-- For a compactly supported cutoff `χ` and an entire `h`, the kernel of the canonical solution
applied to `h ∂̄χ` gives `χ h - P (χ h)`. -/
private theorem sub_bergmanProj_ae_eq_kernelOp_mul_dbar {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) {χ : ℂ → ℝ} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχK : HasCompactSupport (cplx χ)) :
    (fun z ↦ cplx χ z * h z - bergmanProj φ K (fun w ↦ cplx χ w * h w) z) =ᵐ[volume]
      kernelOp φ (canonicalKernel φ K G) (fun w ↦ h w * dbar (cplx χ) w) := by
  have hφc : Continuous φ := hφ.continuous
  have hhc : Continuous h := hh.continuous
  have hec : Continuous fun ξ ↦ (Real.exp (-φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (cplx χ) := contDiff_cplx hχs
  set u : ℂ → ℂ := fun w ↦ cplx χ w * h w with hu
  set f : ℂ → ℂ := fun w ↦ h w * dbar (cplx χ) w
  have hfc : Continuous f :=
    hhc.mul (continuous_dbar (hχc.of_le (by exact_mod_cast le_top)))
  have hfK : HasCompactSupport f := (hasCompactSupport_dbar hχK).mul_left
  have huc : Continuous u := hχc.continuous.mul hhc
  have huK : HasCompactSupport u := hχK.mul_right
  have hweak : IsWeakDbarSol univ u f := by
    have h1 : ContDiff ℝ 1 u := (hχc.of_le (by exact_mod_cast le_top)).mul
      ((hh.differentiableOn.contDiffOn (n := 1) isOpen_univ).restrict_scalars ℝ
        |> contDiffOn_univ.1)
    refine (isWeakDbarSol_of_contDiffOn isOpen_univ h1.contDiffOn).congr MeasurableSet.univ
      (eqOn_refl _ _) fun w _ ↦ ?_
    have d1 : DifferentiableAt ℝ (cplx χ) w := hχc.differentiable (by simp) w
    have d2 : DifferentiableAt ℝ h w := (hh w).restrictScalars ℝ
    rw [hu, dbar_mul d1 d2, dbar_eq_zero_of_differentiableAt (hh w)]
    ring
  have hfL : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume :=
    (hfc.mul (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp hφc.neg).mul
      (continuous_massRadius_any μ)))).memLp_of_hasCompactSupport hfK.mul_right
  have huL : MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume :=
    (huc.mul hec).memLp_of_hasCompactSupport huK.mul_right
  exact (isCanonicalSolution_sub_bergmanProj hφc hK hweak huL).ae_eq hφc
    (isCanonicalSolution_kernelOp hφ hK hC hε hG hsol hfL)

/-- Dominated convergence for the Bergman projection: if `u_n` is eventually equal to `h` at every
point and `|u_n| ≤ |h|`, then `P u_n → P h`. -/
private theorem tendsto_bergmanProj_of_dominated {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {h : ℂ → ℂ}
    (ha : IsAdmissible φ h) {u : ℕ → ℂ → ℂ} (huc : ∀ n, Continuous (u n))
    (hdom : ∀ n w, ‖u n w‖ ≤ ‖h w‖) (hev : ∀ w, ∀ᶠ n : ℕ in atTop, u n w = h w) (z : ℂ) :
    Tendsto (fun n ↦ bergmanProj φ K (u n) z) atTop (𝓝 (bergmanProj φ K h z)) := by
  have hφc : Continuous φ := hφ.continuous
  have hKc : Continuous fun ξ ↦ K z ξ :=
    (hK.continuous hφc).comp (continuous_const.prodMk continuous_id)
  have he2 : Continuous fun ξ ↦ (Real.exp (-2 * φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hφc))
  refine tendsto_integral_of_dominated_convergence
    (fun ξ ↦ ‖K z ξ * h ξ * (Real.exp (-2 * φ ξ) : ℂ)‖)
    (fun n ↦ ((hKc.mul (huc n)).mul he2).aestronglyMeasurable)
    (integrable_bergmanProj hφ hK ha z).norm (fun n ↦ .of_forall fun ξ ↦ ?_)
    (.of_forall fun ξ ↦ ?_)
  · simp only [norm_mul]
    gcongr
    exact hdom n ξ
  · exact tendsto_const_nhds.congr' ((hev ξ).mono fun n hn ↦ by simp only [hn])

/-- For cutoffs `χ_n` equal to `1` on `D(0, n + 1)` with `|∂̄χ_n| = O(1/n)`, a kernel with the
estimates of Theorem 1.2 applied to `h ∂̄χ_n` tends to `0` at every point, if `h` is admissible. -/
private theorem tendsto_kernelOp_mul_dbar_cutoff {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) {h : ℂ → ℂ} (ha : IsAdmissible φ h) {χ : ℕ → ℂ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hχ01 : ∀ n w, 0 ≤ χ n w ∧ χ n w ≤ 1)
    (hχ1 : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) (2 * (n + 1) / 2), χ n w = 1)
    (hχd : ∀ (n : ℕ) (w : ℂ), ‖dbar (cplx (χ n)) w‖ ^ 2 ≤ C₀ * χ n w / (2 * (n + 1)) ^ 2)
    (z : ℂ) :
    Tendsto (fun n ↦ kernelOp φ G (fun w ↦ h w * dbar (cplx (χ n)) w) z) atTop (𝓝 0) := by
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨N, hN, Hint⟩ := ha.exists_integrable hφc
  obtain ⟨C₃, hC₃, H₃⟩ := exp_neg_phiDist_le Cd hε one_pos N
  have hρz := hμ.massRadius_pos z
  set D : ℝ := Real.exp (φ z) * C * (massRadius μ z)⁻¹ * C₃ *
    ((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * Real.sqrt C₀ with hD
  set I : ℝ := ∫ ζ, ‖h ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N) with hI
  have : 0 ≤ D := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ D * I * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D * I)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖z‖ + massRadius μ z)]
    with n hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ ζ, ‖(Real.exp (φ z - φ ζ) : ℂ) * G z ζ * (h ζ * dbar (cplx (χ n)) ζ)‖ ≤
      D * (1 / ((n : ℝ) + 1)) * (‖h ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N)) := by
    intro ζ
    by_cases h0 : dbar (cplx (χ n)) ζ = 0
    · simp only [h0, mul_zero, norm_zero]
      positivity
    have hζ : (n : ℝ) + 1 ≤ ‖ζ‖ := by
      by_contra hlt
      refine h0 ?_
      have hmem : ζ ∈ ball (0 : ℂ) (n + 1) := mem_ball_zero_iff.2 (not_le.1 hlt)
      have hone : cplx (χ n) =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
        have : χ n w = 1 := hχ1 n w (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
        simp [this]
      simp [dbar, hone.fderiv_eq]
    have hfar : massRadius μ z ≤ dist z ζ := by
      have : ‖ζ‖ ≤ ‖z‖ + dist z ζ := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_norm_add_norm_sub' ζ z
      linarith
    have h1 : ‖G z ζ‖ ≤ C * (massRadius μ z)⁻¹ *
        (C₃ * (((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * (1 + ‖ζ‖) ^ (-N))) := by
      refine (hG.far z ζ hfar).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h2 := (H₃ μ hμ z ζ).1
      rw [one_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (one_add_qdist_rpow_neg_le hμ z ζ hN) hC₃.le)
    have h3 : ‖dbar (cplx (χ n)) ζ‖ ≤ Real.sqrt C₀ * (1 / ((n : ℝ) + 1)) := by
      have h4 : ‖dbar (cplx (χ n)) ζ‖ ^ 2 ≤ (Real.sqrt C₀ * (1 / ((n : ℝ) + 1))) ^ 2 := by
        refine (hχd n ζ).trans ?_
        rw [mul_pow (Real.sqrt C₀), Real.sq_sqrt hC₀.le, one_div, inv_pow, ← div_eq_mul_inv]
        refine div_le_div₀ hC₀.le (mul_le_of_le_one_right hC₀.le (hχ01 n ζ).2) (by positivity) ?_
        exact pow_le_pow_left₀ hn1.le (by linarith) 2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
    have e : Real.exp (φ z - φ ζ) = Real.exp (φ z) * Real.exp (-φ ζ) := by
      rw [sub_eq_add_neg, Real.exp_add]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [e]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
    rw [hD]
    ring
  refine (norm_integral_le_of_norm_le ((Hint N le_rfl).const_mul _) (.of_forall key)).trans_eq ?_
  rw [integral_const_mul, ← hI]
  ring

/-- An entire admissible function is its own Bergman projection.  This is step (c) of the proof:
cut `h` off, apply the kernel of the canonical solution to `h ∂̄χ`, and let the cutoff grow. -/
private theorem ae_eq_bergmanProj {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (ha : IsAdmissible φ h) : h =ᵐ[volume] bergmanProj φ K h := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C₀, hC₀, Hχ⟩ := exists_cutoff
  have hr : ∀ n : ℕ, (0 : ℝ) < 2 * (n + 1) := fun n ↦ by positivity
  choose χ hχs hχ01 hχ1 hχsupp hχd using fun n : ℕ ↦ Hχ 0 (2 * (n + 1)) (hr n)
  have hχK : ∀ n, HasCompactSupport (cplx (χ n)) := by
    intro n
    refine hasCompactSupport_cplx (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) ?_)
    exact (subset_tsupport _).trans ((hχsupp n).trans ball_subset_closedBall)
  set u : ℕ → ℂ → ℂ := fun n w ↦ cplx (χ n) w * h w with hu
  have huc : ∀ n, Continuous (u n) := fun n ↦
    (contDiff_cplx (hχs n)).continuous.mul hh.continuous
  have hχev : ∀ w : ℂ, ∀ᶠ n : ℕ in atTop, u n w = h w := by
    intro w
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖w‖] with n hn
    have h1 : χ n w = 1 := by
      refine hχ1 n w (mem_ball_zero_iff.2 ?_)
      linarith
    simp [hu, h1]
  have hdom : ∀ n w, ‖u n w‖ ≤ ‖h w‖ := by
    intro n w
    rw [hu]
    simp only [cplx_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 n w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n w).2
  obtain ⟨C', ε', hC', hε', HC⟩ := hasKernelBound_canonicalKernel Cd hC hε
  have hCk := HC φ μ hφ hd K hK G hG
  filter_upwards [ae_all_iff.2 fun n ↦
    sub_bergmanProj_ae_eq_kernelOp_mul_dbar hφ hK hC hε hG hsol hh (hχs n) (hχK n)] with z hz
  have hL : Tendsto (fun n ↦ u n z - bergmanProj φ K (u n) z) atTop
      (𝓝 (h z - bergmanProj φ K h z)) :=
    (tendsto_const_nhds.congr' ((hχev z).mono fun n hn ↦ hn.symm)).sub
      (tendsto_bergmanProj_of_dominated hφ hK ha huc hdom hχev z)
  have hR : Tendsto (fun n ↦ u n z - bergmanProj φ K (u n) z) atTop (𝓝 0) :=
    (tendsto_kernelOp_mul_dbar_cutoff hφ hC' hε' hCk ha hC₀ hχ01 hχ1 hχd z).congr
      fun n ↦ (hz n).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique hL hR)

/-- The kernel `C` solves `∂̄u = f` for all admissible data, and it gives the canonical solution
whenever the equation has a solution in `L²(e^{-2φ})`. -/
theorem isCanonicalSolution_kernelOp_of_exists {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) :
    IsWeakDbarSol univ (kernelOp φ (canonicalKernel φ K G) f) f ∧
      ((∃ v : ℂ → ℂ, IsWeakDbarSol univ v f ∧
          MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) →
        IsCanonicalSolution φ f (kernelOp φ (canonicalKernel φ K G) f)) := by
  have hφc : Continuous φ := hφ.continuous
  have hv₁ := isAdmissible_kernelOp hφ hC hε hG hf
  have hae := kernelOp_canonicalKernel_ae hφ hK hC hε hG hf
  set v₁ := kernelOp φ G f
  have hsol₁ : IsWeakDbarSol univ v₁ f := hsol f hf
  refine ⟨?_, fun ⟨v, hv, hv2⟩ ↦ ?_⟩
  · have h1 := hsol₁.sub (isWeakDbarSol_bergmanProj hφ hK hv₁)
    rw [sub_zero] at h1
    exact h1.congr_ae (ae_restrict_of_ae hae.symm) .rfl
  · have hvadm : IsAdmissible φ v := isAdmissible_of_memLp one_le_two hv2
    have h0 := hsol₁.sub hv
    rw [sub_self] at h0
    obtain ⟨H, hH, hHae⟩ := h0.exists_differentiableOn_ae_eq isOpen_univ
    rw [Measure.restrict_univ] at hHae
    have hHd : Differentiable ℂ H := differentiableOn_univ.1 hH
    have hHadm : IsAdmissible φ H := (hv₁.sub hφc hvadm).congr_ae hHae
    have hrep := ae_eq_bergmanProj hφ hK hC hε hG hsol hHd hHadm
    have hP : ∀ z, bergmanProj φ K v₁ z = bergmanProj φ K v z + bergmanProj φ K H z := by
      intro z
      rw [bergmanProj, bergmanProj, bergmanProj, ← integral_add
        (integrable_bergmanProj hφ hK hvadm z) (integrable_bergmanProj hφ hK hHadm z)]
      refine integral_congr_ae (hHae.mono fun ξ hξ ↦ ?_)
      have e : v₁ ξ = v ξ + H ξ := by
        rw [← hξ, Pi.sub_apply, add_sub_cancel]
      simp only [e]
      ring
    refine (isCanonicalSolution_sub_bergmanProj hφc hK hv hv2).congr_ae .rfl ?_
    filter_upwards [hae, hHae, hrep] with z h1 h2 h3
    rw [h1, hP, ← h3, ← h2, Pi.sub_apply]
    ring

/-- **Theorem 1.2.**  There are `C, ε > 0`, depending only on the doubling constant, and kernels `G`
and `C_φ` with `|G(z, ζ)| ≤ C |z - ζ|⁻¹` for `|z - ζ| ≤ ρ(z)` and
`|G(z, ζ)| ≤ C ρ(z)⁻¹ exp(-d_φ(z, ζ)^ε)` for `|z - ζ| ≥ ρ(z)`, and the same for `C_φ`, such that
`u(z) = ∫ e^{φ(z)-φ(ζ)} G(z, ζ) f(ζ) dm(ζ)` solves `∂̄u = f`, and with `C_φ` instead of `G` it is
the canonical solution whenever there is a solution in `L²(e^{-2φ})`.  The data are the admissible
`f`: for them the two integrals converge for almost every `z`. -/
theorem theorem1_2 (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∃ G Cφ : ℂ → ℂ → ℂ, HasKernelBound μ C ε G ∧ HasKernelBound μ C ε Cφ ∧
        ∀ f, IsAdmissible φ f →
          (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ) ∧
          (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * Cφ z ζ * f ζ) ∧
          IsWeakDbarSol univ (kernelOp φ G f) f ∧ IsWeakDbarSol univ (kernelOp φ Cφ f) f ∧
            ((∃ v : ℂ → ℂ, IsWeakDbarSol univ v f ∧
                MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) →
              IsCanonicalSolution φ f (kernelOp φ Cφ f)) := by
  obtain ⟨C, ε, hC, hε, -, HG⟩ := exists_solutionKernel Cd
  obtain ⟨C', ε', hC', hε', HC⟩ := hasKernelBound_canonicalKernel Cd hC hε
  have hm : 0 < min ε ε' := lt_min hε hε'
  refine ⟨Real.exp 1 * max C C', min ε ε', mul_pos (Real.exp_pos _) (lt_max_of_lt_left hC), hm,
    fun φ μ hφ hd ↦ ?_⟩
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
  obtain ⟨G, hG, hsol⟩ := HG φ μ hφ hd
  have hCφ := HC φ μ hφ hd K hK G hG
  have hG' : HasKernelBound μ (Real.exp 1 * max C C') (min ε ε') G :=
    hG.mono hC.le hm (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  have hCφ' : HasKernelBound μ (Real.exp 1 * max C C') (min ε ε') (canonicalKernel φ K G) :=
    hCφ.mono hC'.le hm (min_le_right _ _)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨G, canonicalKernel φ K G, hG', hCφ', fun f hf ↦ ?_⟩
  have h := isCanonicalSolution_kernelOp_of_exists hφ hK hC hε hG hsol hf
  exact ⟨(integrable_kernelOp hφ hm hG' hf).2.1, (integrable_kernelOp hφ hm hCφ' hf).2.1,
    hsol f hf, h.1, h.2⟩

end WeightedFock
