/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Psi
public import WeightedFock.Berndtsson
public import WeightedFock.Diagonal
public import WeightedFock.Integrability

/-!
# Theorem 1.1: the pointwise estimate of the Bergman kernel

This file proves Theorem 1.1 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman
kernel of the weighted Fock space*, J. Geom. Anal. 19 (2009): if `Δφ` is doubling then
`|K(z, ζ)| ≤ C (ρ(z) ρ(ζ))⁻¹ e^{φ(z)+φ(ζ)} / exp((|z - ζ|/ρ(z))^ε)` (`theorem1_1`), and the form
of the estimate with the distance `d_φ` (`theorem1_1_phiDist`).

When the discs `D(z)` and `D(ζ)` are disjoint (`norm_sq_le_exp_neg_psi`), one takes a cutoff `χ` at
`ζ` and the solution `u = κ_z χ - P(κ_z χ)`, `κ_z = conj K(z, ·)`, which is orthogonal to `F²_φ`,
and applies Berndtsson's theorem with the auxiliary subharmonic function `ψ` centred at `ζ`.  The
mean value inequality at `ζ` for `κ_z`, and at `z` for `u`, which is holomorphic there, give the
estimate.  When the discs meet, it follows from the estimate on the diagonal.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `|∂̄ (f((w - ζ)/r))| ≤ M / r` for a real function `f` with `‖Df‖ ≤ M`. -/
private lemma norm_dbar_cplx_comp_rescale_le {f : ℂ → ℝ} (hf : Differentiable ℝ f) {M r : ℝ}
    (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (hr : 0 < r) (ζ w : ℂ) :
    ‖dbar (cplx fun w ↦ f (r⁻¹ • (w - ζ))) w‖ ≤ M / r := by
  have hfc : Differentiable ℝ (cplx f) := Complex.ofRealCLM.differentiable.comp hf
  have hb : ∀ x, ‖dbar (cplx f) x‖ ≤ M := by
    intro x
    have h1 : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (cplx f) x v‖ ≤ M := fun v hv ↦ by
      have e : HasFDerivAt (cplx f) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
      rw [e.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact ((fderiv ℝ f x).le_opNorm v).trans (by rw [hv, mul_one]; exact hM x)
    have h2 := (norm_add_le (fderiv ℝ (cplx f) x 1) (I * fderiv ℝ (cplx f) x I)).trans
      (add_le_add (h1 1 norm_one) (by simpa using h1 I Complex.norm_I))
    rw [dbar, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  have hh : HasDerivAt (fun w : ℂ ↦ (r : ℂ)⁻¹ * (w - ζ)) (r : ℂ)⁻¹ w := by
    simpa using ((hasDerivAt_id w).sub_const ζ).const_mul (r : ℂ)⁻¹
  have e : (cplx fun w ↦ f (r⁻¹ • (w - ζ))) = fun w ↦ cplx f ((r : ℂ)⁻¹ * (w - ζ)) := by
    ext w; simp only [cplx_apply, Complex.real_smul, Complex.ofReal_inv]
  rw [e, dbar_comp_of_differentiableAt (hfc _) hh.differentiableAt, hh.deriv, norm_mul,
    RCLike.norm_conj, norm_inv, Complex.norm_of_nonneg hr.le, ← div_eq_mul_inv]
  gcongr
  exact hb _

/-- A smooth cutoff function: `χ = 1` on `D(ζ, r/2)`, the support is in `D(ζ, r)` and
`|∂̄χ|² ≤ C χ / r²`. -/
theorem exists_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℂ) (r : ℝ), 0 < r → ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ (∀ w ∈ ball ζ (r / 2), χ w = 1) ∧
        tsupport χ ⊆ ball ζ r ∧ ∀ w, ‖dbar (cplx χ) w‖ ^ 2 ≤ C * χ w / r ^ 2 := by
  let η : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := η.contDiff
  obtain ⟨M, hM⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (η.hasCompactSupport.fderiv ℝ)
  refine ⟨4 * M ^ 2 + 1, by positivity, fun ζ r hr ↦ ?_⟩
  set h : ℂ → ℂ := fun w ↦ r⁻¹ • (w - ζ) with hh
  have hnorm : ∀ w, ‖h w‖ = dist w ζ / r := fun w ↦ by
    simp [hh, abs_of_pos hr, dist_eq_norm, div_eq_inv_mul]
  have hhd : ContDiff ℝ (⊤ : ℕ∞) h := (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ η (h w)) := hη.comp hhd
  refine ⟨fun w ↦ η (h w) * η (h w), hf.mul hf, fun w ↦ ?_, fun w hw ↦ ?_, ?_, fun w ↦ ?_⟩
  · refine ⟨mul_self_nonneg _, ?_⟩
    calc η (h w) * η (h w) ≤ 1 * 1 := by gcongr <;> first | exact η.le_one | exact η.nonneg
      _ = 1 := one_mul 1
  · have : η (h w) = 1 := by
      refine η.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, hnorm]
      rw [mem_ball] at hw
      change _ ≤ 1 / 2
      rw [div_le_iff₀ hr]; linarith
    simp [this]
  · have hsub : Function.support (fun w ↦ η (h w) * η (h w)) ⊆ closedBall ζ (3 / 4 * r) := by
      intro w hw
      have h1 : h w ∈ Function.support η := left_ne_zero_of_mul hw
      rw [η.support_eq, mem_ball_zero_iff, hnorm] at h1
      change _ < 3 / 4 at h1
      rw [div_lt_iff₀ hr] at h1
      exact mem_closedBall.2 h1.le
    exact (closure_minimal hsub isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  · have hd : DifferentiableAt ℝ (cplx fun w ↦ η (h w)) w :=
      (Complex.ofRealCLM.contDiff.comp hf).differentiable (by simp) w
    have e : (cplx fun w ↦ η (h w) * η (h w)) =
        fun w ↦ (cplx fun w ↦ η (h w)) w * (cplx fun w ↦ η (h w)) w := by
      ext; simp [cplx_apply]
    have hbd : ‖dbar (cplx fun w ↦ η (h w)) w‖ ≤ M / r :=
      norm_dbar_cplx_comp_rescale_le (hη.differentiable (by simp)) hM hr ζ w
    rw [e, dbar_mul hd hd]
    have hn : ‖(cplx fun w ↦ η (h w)) w‖ = η (h w) := by
      rw [cplx_apply, Complex.norm_real, Real.norm_of_nonneg η.nonneg]
    have h8 : ‖dbar (cplx fun w ↦ η (h w)) w * (cplx fun w ↦ η (h w)) w +
        (cplx fun w ↦ η (h w)) w * dbar (cplx fun w ↦ η (h w)) w‖ ≤
          2 * η (h w) * (M / r) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hn]
      have := mul_le_mul_of_nonneg_left hbd (η.nonneg (x := h w))
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) h8 2).trans ?_
    have h9 : (2 * η (h w) * (M / r)) ^ 2 = 4 * M ^ 2 * (η (h w) * η (h w)) / r ^ 2 := by ring
    rw [h9]
    gcongr
    · exact mul_self_nonneg _
    · linarith

/-- `ρ⁻²`-bound of the cutoff term: the pointwise estimate of the right side of
Berndtsson's inequality (step 3). -/
private lemma norm_sq_mul_div_le_cutoff {χ ρ : ℂ → ℝ} {k d : ℂ → ℂ} {φ ψ D : ℂ → ℝ} {ζ : ℂ}
    {A A₃ Cc : ℝ}
    (hA : 0 < A) (hCc : 0 ≤ Cc) (hρζ : 0 < ρ ζ) (hρ : ∀ w, 0 < ρ w)
    (hχ0 : ∀ w, 0 ≤ χ w) (hsupp : ∀ w, χ w ≠ 0 → ρ w ≤ A₃ * ρ ζ ∧ ψ w ≤ 2)
    (hd : ∀ w, ‖d w‖ ^ 2 ≤ Cc * χ w / ρ ζ ^ 2) (hD : ∀ w, A⁻¹ / ρ w ^ 2 / 4 ≤ D w) (w : ℂ) :
    ‖k w * d w‖ ^ 2 / D w * Real.exp (-2 * φ w + 2 * ψ w) ≤
      4 * A * Cc * A₃ ^ 2 * Real.exp 4 * (‖k w‖ ^ 2 * χ w * Real.exp (-2 * φ w)) := by
  have hρw := hρ w
  have hD0 : 0 < D w := lt_of_lt_of_le (by positivity) (hD w)
  by_cases hχ : χ w = 0
  · have : d w = 0 := by
      have h := hd w
      rw [hχ, mul_zero, zero_div] at h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
    simp [this, hχ]
  obtain ⟨h1, h2⟩ := hsupp w hχ
  have h3 : (D w)⁻¹ ≤ 4 * A * (A₃ * ρ ζ) ^ 2 := by
    have : (D w)⁻¹ ≤ (A⁻¹ / ρ w ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (hD w)
    refine this.trans ?_
    have e : (A⁻¹ / ρ w ^ 2 / 4)⁻¹ = 4 * A * ρ w ^ 2 := by field_simp
    rw [e]
    gcongr
  have h4 : Real.exp (-2 * φ w + 2 * ψ w) ≤ Real.exp 4 * Real.exp (-2 * φ w) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h5 : ‖k w * d w‖ ^ 2 ≤ ‖k w‖ ^ 2 * (Cc * χ w / ρ ζ ^ 2) := by
    rw [norm_mul, mul_pow]; gcongr; exact hd w
  have h6 : 0 ≤ Cc * χ w / ρ ζ ^ 2 := div_nonneg (mul_nonneg hCc (hχ0 w)) (sq_nonneg _)
  calc ‖k w * d w‖ ^ 2 / D w * Real.exp (-2 * φ w + 2 * ψ w)
      = ‖k w * d w‖ ^ 2 * (D w)⁻¹ * Real.exp (-2 * φ w + 2 * ψ w) := by rw [div_eq_mul_inv]
    _ ≤ (‖k w‖ ^ 2 * (Cc * χ w / ρ ζ ^ 2)) * (4 * A * (A₃ * ρ ζ) ^ 2) *
        (Real.exp 4 * Real.exp (-2 * φ w)) := by
      gcongr
    _ = _ := by field_simp

/-- Step 4: the mean value inequality for the weight `Φ - ψ`, translated back to `(φ, ρ)`. -/
private lemma norm_sq_le_of_meanValue_sub {φ Φ ψ : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ} {s S : Set ℂ}
    {A A' C₂ R Rν J : ℝ}
    (hC₂ : 0 ≤ C₂) (hR : 0 < R) (hRν : 0 < Rν) (hRR : R ≤ A' * Rν)
    (hB : ∀ w, |φ w - Φ w| ≤ A) (hJ : 0 ≤ J) (hsS : s ⊆ S)
    (hmv : ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-2 * (Φ z - ψ z))) ≤
      ENNReal.ofReal (C₂ / Rν ^ 2) *
        ∫⁻ w in s, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * (Φ w - ψ w))))
    (hint : ∫⁻ w in S, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ψ w)) ≤
      ENNReal.ofReal J) :
    ‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z) ≤
      Real.exp (4 * A) * C₂ * A' ^ 2 * J / R ^ 2 := by
  have h1 : ∫⁻ w in s, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * (Φ w - ψ w))) ≤
      ENNReal.ofReal (Real.exp (2 * A) * J) := by
    calc _ ≤ ∫⁻ w in S, ENNReal.ofReal (Real.exp (2 * A)) *
          ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ψ w)) := by
          refine (lintegral_mono_set hsS).trans (lintegral_mono fun w ↦ ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
          have := (abs_le.1 (hB w)).2
          gcongr
          linarith
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ENNReal.ofReal_mul (Real.exp_nonneg _)]
          gcongr
  have h2 : ‖u z‖ ^ 2 * Real.exp (-2 * (Φ z - ψ z)) ≤
      C₂ / Rν ^ 2 * (Real.exp (2 * A) * J) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine hmv.trans ?_
    rw [ENNReal.ofReal_mul (p := C₂ / Rν ^ 2) (by positivity)]
    gcongr
  have h3 : C₂ / Rν ^ 2 ≤ C₂ * A' ^ 2 / R ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : R ^ 2 ≤ (A' * Rν) ^ 2 := pow_le_pow_left₀ hR.le hRR 2
    calc C₂ * R ^ 2 ≤ C₂ * (A' * Rν) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : Real.exp (-2 * φ z + 2 * ψ z) ≤
      Real.exp (2 * A) * Real.exp (-2 * (Φ z - ψ z)) := by
    rw [← Real.exp_add]
    have := (abs_le.1 (hB z)).1
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)
      ≤ Real.exp (2 * A) * (‖u z‖ ^ 2 * Real.exp (-2 * (Φ z - ψ z))) := by
        rw [mul_left_comm]; gcongr
    _ ≤ Real.exp (2 * A) * (C₂ * A' ^ 2 / R ^ 2 * (Real.exp (2 * A) * J)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
          (Real.exp_nonneg _)
    _ = _ := by
        have : Real.exp (4 * A) = Real.exp (2 * A) * Real.exp (2 * A) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]; ring

/-- Step 2: the function `u = κ_z χ - P(κ_z χ)`, with `κ_z = conj K(z, ·)`, and the
properties of `u` that steps 3 and 4 use. -/
private lemma exists_orthogonal_solution {φ χ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) (z : ℂ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) {U : Set ℂ} (hzU : z ∈ U)
    (hχU : ∀ w ∈ U, χ w = 0) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧
      MemLp (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume ∧
      (∀ h, MemFock φ 2 h → ∫ w, u w * conj (h w) * (Real.exp (-2 * φ w) : ℂ) = 0) ∧
      (∀ w, dbar u w = conj (K z w) * dbar (cplx χ) w) ∧
      DifferentiableOn ℂ u U ∧
      ‖u z‖ = ∫ w, ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) := by
  set k : ℂ → ℂ := fun w ↦ conj (K z w) with hk
  have hkF : MemFock φ 2 k := hK.memFock z
  set g : ℂ → ℂ := fun w ↦ k w * cplx χ w with hg
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (cplx χ) := Complex.ofRealCLM.contDiff.comp hχ
  have hsmooth : ∀ f : ℂ → ℂ, Differentiable ℂ f → ContDiff ℝ 1 f := fun f hf ↦
    (hf.contDiff (n := 1)).restrict_scalars ℝ
  have hgC : ContDiff ℝ 1 g := (hsmooth k hkF.1).mul (hχc.of_le (by exact_mod_cast le_top))
  have hgL : MemLp (fun w ↦ g w * (Real.exp (-φ w) : ℂ)) 2 volume := by
    refine hkF.2.of_le ?_ (Eventually.of_forall fun w ↦ ?_)
    · exact (hgC.continuous.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp hφ.neg))).aestronglyMeasurable
    · simp only [hg, cplx_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hχ01 w).1]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (hχ01 w).2
  have hP := hK.memFock_bergmanProj hφ hgL
  have hPz : bergmanProj φ K g z =
      ((∫ w, ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) : ℝ) : ℂ) := by
    rw [bergmanProj, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [hg, hk, cplx_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj']
    ring
  have hg0 : ∀ w ∈ U, g w = 0 := fun w hw ↦ by simp [hg, cplx_apply, hχU w hw]
  refine ⟨fun w ↦ g w - bergmanProj φ K g w, hgC.sub (hsmooth _ hP.1), ?_,
    fun h hh ↦ hK.integral_sub_bergmanProj_mul_conj hφ hgL hh, fun w ↦ ?_, ?_, ?_⟩
  · simp only [sub_mul]
    exact hgL.sub hP.2
  · have hkd : DifferentiableAt ℝ k w := (hkF.1 w).restrictScalars ℝ
    have hχd : DifferentiableAt ℝ (cplx χ) w := hχc.differentiable (by simp) w
    rw [dbar_sub (f := g) (hgC.differentiable one_ne_zero w) ((hP.1 w).restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt (hP.1 w), sub_zero]
    change dbar (fun w ↦ k w * cplx χ w) w = _
    rw [dbar_mul hkd hχd, dbar_eq_zero_of_differentiableAt (hkF.1 w)]
    simp [hk]
  · refine (hP.1.neg.differentiableOn (s := U)).congr fun w hw ↦ ?_
    simp [hg0 w hw]
  · have h0 : 0 ≤ ∫ w, ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) :=
      integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hχ01 w).1)
        (Real.exp_nonneg _)
    simp only [hg0 z hzU, zero_sub, norm_neg, hPz, Complex.norm_real, Real.norm_of_nonneg h0]

/-- The weighted norm of `κ_z = conj K(z, ·)` with the cutoff is finite. -/
private lemma integrable_norm_sq_mul_cutoff {φ χ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) (z : ℂ) (hχ : Continuous χ) (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) :
    Integrable fun w ↦ ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) := by
  have hkF := hK.memFock z
  have h := (memLp_two_iff_integrable_sq_norm hkF.2.aestronglyMeasurable).1 hkF.2
  have hkc : Continuous fun w ↦ ‖K z w‖ := by
    simpa only [RCLike.norm_conj] using hkF.1.continuous.norm
  refine h.mono' (((hkc.pow 2).mul hχ).mul
    (Real.continuous_exp.comp (continuous_const.mul hφ))).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ ?_)
  have h1 := (hχ01 w).1
  have e : 2 * -φ w = -2 * φ w := by ring
  rw [Real.norm_of_nonneg (by positivity), norm_mul_ofReal_exp_sq, RCLike.norm_conj, e]
  gcongr
  exact mul_le_of_le_one_right (sq_nonneg _) (hχ01 w).2

/-- Step 1: the mean value inequality at `ζ`, where the cutoff is `1` on `D^{1/2}(ζ)`. -/
private lemma norm_sq_mul_exp_le_of_meanValue {φ χ : ℂ → ℝ} {k : ℂ → ℂ} {μ : Measure ℂ} {ζ : ℂ}
    {C₁ I₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (hρζ : 0 < massRadius μ ζ) (hI0 : 0 ≤ I₀)
    (hχ1 : ∀ w ∈ ball ζ (massRadius μ ζ / 2), χ w = 1)
    (hlint : ∫⁻ w, ENNReal.ofReal (‖k w‖ ^ 2 * χ w * Real.exp (-2 * φ w)) = ENNReal.ofReal I₀)
    (hmv : ENNReal.ofReal (‖k ζ‖ ^ 2 * Real.exp (-2 * φ ζ)) ≤
      ENNReal.ofReal (C₁ / massRadius μ ζ ^ 2) *
        ∫⁻ w in rhoBall μ ζ (1 / 2), ENNReal.ofReal (‖k w‖ ^ 2 * Real.exp (-2 * φ w))) :
    ‖k ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤ C₁ / massRadius μ ζ ^ 2 * I₀ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_mul (p := C₁ / massRadius μ ζ ^ 2) (by positivity), ← hlint]
  refine hmv.trans (mul_le_mul_right ?_ _)
  refine le_trans (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_)
    (setLIntegral_le_lintegral (rhoBall μ ζ (1 / 2)) _)
  have : χ w = 1 := hχ1 w (by rwa [rhoBall, one_div_mul_eq_div] at hw)
  rw [this, mul_one]

/-- Step 3: the estimate of `u` in `L²(e^{-2φ+2ψ})` by Berndtsson's theorem. -/
private lemma lintegral_norm_sq_solution_le {φ Φ ψ χ : ℂ → ℝ} {u k : ℂ → ℂ} {μ : Measure ℂ}
    {Cd' : ℝ≥0} {ζ : ℂ}
    {A A₃ Cc κ I₀ : ℝ} (hφc : Continuous φ) (hΦ : IsRegularization φ μ Φ Cd' A)
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ w, 0 ≤ ψ w) (hρ : ∀ w, 0 < massRadius μ w) (hA : 0 < A)
    (hCc : 0 ≤ Cc) (hκ : κ = A⁻¹ * Real.exp (-(4 * A)) / 64)
    (hdz : ∀ w, ‖dz (cplx ψ) w‖ ^ 2 ≤ κ / massRadius μ w ^ 2) (hψs : ∀ w, 0 ≤ ddbar ψ w)
    (huC : ContDiff ℝ 1 u) (huL : MemLp (fun w ↦ u w * (Real.exp (-φ w) : ℂ)) 2 volume)
    (huo : ∀ h, MemFock φ 2 h → ∫ w, u w * conj (h w) * (Real.exp (-2 * φ w) : ℂ) = 0)
    (hud : ∀ w, dbar u w = k w * dbar (cplx χ) w) (hχ0 : ∀ w, 0 ≤ χ w)
    (hsupp : ∀ w, χ w ≠ 0 → massRadius μ w ≤ A₃ * massRadius μ ζ ∧ ψ w ≤ 2)
    (hχd : ∀ w, ‖dbar (cplx χ) w‖ ^ 2 ≤ Cc * χ w / massRadius μ ζ ^ 2)
    (hlint : ∫⁻ w, ENNReal.ofReal (‖k w‖ ^ 2 * χ w * Real.exp (-2 * φ w)) =
      ENNReal.ofReal I₀) :
    ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ψ w)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * A) * (4 * A * Cc * A₃ ^ 2 * Real.exp 4) * I₀) := by
  have hD : ∀ w, A⁻¹ / massRadius μ w ^ 2 / 4 ≤ ddbar Φ w := fun w ↦ by
    have := hΦ.le_laplacian w
    rw [ddbar]; linarith
  have hD0 : ∀ w, 0 < ddbar Φ w := fun w ↦ by
    have := hρ w
    exact lt_of_lt_of_le (by positivity) (hD w)
  have hB := berndtsson (φ := φ) (Φ := Φ) (ψ := ψ) hφc
    (hΦ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) hψ
    hψ0 hψs hΦ.abs_sub_le hD0
    (fun w ↦ by
      have h1 := hdz w
      have h2 : 16 * Real.exp (4 * A) * (κ / massRadius μ w ^ 2) =
          A⁻¹ / massRadius μ w ^ 2 / 4 := by
        rw [hκ, Real.exp_neg]; field_simp; ring
      refine le_trans ?_ (h2.le.trans (hD w))
      gcongr) huC huL huo
  refine hB.trans ?_
  have h4 : ∫⁻ w, ENNReal.ofReal
        (‖dbar u w‖ ^ 2 / ddbar Φ w * Real.exp (-2 * φ w + 2 * ψ w)) ≤
      ENNReal.ofReal (4 * A * Cc * A₃ ^ 2 * Real.exp 4) * ENNReal.ofReal I₀ := by
    rw [← hlint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), hud]
    refine ENNReal.ofReal_le_ofReal ?_
    exact norm_sq_mul_div_le_cutoff (χ := χ) (ρ := massRadius μ) (k := k)
      (d := dbar (cplx χ)) (φ := φ) (ψ := ψ) (D := ddbar Φ) (ζ := ζ) hA hCc
      (hρ ζ) hρ (fun w ↦ hχ0 w) hsupp hχd hD w
  refine (mul_le_mul_right h4 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- On the support of the cutoff at `ζ`, `ρ` is comparable to `ρ(ζ)` from above and `ψ ≤ 2`. -/
private lemma le_of_cutoff_ne_zero {μ : Measure ℂ} {χ : ℂ → ℝ} {ζ w : ℂ} {A₃ γ ε : ℝ}
    (hρ : ∀ x, 0 < massRadius μ x) (hA₃ : 0 < A₃)
    (hcor : ∀ r : ℝ, 1 ≤ r → dist ζ w ≤ r * massRadius μ ζ →
      A₃⁻¹ * r ^ (-γ) ≤ massRadius μ ζ / massRadius μ w)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hχs : tsupport χ ⊆ ball ζ (massRadius μ ζ)) (hw : χ w ≠ 0) :
    massRadius μ w ≤ A₃ * massRadius μ ζ ∧ psi μ ε ζ w ≤ 2 := by
  have hwb : dist w ζ < massRadius μ ζ := hχs (subset_tsupport _ hw)
  constructor
  · have h := hcor 1 le_rfl (by rw [dist_comm, one_mul]; exact hwb.le)
    rw [Real.one_rpow, mul_one, le_div_iff₀ (hρ w), inv_mul_le_iff₀ hA₃] at h
    exact h
  · have hx : ‖(w - ζ) / (massRadius μ ζ : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ ζ).le, div_le_one (hρ ζ),
        ← dist_eq_norm]
      exact hwb.le
    have h1 := avgPow_le hε0 hε1 ((w - ζ) / (massRadius μ ζ : ℂ))
    have h2 := Real.rpow_le_one (norm_nonneg _) hx hε0.le
    rw [psi]; linarith

/-- `I² e^{-a} ≤ C I / R²` implies `I ≤ C e^a / R²`. -/
private lemma le_of_sq_mul_exp_neg_le {I a C R : ℝ} (hI : 0 ≤ I) (hC : 0 ≤ C) (hR : 0 < R)
    (h : I ^ 2 * Real.exp (-a) ≤ C * I / R ^ 2) : I ≤ C * Real.exp a / R ^ 2 := by
  rcases hI.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h1 : I * Real.exp (-a) ≤ C / R ^ 2 := by
    refine le_of_mul_le_mul_left ?_ h0
    calc I * (I * Real.exp (-a)) = I ^ 2 * Real.exp (-a) := by ring
      _ ≤ C * I / R ^ 2 := h
      _ = I * (C / R ^ 2) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact h1.trans_eq (by ring)

/-- The mean value inequality at `ζ` and the bound for `I` give the estimate (17). -/
private lemma le_mul_exp_of_step_bounds {X I C₁ C₅ a b p R S : ℝ} (hC₁ : 0 ≤ C₁) (hR : 0 < R)
    (hS : 0 < S) (h1 : X * Real.exp (-2 * b) ≤ C₁ / S ^ 2 * I)
    (h5 : I ≤ C₅ * Real.exp (2 * a - 2 * p) / R ^ 2) :
    X ≤ C₁ * C₅ * (1 / (R ^ 2 * S ^ 2)) * Real.exp (2 * a + 2 * b - 2 * p) := by
  have h7 : X ≤ C₁ / S ^ 2 * I * Real.exp (2 * b) := by
    have e : Real.exp (-2 * b) * Real.exp (2 * b) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (2 * b))
    rwa [mul_assoc, e, mul_one] at this
  have h8 : Real.exp (2 * a + 2 * b - 2 * p) = Real.exp (2 * a - 2 * p) * Real.exp (2 * b) := by
    rw [← Real.exp_add]; ring_nf
  calc X ≤ C₁ / S ^ 2 * I * Real.exp (2 * b) := h7
    _ ≤ C₁ / S ^ 2 * (C₅ * Real.exp (2 * a - 2 * p) / R ^ 2) * Real.exp (2 * b) := by gcongr
    _ = _ := by rw [h8]; field_simp

/-- The estimate (17): if `D(z) ∩ D(ζ) = ∅` then
`|K(z, ζ)|² ≤ C ρ(z)⁻² ρ(ζ)⁻² e^{2φ(z)+2φ(ζ)-2ψ(z)}`, where `ψ` is centred at `ζ`. -/
theorem norm_sq_le_exp_neg_psi (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ, Disjoint (rhoBall μ z 1) (rhoBall μ ζ 1) →
        ‖K z ζ‖ ^ 2 ≤ C * (1 / (massRadius μ z ^ 2 * massRadius μ ζ ^ 2)) *
          Real.exp (2 * φ z + 2 * φ ζ - 2 * psi μ ε ζ z) := by
  obtain ⟨Cd', A, hA1, hreg⟩ := proposition2_9 Cd
  have hA : 0 < A := one_pos.trans_le hA1
  set κ : ℝ := A⁻¹ * Real.exp (-(4 * A)) / 64 with hκ
  obtain ⟨ε₁, hε₁, hε₁1, h32⟩ := lemma3_2 Cd (κ := κ) (by positivity)
  obtain ⟨ε₂, Cd'', A', hε₂, -, hA'1, h33⟩ := lemma3_3 Cd Cd' A
  have hA' : 0 < A' := one_pos.trans_le hA'1
  set ε := min ε₁ ε₂
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt hε₁1
  obtain ⟨C₁, hC₁, h28a⟩ := lemma2_8a Cd (r := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h28b⟩ := lemma2_8a Cd'' (r := 1 / A') (by positivity)
  obtain ⟨A₃, γ, hA₃1, -, hcor⟩ := corollary3 Cd
  have hA₃ : 0 < A₃ := one_pos.trans_le hA₃1
  obtain ⟨Cc, hCc, hcut⟩ := exists_cutoff
  set C₄ : ℝ := 4 * Real.exp (4 * A) * (4 * A * Cc * A₃ ^ 2 * Real.exp 4)
  have : 0 < C₄ := by positivity
  set C₅ : ℝ := Real.exp (4 * A) * C₂ * A' ^ 2 * C₄ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₁ * C₅, ε, by positivity, hε0, hε1, fun φ μ hφ hd K hK z ζ hdisj ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨Φ, hΦ⟩ := hreg φ μ hφ hd
  obtain ⟨ν, hν, hνd, hρν⟩ := h33 ε hε0 (min_le_right _ _) φ μ hφ hd Φ hΦ ζ
  have hνμ := hν.isDoublingMeasure hνd
  obtain ⟨χ, hχ, hχ01, hχ1, hχs, hχd⟩ := hcut ζ (massRadius μ ζ) (hρ ζ)
  have hzU : z ∈ rhoBall μ z 1 := by
    rw [rhoBall, one_mul]; exact mem_ball_self (hρ z)
  have hχU : ∀ w ∈ rhoBall μ z 1, χ w = 0 := fun w hw ↦ by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ Set.disjoint_left.1 hdisj hw ?_
    rw [rhoBall, one_mul]; exact hχs h
  obtain ⟨u, huC, huL, huo, hud, huh, huz⟩ :=
    exists_orthogonal_solution hφc hK z hχ hχ01 (U := rhoBall μ z 1) hzU hχU
  set I₀ : ℝ := ∫ w, ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w)
  have hint := integrable_norm_sq_mul_cutoff hφc hK z hχ.continuous hχ01
  have hnn : ∀ w, 0 ≤ ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) := fun w ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hχ01 w).1) (Real.exp_nonneg _)
  have hI0 : 0 ≤ I₀ := integral_nonneg hnn
  have hlint : ∫⁻ w, ENNReal.ofReal (‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w)) =
      ENNReal.ofReal I₀ :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
  -- step 3
  set ψ : ℂ → ℝ := psi μ ε ζ
  have hψ32 := fun w ↦ h32 ε hε0 (min_le_left _ _) μ hμ ζ w
  have hsupp : ∀ w, χ w ≠ 0 → massRadius μ w ≤ A₃ * massRadius μ ζ ∧ ψ w ≤ 2 := fun w ↦
    le_of_cutoff_ne_zero hρ hA₃ (fun r hr h ↦ (hcor μ hμ ζ w r hr h).1) hε0 hε1.le hχs
  have h3 : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ψ w)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * A) * (4 * A * Cc * A₃ ^ 2 * Real.exp 4) * I₀) :=
    lintegral_norm_sq_solution_le hφc hΦ (contDiff_psi μ hε0 ζ) (fun w ↦ avgPow_nonneg _ _)
      hρ hA hCc.le hκ
      (fun w ↦ (hψ32 w).1) (fun w ↦ (hψ32 w).2.1) huC huL huo hud (fun w ↦ (hχ01 w).1)
      hsupp hχd (by simpa only [RCLike.norm_conj] using hlint)
  -- step 4
  have hrν : rhoBall ν z (1 / A') ⊆ rhoBall μ z 1 := by
    refine ball_subset_ball ?_
    rw [one_mul, one_div, inv_mul_le_iff₀ hA']
    exact (hρν z).1
  have h4 : ‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z) ≤
      Real.exp (4 * A) * C₂ * A' ^ 2 * (C₄ * I₀) / massRadius μ z ^ 2 :=
    norm_sq_le_of_meanValue_sub (s := rhoBall ν z (1 / A')) (S := univ) hC₂.le (hρ z)
      (hνμ.massRadius_pos z)
      (hρν z).2 hΦ.abs_sub_le (by positivity) (subset_univ _)
      (h28b _ ν hν hνd u z (huh.mono hrν)) (by rwa [Measure.restrict_univ])
  have h5 : I₀ ≤ C₅ * Real.exp (2 * φ z - 2 * ψ z) / massRadius μ z ^ 2 := by
    refine le_of_sq_mul_exp_neg_le hI0 hC₅0.le (hρ z) ?_
    have e : -(2 * φ z - 2 * ψ z) = -2 * φ z + 2 * ψ z := by ring
    rw [huz] at h4
    rw [e]
    refine h4.trans_eq ?_
    rw [hC₅]; ring
  have h1 : ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤ C₁ / massRadius μ ζ ^ 2 * I₀ :=
    norm_sq_mul_exp_le_of_meanValue hC₁.le (hρ ζ) hI0 (fun w hw ↦ hχ1 w hw) hlint
      (by simpa only [RCLike.norm_conj] using
        h28a φ μ hφ hd (fun w ↦ conj (K z w)) ζ (hK.memFock z).1.differentiableOn)
  exact le_mul_exp_of_step_bounds hC₁.le (hρ z) (hρ ζ) h1 h5

/-- **Theorem 1.1.**  There are `C, ε > 0`, depending only on the doubling constant of `Δφ`, with
`|K(z, ζ)| ≤ C (ρ(z) ρ(ζ))⁻¹ e^{φ(z)+φ(ζ)} / exp((|z - ζ|/ρ(z))^ε)`. -/
theorem theorem1_1 (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp ((dist z ζ / massRadius μ z) ^ ε)) := by
  obtain ⟨C₀, ε, hC₀, hε0, hε1, H⟩ := norm_sq_le_exp_neg_psi Cd
  obtain ⟨C₁, hC₁, H1⟩ := proposition2_11 Cd
  obtain ⟨A, γ, hA1, hγ0, hcor⟩ := corollary3 Cd
  have : 0 < A := one_pos.trans_le hA1
  set B : ℝ := 1 + A * 2 ^ γ with hB
  have : 0 ≤ B := by positivity
  refine ⟨√C₀ + C₁ * Real.exp (B ^ ε), ε, by positivity, hε0, hε1,
    fun φ μ hφ hd K hK z ζ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  set q : ℝ := dist z ζ / massRadius μ z with hq
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρz.le
  by_cases hdisj : Disjoint (rhoBall μ z 1) (rhoBall μ ζ 1)
  · have h := H φ μ hφ hd K hK ζ z hdisj.symm
    have hsym : ‖K ζ z‖ = ‖K z ζ‖ := by rw [← hK.conj_symm z ζ, RCLike.norm_conj]
    have hψ : q ^ ε ≤ psi μ ε z ζ := by
      have h1 := rpow_le_avgPow hε0 ((ζ - z) / (massRadius μ z : ℂ))
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hρz.le, ← dist_eq_norm,
        dist_comm] at h1
    set X : ℝ := 1 / (massRadius μ z * massRadius μ ζ) *
      (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) with hX
    have : 0 ≤ X := by positivity
    have h2 : ‖K z ζ‖ ^ 2 ≤ (√C₀ * X) ^ 2 := by
      rw [← hsym, mul_pow, Real.sq_sqrt hC₀.le]
      refine h.trans ?_
      have h3 : Real.exp (2 * φ ζ + 2 * φ z - 2 * psi μ ε z ζ) ≤
          (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) ^ 2 := by
        rw [← Real.exp_sub, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast; linarith
      have h4 : 1 / (massRadius μ ζ ^ 2 * massRadius μ z ^ 2) =
          (1 / (massRadius μ z * massRadius μ ζ)) ^ 2 := by ring
      rw [hX, mul_pow, ← h4, ← mul_assoc]
      gcongr
    have h5 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
    refine h5.trans ?_
    rw [mul_assoc (√C₀ + _), ← hX]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨w, hwz, hwζ⟩ := Set.not_disjoint_iff.1 hdisj
    rw [rhoBall, one_mul, mem_ball] at hwz hwζ
    have hd1 : dist z ζ < massRadius μ z + massRadius μ ζ :=
      (dist_triangle_left z ζ w).trans_lt (add_lt_add hwz hwζ)
    have hqB : q ≤ B := by
      rw [hq, div_le_iff₀ hρz]
      have h2γ : massRadius μ ζ ≤ A * 2 ^ γ * massRadius μ z := by
        rcases le_or_gt (massRadius μ ζ) (massRadius μ z) with h | h
        · refine h.trans (le_mul_of_one_le_left hρz.le ?_)
          have hγ : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow one_le_two hγ0.le
          exact one_le_mul_of_one_le_of_one_le hA1 hγ
        · have h1 := (hcor μ hμ ζ z 2 one_le_two (by rw [dist_comm]; linarith)).2
          rwa [div_le_iff₀ hρz] at h1
      rw [hB]; linarith
    have hexp : 1 ≤ Real.exp (B ^ ε) / Real.exp (q ^ ε) := by
      rw [one_le_div (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (Real.rpow_le_rpow hq0 hqB hε0.le)
    set Y : ℝ := 1 / (massRadius μ z * massRadius μ ζ) * Real.exp (φ z + φ ζ) with hY
    have : 0 ≤ Y := by positivity
    calc ‖K z ζ‖ ≤ C₁ * Y := by
          refine (H1 φ μ hφ hd K hK z ζ).trans_eq ?_
          rw [hY]; ring
      _ ≤ C₁ * Y * (Real.exp (B ^ ε) / Real.exp (q ^ ε)) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ = C₁ * Real.exp (B ^ ε) * (1 / (massRadius μ z * massRadius μ ζ)) *
            (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) := by rw [hY]; ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

/-- **Theorem 1.1 in terms of `d_φ`**, the estimate (3). -/
theorem theorem1_1_phiDist (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp (phiDist μ z ζ ^ ε)) := by
  obtain ⟨C, ε, hC, hε0, hε1, H⟩ := theorem1_1 Cd
  obtain ⟨A, δ, hA1, hδ0, hδ1, hg⟩ := phiDist_global Cd
  have hA : 0 < A := one_pos.trans_le hA1
  have hδε : 0 < δ * ε := mul_pos hδ0 hε0
  have hδε1 : δ * ε < 1 := by
    nlinarith
  obtain ⟨C', hC', H'⟩ := exists_exp_neg_mul_rpow_le (ε := δ * ε) (ε' := δ * ε / 2)
    (c := A⁻¹ ^ (δ * ε)) (by linarith) (by linarith) (by positivity)
  refine ⟨C * (Real.exp 1 * C'), δ * ε / 2, by positivity, by linarith, by linarith,
    fun φ μ hφ hd K hK z ζ ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  refine (H φ μ hφ hd K hK z ζ).trans ?_
  set q : ℝ := dist z ζ / massRadius μ z
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρz.le
  set d := phiDist μ z ζ
  have hd0 : 0 ≤ d := phiDist_nonneg μ z ζ
  have h1 : (A⁻¹ * d) ^ (δ * ε) ≤ 1 + q ^ ε := by
    have h2 : 1 + d ≤ A * (1 + q) ^ (1 / δ) := (hg μ hμ z ζ).2
    have h3 : A⁻¹ * d ≤ (1 + q) ^ (1 / δ) := by
      rw [inv_mul_le_iff₀ hA]; linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 hδε.le
    rw [← Real.rpow_mul (by positivity)] at h4
    have e : 1 / δ * (δ * ε) = ε := by field_simp
    rw [e] at h4
    refine h4.trans ?_
    have h5 := Real.rpow_add_le_add_rpow zero_le_one hq0 hε0.le hε1.le
    rwa [Real.one_rpow] at h5
  have h6 : Real.exp (-q ^ ε) ≤ Real.exp 1 * C' * Real.exp (-d ^ (δ * ε / 2)) := by
    have h7 := H' d hd0
    rw [← Real.mul_rpow (by positivity) hd0] at h7
    calc Real.exp (-q ^ ε) ≤ Real.exp 1 * Real.exp (-(A⁻¹ * d) ^ (δ * ε)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  calc C * (1 / (massRadius μ z * massRadius μ ζ)) *
        (Real.exp (φ z + φ ζ) * Real.exp (-q ^ ε))
      ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
        (Real.exp (φ z + φ ζ) * (Real.exp 1 * C' * Real.exp (-d ^ (δ * ε / 2)))) := by
        gcongr
    _ = _ := by ring_nf

end WeightedFock
