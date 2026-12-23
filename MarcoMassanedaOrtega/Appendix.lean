/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Appendix.Main
public import MarcoMassanedaOrtega.LocalPotential

/-!
# Peak functions for doubling weights

The construction of the appendix of Marco–Massaneda–Ortega-Cerdà (pp. 910–912): Hörmander's
estimate with a weight that has a logarithmic singularity at `η` gives an entire `f_η` with
`f_η(η) = 0`, `f_η'(η) = 1` and `|f_η| ≲ e^{φ - φ(η)} ρ(η)²/ρ`; then `P_η = f_η/(z - η)`.

* `appendix_lemma`: Lemma 47 (p. 911), for a smooth regular weight, with the decay factor
  `(1 + |z - η|/ρ(η))^{-M}` added (`M = 0` is the printed statement).
* `appendix_claim`: the claim `f_η` (p. 911), for every doubling weight, with the same decay factor.
* `appendix_peak`: the peak functions of the first display (p. 910), with any decay exponent.

The constants of `appendix_claim` and `appendix_peak` depend only on the doubling constant and on
the decay exponent.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- **Lemma 47** (Appendix, p. 911), for a smooth regular weight, corrected :
for every `M` there is `C` such that, if `H` is holomorphic on `D^2(η)` with `H(η) = 0` and
`|φ - φ(η) - Re H| ≤ A` there (Lemma 13), then there is `u` with `∂̄u = ∂̄F` (i.e. `F - u` entire),
`u(η) = 0`, `∂u(η) = 0` (i.e. `Du(η) = 0`) and
`|u(z)| e^{-φ(z)} ρ(z) ≤ C ρ(η)² e^{-φ(η)} (1 + |z - η|/ρ(η))^{-M}`.
The paper states `M = 0`; the decay is needed for `appendix_peak` . -/
theorem appendix_lemma (Cd : ℝ≥0) (K A M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ w : ℂ → ℝ), IsRegularWeight φ w Cd K → ContDiff ℝ 2 φ →
      ∀ (η : ℂ) (H : ℂ → ℂ), DifferentiableOn ℂ H (rhoBall (densityMeasure w) η 2) → H η = 0 →
        (∀ z ∈ rhoBall (densityMeasure w) η 2, |φ z - φ η - (H z).re| ≤ A) →
        ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧
          Differentiable ℂ (fun z ↦ appendixF (densityMeasure w) H η z - u z) ∧
          u η = 0 ∧ fderiv ℝ u η = 0 ∧
          ∀ z, ‖u z‖ * Real.exp (-φ z) * massRadius (densityMeasure w) z ≤
            C * massRadius (densityMeasure w) η ^ 2 * Real.exp (-φ η) *
              (1 + dist z η / massRadius (densityMeasure w) η) ^ (-M) := by
  obtain ⟨C, hC, hcore⟩ := appendix_core Cd K A M
  refine ⟨C, hC, fun φ w hφ h2 η H hH hH0 hA ↦ ?_⟩
  obtain ⟨f, hfd, hf0, hf1, -, hu⟩ := hcore φ w hφ h2 η H hH hH0 hA
  have hρ : 0 < massRadius (densityMeasure w) η :=
    hφ.appendix_isDoublingMeasure.massRadius_pos η
  have hF := contDiff_appendixF hρ hH
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hfd.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ
  refine ⟨fun z ↦ appendixF (densityMeasure w) H η z - f z, hF.sub hfc, ?_, ?_, ?_, hu⟩
  · simpa only [sub_sub_cancel] using hfd
  · simp [appendixF_self, hf0]
  · have h := (hasDerivAt_appendixF_self hρ hH hH0).sub hf1
    rw [sub_self] at h
    rw [show (fun z ↦ appendixF (densityMeasure w) H η z - f z) =
      appendixF (densityMeasure w) H η - f from rfl, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext x
    simp

/-- **The claim of the Appendix** (p. 911), corrected: for every `Cd` and `M` there is `C` such that
for every doubling weight whose measure has doubling constant `Cd` and every `η` there is an entire
`f_η` with `f_η(η) = 0`, `f_η'(η) = 1` and
`|f_η(z)| ≤ C e^{φ(z) - φ(η)} (ρ(η)²/ρ(z)) (1 + |z - η|/ρ(η))^{-M}`.  (`M = 0` is the printed
claim.) -/
theorem appendix_claim (Cd : ℝ≥0) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ η : ℂ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f η = 0 ∧ deriv f η = 1 ∧
        ∀ z, ‖f z‖ ≤ C * Real.exp (φ z - φ η) * (massRadius μ η ^ 2 / massRadius μ z) *
          (1 + dist z η / massRadius μ η) ^ (-M) := by
  obtain ⟨Cd', K, Cc, hreg⟩ := theorem14_regular Cd
  obtain ⟨A, -, hH⟩ := lemma13_holomorphic Cd' 2
  obtain ⟨C, hC, hcore⟩ := appendix_core Cd' K A M
  set C₁ := max Cc 1
  refine ⟨C * Real.exp (2 * C₁) * C₁ ^ 3 * C₁ ^ |M|, by positivity, fun φ μ hφ hd η ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨hR, hcmp, -, hsm, -⟩ := hreg φ μ hφ hd
  set ψ : ℂ → ℝ := fun z ↦ φ z + smoothingPot μ z
  set ν := densityMeasure (smoothedDens μ)
  have hCc : 1 ≤ Cc := hcmp.one_le
  have hC₁Cc : C₁ = Cc := max_eq_left hCc
  rw [hC₁Cc]
  obtain ⟨H, hHd, hH0, hHb⟩ := hH ψ ν hR.doublingWeight hR.doublingWith η
  obtain ⟨f, hfd, hf0, hf1, hfb, -⟩ :=
    hcore ψ (smoothedDens μ) hR (hsm.of_le (WithTop.coe_le_coe.2 le_top)) η H hHd hH0 hHb
  refine ⟨f, hfd, hf0, hf1.deriv, fun z ↦ ?_⟩
  have hν' := hR.appendix_isDoublingMeasure
  have hρνz : 0 < massRadius ν z := hν'.massRadius_pos z
  have hρνη : 0 < massRadius ν η := hν'.massRadius_pos η
  have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
  have hρη : 0 < massRadius μ η := hμ.massRadius_pos η
  set X := (1 + dist z η / massRadius ν η) ^ (-M)
  set Y := (1 + dist z η / massRadius μ η) ^ (-M)
  -- the transfer of the four factors
  have hXY : X ≤ Cc ^ |M| * Y := by
    have hd0 : 0 ≤ dist z η := dist_nonneg
    refine appendix_rpow_neg_le hCc (by positivity) ?_ ?_
    · have h1 : dist z η / massRadius μ η ≤ Cc * (dist z η / massRadius ν η) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρη hρνη]
        nlinarith [hcmp.massRadius_le η]
      nlinarith
    · have h1 : dist z η / massRadius ν η ≤ Cc * (dist z η / massRadius μ η) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρνη hρη]
        nlinarith [hcmp.le_massRadius η]
      nlinarith
  have hexp : Real.exp (ψ z - ψ η) ≤ Real.exp (2 * Cc) * Real.exp (φ z - φ η) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := abs_le.1 (hcmp.abs_sub_le z)
    have h2 := abs_le.1 (hcmp.abs_sub_le η)
    linarith [h1.1, h2.2]
  have hρ2 : massRadius ν η ^ 2 ≤ Cc ^ 2 * massRadius μ η ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hρνη.le (hcmp.massRadius_le η) 2
  have hinv : 1 / massRadius ν z ≤ Cc / massRadius μ z := by
    rw [div_le_div_iff₀ hρνz hρz, one_mul]
    exact hcmp.le_massRadius z
  have hb := hfb z
  have hpos : 0 < Real.exp (-ψ z) * massRadius ν z := by positivity
  have hf : ‖f z‖ ≤ C * massRadius ν η ^ 2 * Real.exp (-ψ η) * X /
      (Real.exp (-ψ z) * massRadius ν z) := by
    rw [le_div_iff₀ hpos, ← mul_assoc]
    exact hb
  calc ‖f z‖ ≤ C * massRadius ν η ^ 2 * Real.exp (-ψ η) * X /
        (Real.exp (-ψ z) * massRadius ν z) := hf
    _ = C * massRadius ν η ^ 2 * Real.exp (ψ z - ψ η) * X * (1 / massRadius ν z) := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ C * (Cc ^ 2 * massRadius μ η ^ 2) * (Real.exp (2 * Cc) * Real.exp (φ z - φ η)) *
          (Cc ^ |M| * Y) * (Cc / massRadius μ z) := by
        gcongr
    _ = C * Real.exp (2 * Cc) * Cc ^ 3 * Cc ^ |M| * Real.exp (φ z - φ η) *
          (massRadius μ η ^ 2 / massRadius μ z) * Y := by
        ring

/-- **Peak functions of the Appendix** (first display, p. 910): for every `Cd` and `δ` there is `C`
such that for every doubling weight whose measure has doubling constant `Cd` and every `η` there is
an entire `P_η` with `P_η(η) = 1` and
`|P_η(z)| ≤ C e^{φ(z) - φ(η)} (1 + |z - η|/ρ(η))^{-δ}`.  (The paper writes
`min {1, (ρ(η)/|z - η|)^δ}`, which is comparable, for one `δ ∈ (0, 1)`; its proof gives only
`|P_η(z)| ≲ e^{φ(z) - φ(η)} ρ(η)²/(ρ(z)|z - η|)`, which has no decay in general.) -/
theorem appendix_peak (Cd : ℝ≥0) (δ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ η : ℂ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ P η = 1 ∧
        ∀ z, ‖P z‖ ≤ C * Real.exp (φ z - φ η) * (1 + dist z η / massRadius μ η) ^ (-δ) := by
  obtain ⟨δ', hδ', hδδ'⟩ : ∃ δ' : ℝ, 0 ≤ δ' ∧ δ ≤ δ' :=
    ⟨max δ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨A', δ₀, γ, hA', -, -, -, hcomp⟩ := massRadius_comparison Cd
  obtain ⟨Cm, hCm, hmax⟩ := norm_mul_exp_le_of_sphere Cd
  obtain ⟨C₀, hC₀, hclaim⟩ := appendix_claim Cd (δ' + γ - 1)
  set C' := 2 * A' * C₀ with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨max 1 Cm * C', by positivity, fun φ μ hφ hd η ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨f, hfd, hf0, hf1, hfb⟩ := hclaim φ μ hφ hd η
  set ρη := massRadius μ η with hρηdef
  have hρη : 0 < ρη := hμ.massRadius_pos η
  have hPd : Differentiable ℂ (dslope f η) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hfd.differentiableOn)
  -- the bound for `|z - η| ≥ ρ(η)`
  have hfar : ∀ z, ρη ≤ dist z η →
      ‖dslope f η z‖ ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by
    intro z hz
    have hd : 0 < dist z η := lt_of_lt_of_le hρη hz
    have hzη : z ≠ η := fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl _ hd
    have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
    set t := dist z η / ρη with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hρη, one_mul]; exact hz
    set T := 1 + t with hT
    have hT0 : 0 < T := by linarith
    have hP : ‖dslope f η z‖ = ‖f z‖ / dist z η := by
      rw [dslope_of_ne _ hzη, slope_def_field, hf0, sub_zero, norm_div, dist_eq_norm]
    have h1 : ρη / massRadius μ z ≤ A' * T ^ γ := by
      have := (hcomp μ hμ η z).2
      rw [qdist, dist_comm η z, ← hρηdef, ← ht] at this
      rw [div_le_iff₀ hρz]
      linarith
    have h2 : ρη / dist z η ≤ 2 * T⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hd hT0, hT, ht]
      have : ρη * (dist z η / ρη) = dist z η := by field_simp
      nlinarith
    have hb := hfb z
    calc ‖dslope f η z‖ = ‖f z‖ / dist z η := hP
      _ ≤ C₀ * Real.exp (φ z - φ η) * (ρη ^ 2 / massRadius μ z) * T ^ (-(δ' + γ - 1)) /
            dist z η := by gcongr
      _ = C₀ * Real.exp (φ z - φ η) * (ρη / massRadius μ z) * (ρη / dist z η) *
            T ^ (-(δ' + γ - 1)) := by
          field_simp
      _ ≤ C₀ * Real.exp (φ z - φ η) * (A' * T ^ γ) * (2 * T⁻¹) * T ^ (-(δ' + γ - 1)) := by
          gcongr
      _ = C' * Real.exp (φ z - φ η) * (T ^ γ * T ^ (-1 : ℝ) * T ^ (-(δ' + γ - 1))) := by
          rw [Real.rpow_neg_one, hC']
          ring
      _ = C' * Real.exp (φ z - φ η) * T ^ (-δ') := by
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
          ring_nf
  refine ⟨dslope f η, hPd, by rw [dslope_same, hf1], fun z ↦ ?_⟩
  have hT : 0 < 1 + dist z η / ρη := by positivity
  have hm1 : 1 ≤ max 1 Cm := le_max_left _ _
  have hdec : (1 + dist z η / ρη) ^ (-δ') ≤ (1 + dist z η / ρη) ^ (-δ) :=
    appendix_one_add_rpow_neg_le (div_nonneg dist_nonneg hρη.le) hδδ'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hdec (by positivity))
  rcases le_or_gt ρη (dist z η) with hz | hz
  · calc ‖dslope f η z‖ ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := hfar z hz
      _ ≤ max 1 Cm * C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by
          have : 0 ≤ C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') := by positivity
          nlinarith
  · -- the weighted maximum principle on `D̄(η, ρ(η))`, with the bound on the circle
    set B := C' * Real.exp (-φ η) * 2 ^ (-δ') with hB
    have hsph : ∀ w ∈ sphere η (1 * ρη), ‖dslope f η w‖ * Real.exp (-φ w) ≤ B := by
      intro w hw
      have hw' : dist w η = ρη := by rw [mem_sphere] at hw; linarith
      have h := hfar w hw'.ge
      rw [hw', div_self hρη.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
      calc ‖dslope f η w‖ * Real.exp (-φ w)
          ≤ C' * Real.exp (φ w - φ η) * 2 ^ (-δ') * Real.exp (-φ w) := by gcongr
        _ = B := by
            rw [hB, Real.exp_sub, Real.exp_neg, Real.exp_neg]
            field_simp
    have hzc : z ∈ closedBall η (1 * ρη) := by
      rw [mem_closedBall, one_mul]
      exact hz.le
    have h := hmax φ μ hφ hd (dslope f η) hPd η 1 B one_pos le_rfl hsph z hzc
    have h2 : (2 : ℝ) ^ (-δ') ≤ (1 + dist z η / ρη) ^ (-δ') := by
      refine Real.rpow_le_rpow_of_nonpos hT ?_ (by linarith)
      have : dist z η / ρη ≤ 1 := (div_le_one hρη).2 hz.le
      linarith
    have h3 : ‖dslope f η z‖ ≤ Cm * B * Real.exp (φ z) := by
      have e : ‖dslope f η z‖ = ‖dslope f η z‖ * Real.exp (-φ z) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [e]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    have h4 : Cm * C' * Real.exp (φ z - φ η) ≤ max 1 Cm * C' * Real.exp (φ z - φ η) := by
      gcongr
      exact le_max_right _ _
    calc ‖dslope f η z‖ ≤ Cm * B * Real.exp (φ z) := h3
      _ = Cm * C' * Real.exp (φ z - φ η) * 2 ^ (-δ') := by
          rw [hB, Real.exp_sub, Real.exp_neg]
          field_simp
      _ ≤ max 1 Cm * C' * Real.exp (φ z - φ η) * (1 + dist z η / ρη) ^ (-δ') :=
          mul_le_mul h4 h2 (by positivity) (by positivity)

end MMO
