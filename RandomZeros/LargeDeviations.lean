/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.Frames
public import RandomZeros.VarianceLower
public import RandomZeros.LargeDeviations.Basic
public import RandomZeros.LargeDeviations.Maximum
public import RandomZeros.LargeDeviations.Points
public import AnalysisToolkit.Complex.JensenZeros
public import TauCeti.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Large deviations

Lemmas 5.1, 5.2 and 5.3 of the paper, for any system with `HasKernelEstimates`.  The upper bound for
the maximum is proved without using the decay of the elements of the system, so the results hold for
orthonormal bases as well as for frames.

## Implementation notes

* The elementary tools are in `LargeDeviations/Basic`; the proofs of `measure_exists_large_le` and
  `exists_almost_independent_points` are in `LargeDeviations/Maximum` and `LargeDeviations/Points`.
* `log_norm_le_average` uses polar coordinates,
  `∫_{D(ζ,s)} F = ∫₀ˢ 2πr (average of F on the circle of radius r) dr`, and Jensen's inequality
  on circles.
* The covering of a disc by small discs is a square grid: at most `(8R/r + 5)²` discs.
* In `exists_almost_independent_points` the maximal separated set is one of maximal cardinality.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian ComplexOrder

public section

namespace RandomZeros

universe v

section Potential

/-- The mean of `log |g|` over a disc is at least the value at the centre. -/
theorem log_norm_le_average {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ζ : ℂ} (hζ : g ζ ≠ 0) {s : ℝ}
    (hs : 0 < s) :
    Real.log ‖g ζ‖ ≤ (Real.pi * s ^ 2)⁻¹ * ∫ z in ball ζ s, Real.log ‖g z‖ := by
  have hg0 : g ≠ 0 := fun h ↦ hζ (by simp [h])
  have hF := integrableOn_log_ball hg hg0 ζ s
  have hmono : ∫ r in Ioo 0 s, 2 * Real.pi * r * Real.log ‖g ζ‖ ≤
      ∫ r in Ioo 0 s, 2 * Real.pi * r * Real.circleAverage (fun z ↦ Real.log ‖g z‖) ζ r := by
    refine setIntegral_mono_on ?_ (integrableOn_circleAverage hF) measurableSet_Ioo fun r hr ↦ ?_
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    have han : AnalyticOnNhd ℂ g (closedBall ζ r) := fun z _ ↦ hg.analyticAt z
    have h := sum_log_div_norm_add_le_circleAverage hr.1 han hζ ∅ (by simp)
    rw [Finset.sum_empty, zero_add] at h
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) hr.1.le)
  rw [setIntegral_Ioo_two_pi_mul hs.le, ← setIntegral_ball_eq_circle hs.le hF] at hmono
  rwa [← div_eq_inv_mul, le_div_iff₀' (by positivity)]

/-- The logarithmic potential of `μ` on the disc of radius `2 s` increases from the centre to any
point of the disc of radius `s` by at most `C₅ μ(D) / (2 π)`, if `C₅` bounds the integral of
`log (4 s / |ζ - η|)`. -/
private theorem localPotential_sub_le {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {ζ w : ℂ} {s C₅ : ℝ} (hs : 0 < s) (hw : w ∈ ball ζ s) (hC₅ : 0 < C₅)
    (h5 : ∫⁻ η in ball ζ (2 * s), ENNReal.ofReal (Real.log (2 * (2 * s) / dist ζ η)) ∂μ ≤
      ENNReal.ofReal C₅ * μ (ball ζ (2 * s))) :
    MMO.localPotential μ ζ (2 * s) w - MMO.localPotential μ ζ (2 * s) ζ ≤
      (2 * Real.pi)⁻¹ * (C₅ * μ.real (ball ζ (2 * s))) := by
  have i1 := integrableOn_log_norm_sub_ball hμ w ζ (2 * s)
  have i2 := integrableOn_log_norm_sub_ball hμ ζ ζ (2 * s)
  have hne : ∀ x : ℂ, ∀ᵐ η ∂μ, η ≠ x := fun x ↦ by
    rw [ae_iff]
    simpa using hμ.measure_singleton x
  have hae : (fun η ↦ Real.log ‖w - η‖ - Real.log ‖ζ - η‖) ≤ᵐ[μ.restrict (ball ζ (2 * s))]
      fun η ↦ Real.log (2 * (2 * s) / dist ζ η) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (hne w),
      ae_restrict_of_ae (hne ζ)] with η hη h1 h2
    have h3 : 0 < ‖w - η‖ := norm_pos_iff.2 (sub_ne_zero.2 h1.symm)
    have h4 : 0 < dist ζ η := dist_pos.2 h2.symm
    have h9 : ‖w - η‖ ≤ 2 * (2 * s) := by
      rw [← dist_eq_norm]
      have := dist_triangle w ζ η
      rw [mem_ball] at hw
      rw [mem_ball, dist_comm] at hη
      linarith
    rw [← dist_eq_norm ζ, Real.log_div (by positivity) h4.ne']
    linarith [Real.log_le_log h3 h9]
  have hnn : 0 ≤ᵐ[μ.restrict (ball ζ (2 * s))] fun η ↦ Real.log (2 * (2 * s) / dist ζ η) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (hne ζ)] with η hη h2
    have h4 : 0 < dist ζ η := dist_pos.2 h2.symm
    rw [mem_ball, dist_comm] at hη
    exact Real.log_nonneg ((one_le_div h4).2 (by linarith))
  have htop : ENNReal.ofReal C₅ * μ (ball ζ (2 * s)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hμ.measure_ball_lt_top ζ _).ne
  have hmeas : AEStronglyMeasurable (fun η ↦ Real.log (2 * (2 * s) / dist ζ η))
      (μ.restrict (ball ζ (2 * s))) := by
    exact (Real.measurable_log.comp
      (measurable_const.div (measurable_const.dist measurable_id))).aestronglyMeasurable
  have hi : IntegrableOn (fun η ↦ Real.log (2 * (2 * s) / dist ζ η)) (ball ζ (2 * s)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).1 (ne_top_of_le_ne_top htop h5)
  have hle : ∫ η in ball ζ (2 * s), Real.log (2 * (2 * s) / dist ζ η) ∂μ ≤
      C₅ * μ.real (ball ζ (2 * s)) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    refine (ENNReal.toReal_mono htop h5).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₅.le, measureReal_def]
  have h := integral_mono_ae (i1.sub i2) hi hae
  simp only [Pi.sub_apply] at h
  rw [integral_sub i1 i2] at h
  simp only [MMO.localPotential]
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.trans hle) (by positivity)

/-- The mean of a doubling weight over a disc exceeds the value at the centre by at most
`C μ(D)`. -/
theorem average_weight_le (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (ζ : ℂ) (s : ℝ), 0 < s →
      (Real.pi * s ^ 2)⁻¹ * ∫ z in ball ζ s, φ z ≤ φ ζ + C * μ.real (ball ζ s) := by
  obtain ⟨C₅, hC₅, h5⟩ := lemma5a Cd
  refine ⟨(2 * Real.pi)⁻¹ * C₅ * (max (Cd : ℝ) 1), by positivity, fun φ μ hφ hd ζ s hs ↦ ?_⟩
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  have hρ := hμ.massRadius_pos ζ
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨H, hH, hH0, hdec⟩ := lemma13_decomposition hφ (2 * s / massRadius μ ζ) ζ
  have hR : 2 * s / massRadius μ ζ * massRadius μ ζ = 2 * s := div_mul_cancel₀ _ hρ.ne'
  have hball : rhoBall μ ζ (2 * s / massRadius μ ζ) = ball ζ (2 * s) := by rw [rhoBall, hR]
  rw [hR] at hdec
  rw [hball] at hH hdec
  set p := MMO.localPotential μ ζ (2 * s)
  have : Continuous p := continuous_localPotential hμ ζ (2 * s)
  have hsub : ball ζ s ⊆ ball ζ (2 * s) := ball_subset_ball (by linarith)
  have hHc : ContinuousOn H (closedBall ζ s) :=
    hH.continuousOn.mono (closedBall_subset_ball (by linarith))
  -- the mean value property of `Re H`
  have hre : IntegrableOn (fun w ↦ (H w).re) (ball ζ s) :=
    ((Complex.continuous_re.comp_continuousOn hHc).integrableOn_compact
      (isCompact_closedBall ζ s)).mono_set ball_subset_closedBall
  have hre0 : ∫ w in ball ζ s, (H w).re = 0 := by
    have hd : DiffContOnCl ℂ H (ball ζ s) := DifferentiableOn.diffContOnCl <| hH.mono <|
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
    rw [hd.setIntegral_ball_re hs.le, hH0, Complex.zero_re, mul_zero]
  have hfin : ∀ R : ℝ, μ (ball ζ R) ≠ ∞ := fun R ↦ (hμ.measure_ball_lt_top ζ R).ne
  set m := μ.real (ball ζ (2 * s))
  -- the upper bound of `p w - p ζ`
  have hpw : ∀ w ∈ ball ζ s, p w - p ζ ≤ (2 * Real.pi)⁻¹ * (C₅ * m) := fun w hw ↦
    localPotential_sub_le hμ hs hw hC₅ (h5 μ hμ ζ (2 * s) (by linarith))
  have hdbl : m ≤ max (Cd : ℝ) 1 * μ.real (ball ζ s) := by
    have h := hd ζ s hs
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin s)) h
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg)
  set M := (2 * Real.pi)⁻¹ * C₅ * (max (Cd : ℝ) 1) * μ.real (ball ζ s) with hM
  have hpw' : ∀ w ∈ ball ζ s, φ w ≤ (φ ζ + M) + (H w).re := by
    intro w hw
    have h1 := hdec w (hsub hw)
    have h2 := hpw w hw
    have h3 : (2 * Real.pi)⁻¹ * (C₅ * m) ≤ M := by
      rw [hM]
      calc (2 * Real.pi)⁻¹ * (C₅ * m)
          ≤ (2 * Real.pi)⁻¹ * (C₅ * (max (Cd : ℝ) 1 * μ.real (ball ζ s))) := by gcongr
        _ = _ := by ring
    linarith
  have hconst : IntegrableOn (fun _ : ℂ ↦ φ ζ + M) (ball ζ s) :=
    continuousOn_const.integrableOn_ball
  have hint := setIntegral_mono_on (hφc.continuousOn.integrableOn_ball) (hconst.add hre)
    measurableSet_ball hpw'
  simp only [Pi.add_apply] at hint
  rw [integral_add hconst hre, hre0, add_zero, setIntegral_const,
    Complex.volume_real_ball _ hs.le, smul_eq_mul] at hint
  rwa [← div_eq_inv_mul, div_le_iff₀' (by positivity)]

/-- The deterministic part of Lemma 5.3: if `log |g| - φ ≥ -A` at the centre `ζ` and
`log |g| - φ ≤ A` on the disc, then `∫ |log |g| - φ| ≤ C s² (A + μ(D))`. -/
theorem integral_abs_log_sub_weight_le (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ (ζ : ℂ) (s A : ℝ), 0 < s → 0 ≤ A → g ζ ≠ 0 →
      -A ≤ Real.log ‖g ζ‖ - φ ζ → (∀ z ∈ ball ζ s, ‖g z‖ ≤ Real.exp (φ z + A)) →
      ∫ z in ball ζ s, |Real.log ‖g z‖ - φ z| ≤ C * s ^ 2 * (A + μ.real (ball ζ s)) := by
  obtain ⟨C, hC, hav⟩ := average_weight_le Cd
  refine ⟨Real.pi * (3 + C), by positivity,
    fun φ μ hφ hd g hg ζ s A hs hA hgζ hlow hup ↦ ?_⟩
  have hg0 : g ≠ 0 := fun h ↦ hgζ (by simp [h])
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hlog := integrableOn_log_ball hg hg0 ζ s
  have hφi : IntegrableOn φ (ball ζ s) := hφc.continuousOn.integrableOn_ball
  set v : ℂ → ℝ := fun z ↦ Real.log ‖g z‖ - φ z with hv
  have hvi : IntegrableOn v (ball ζ s) := hlog.sub hφi
  have hne : ∀ᵐ z : ℂ, g z ≠ 0 := by
    have han : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg.analyticAt z
    have h := han.preimage_zero_mem_codiscrete hgζ
    have h' := ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ h
    rwa [Measure.restrict_univ] at h'
  have hae : (fun z ↦ |v z|) ≤ᵐ[volume.restrict (ball ζ s)] fun z ↦ 2 * A - v z := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hz0
    have h1 : v z ≤ A := by
      have h := Real.log_le_log (norm_pos_iff.2 hz0) (hup z hz)
      rw [Real.log_exp] at h
      simp only [hv]
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc : IntegrableOn (fun _ : ℂ ↦ 2 * A) (ball ζ s) :=
    continuousOn_const.integrableOn_ball
  have h := integral_mono_ae hvi.abs (hc.sub hvi) hae
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hvi, setIntegral_const, Complex.volume_real_ball _ hs.le, smul_eq_mul] at h
  refine h.trans ?_
  have hπ : (0 : ℝ) < Real.pi * s ^ 2 := by positivity
  have h1 := log_norm_le_average hg hgζ hs
  rw [← div_eq_inv_mul, le_div_iff₀' hπ] at h1
  have h2 := hav φ μ hφ hd ζ s hs
  rw [← div_eq_inv_mul, div_le_iff₀' hπ] at h2
  have h3 : ∫ z in ball ζ s, v z =
      (∫ z in ball ζ s, Real.log ‖g z‖) - ∫ z in ball ζ s, φ z := integral_sub hlog hφi
  have h4 : Real.pi * s ^ 2 * (-A) ≤ Real.pi * s ^ 2 * (Real.log ‖g ζ‖ - φ ζ) :=
    mul_le_mul_of_nonneg_left hlow hπ.le
  have h5 : (0 : ℝ) ≤ Real.pi * s ^ 2 * (C * A) := by positivity
  have h6 : (0 : ℝ) ≤ Real.pi * s ^ 2 * (3 * μ.real (ball ζ s)) := by positivity
  nlinarith

end Potential

/-- The maximum of `|f| e^{-φ}` on a disc `D^1(z₀)` has a Gaussian tail. -/
theorem measure_exists_large_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (z₀ : ℂ) (t : ℝ), 0 < t →
      P {ω | ∃ z ∈ rhoBall μ z₀ 1, t < ‖gaf u a ω z‖ * Real.exp (-φ z)} ≤
        ENNReal.ofReal (2 * Real.exp (-(c' * t ^ 2))) :=
  maximum_tail Cd C c ε

/-- **Lemma 5.2**, upper bound for the maximum. -/
theorem measure_exists_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | ∃ z ∈ closedBall (0 : ℂ) R, Real.exp (L * φ z + δ * L) < ‖gaf u a ω z‖} ≤
        ENNReal.ofReal (Real.exp (-L ^ 2)) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  obtain ⟨c', hc', hlarge⟩ := measure_exists_large_le.{v} Cd C c ε
  obtain ⟨γ, γ', -, hγ', hrad⟩ := massRadius_scaled_bounds Cd
  set R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  obtain ⟨C₂, hC₂, hρ⟩ := hrad μ hμ R'
  set M : ℝ := 8 * R' * C₂ + 5 with hM
  have hM0 : 0 < M := by positivity
  set B : ℝ := |Real.log 2 + 2 * Real.log M| + 2 * γ' + 1 with hB
  have : 0 < B := by positivity
  refine ⟨max 1 (B * 6 / (c' * (2 * δ) ^ 3)), lt_max_of_lt_left one_pos,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set r : ℝ := C₂⁻¹ * L ^ (-γ') with hr
  have hr0 : 0 < r := by
    have := Real.rpow_pos_of_pos hL0 (-γ')
    positivity
  obtain ⟨S, hSR, hScard, hScov⟩ := exists_finset_cover hR'0 hr0
  set t := Real.exp (δ * L) with ht
  have hsub : {ω | ∃ z ∈ closedBall (0 : ℂ) R, Real.exp (L * φ z + δ * L) < ‖gaf u a ω z‖} ⊆
      ⋃ w ∈ S, {ω | ∃ z ∈ rhoBall (scaled L μ) w 1,
        t < ‖gaf u a ω z‖ * Real.exp (-(L * φ z))} := by
    rintro ω ⟨z, hz, hzt⟩
    have hz' : z ∈ closedBall (0 : ℂ) R' := closedBall_subset_closedBall (le_max_left _ _) hz
    obtain ⟨w, hwS, hzw⟩ := hScov z hz'
    refine mem_iUnion₂.2 ⟨w, hwS, z, ?_, ?_⟩
    · rw [rhoBall, one_mul, mem_ball]
      exact hzw.trans_le (hρ L hL1 w (hSR w hwS)).1
    · rw [ht, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), ← Real.exp_add,
        add_comm]
      exact hzt
  have hone : ∀ w ∈ S, P {ω | ∃ z ∈ rhoBall (scaled L μ) w 1,
      t < ‖gaf u a ω z‖ * Real.exp (-(L * φ z))} ≤
        ENNReal.ofReal (2 * Real.exp (-(c' * t ^ 2))) := fun w _ ↦
    hlarge (fun z ↦ L * φ z) (scaled L μ) (hφ.scaled hL0) (hd.scaled L) u hu Ω P a ha w t
      (Real.exp_pos _)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans
    ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrr : 8 * R' / r = 8 * R' * C₂ * L ^ γ' := by
    rw [hr, Real.rpow_neg hL0.le]
    have := (Real.rpow_pos_of_pos hL0 γ').ne'
    field_simp
  have hLγ : 1 ≤ L ^ γ' := Real.one_le_rpow hL1 hγ'.le
  have hcard : (S.card : ℝ) ≤ (M * Real.exp (γ' * L)) ^ 2 := by
    refine hScard.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [hrr]
    have h1 : L ^ γ' ≤ Real.exp (γ' * L) := by
      rw [Real.rpow_def_of_pos hL0, mul_comm]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) hγ'.le)
    calc 8 * R' * C₂ * L ^ γ' + 5 ≤ M * L ^ γ' := by
          rw [hM]
          nlinarith
      _ ≤ _ := by gcongr
  have ht2 : t ^ 2 = Real.exp (2 * δ * L) := by
    rw [ht, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hkey : Real.log 2 + 2 * Real.log M + 2 * γ' * L + L ^ 2 ≤ c' * t ^ 2 := by
    have h1 : (2 * δ * L) ^ 3 / 6 ≤ Real.exp (2 * δ * L) := by
      have h := Real.pow_div_factorial_le_exp (2 * δ * L) (by positivity) 3
      simpa [Nat.factorial] using h
    have h2 : B * 6 / (c' * (2 * δ) ^ 3) ≤ L := (le_max_right _ _).trans hL
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : B * L ^ 2 ≤ c' * ((2 * δ * L) ^ 3 / 6) := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg L)
      nlinarith
    have h4 : Real.log 2 + 2 * Real.log M + 2 * γ' * L + L ^ 2 ≤ B * L ^ 2 := by
      have h5 := le_abs_self (Real.log 2 + 2 * Real.log M)
      have h6 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      have h7 : L ≤ L ^ 2 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left h6
        (abs_nonneg (Real.log 2 + 2 * Real.log M))
      have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * γ' by positivity)
      rw [hB]
      nlinarith
    rw [ht2]
    exact h4.trans (h3.trans (mul_le_mul_of_nonneg_left h1 hc'.le))
  calc (S.card : ℝ) * (2 * Real.exp (-(c' * t ^ 2)))
      ≤ (M * Real.exp (γ' * L)) ^ 2 * (2 * Real.exp (-(c' * t ^ 2))) := by gcongr
    _ = Real.exp (Real.log 2 + 2 * Real.log M + 2 * γ' * L - c' * t ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log two_pos,
          show 2 * Real.log M = Real.log M + Real.log M by ring, Real.exp_add, Real.exp_log hM0,
          show 2 * γ' * L = γ' * L + γ' * L by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (-L ^ 2) := Real.exp_le_exp.2 (by linarith)

/-- A small ball estimate for a Gaussian vector with a diagonally dominant covariance matrix. -/
theorem measure_forall_norm_le_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (h1 : ∀ i, S i i = 1)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖S i j‖ ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η) :
    properComplexGaussianMeasure 0 S {x | ∀ i, ‖x i‖ ≤ η} ≤
      ENNReal.ofReal ((2 * η ^ 2) ^ Fintype.card ι) := by
  set N := Fintype.card ι with hN
  have hev : ∀ i, (1 : ℝ) / 2 ≤ hS.eigenvalues i := by
    intro i
    have hE : Module.End.HasEigenvalue S.mulVecLin ((hS.eigenvalues i : ℝ) : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := ⇑(hS.eigenvectorBasis i)) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hS.mulVec_eigenvectorBasis]
        rfl
      · intro h
        have h2 : hS.eigenvectorBasis i = 0 := by
          ext j
          exact congrFun h j
        exact hS.eigenvectorBasis.orthonormal.ne_zero i h2
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball hE
    rw [mem_closedBall, h1, dist_eq_norm] at hk
    have h3 := hk.trans (hdom k)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_le] at h3
    linarith [h3.1]
  have hpd : S.PosDef := hS.posDef_iff_eigenvalues_pos.2 fun i ↦
    lt_of_lt_of_le (by norm_num) (hev i)
  have hdet : (1 / 2 : ℝ) ^ N ≤ S.det.re := by
    rw [hS.det_eq_prod_eigenvalues]
    have e : ∏ i, ((hS.eigenvalues i : ℝ) : ℂ) = ((∏ i, hS.eigenvalues i : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [show (∏ i, (RCLike.ofReal (hS.eigenvalues i) : ℂ)) =
      ((∏ i, hS.eigenvalues i : ℝ) : ℂ) from e, Complex.ofReal_re, hN, ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ hev i
  have hpdf : ∀ x, properComplexGaussianPDF 0 S x ≤ ENNReal.ofReal ((2 / Real.pi) ^ N) := by
    intro x
    simp only [properComplexGaussianPDF_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [properComplexGaussianPDFReal_of_posDef _ _ hpd]
    have h1 : 0 ≤ (star (x - 0) ⬝ᵥ S⁻¹.mulVec (x - 0)).re :=
      (Complex.nonneg_iff.1 (hpd.inv.posSemidef.dotProduct_mulVec_nonneg _)).1
    have h2 : Real.exp (-(star (x - 0) ⬝ᵥ S⁻¹.mulVec (x - 0)).re) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have h3 : (Real.pi / 2) ^ N ≤ Real.pi ^ N * S.det.re := by
      rw [div_eq_mul_one_div, mul_pow]
      exact mul_le_mul_of_nonneg_left hdet (by positivity)
    refine (div_le_div₀ zero_le_one h2 (by positivity) h3).trans_eq ?_
    rw [one_div, ← inv_pow, inv_div]
  have hset : {x : ι → ℂ | ∀ i, ‖x i‖ ≤ η} = Set.univ.pi fun _ ↦ closedBall (0 : ℂ) η := by
    ext x
    simp [Set.mem_pi]
  have hvol : volume {x : ι → ℂ | ∀ i, ‖x i‖ ≤ η} = ENNReal.ofReal ((η ^ 2 * Real.pi) ^ N) := by
    rw [hset, volume_pi_pi, Finset.prod_const, Finset.card_univ, ← hN, Complex.volume_closedBall,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow hη]
    congr 2
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hmeas : MeasurableSet {x : ι → ℂ | ∀ i, ‖x i‖ ≤ η} := by
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
  rw [properComplexGaussianMeasure_eq_withDensity 0 hpd, withDensity_apply _ hmeas]
  refine (setLIntegral_mono measurable_const fun x _ ↦ hpdf x).trans_eq ?_
  rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 2
  field_simp

/-- In a fixed disc there are at least `c L` points at which the normalized functions are almost
independent. -/
theorem exists_almost_independent_points {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε : ℝ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) : ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ ball z₀ r ∧ c' * L ≤ S.card ∧
      ∀ z ∈ S, ∑ w ∈ S.erase z, ‖corr u z w‖ ≤ 1 / 2 :=
  almost_independent_points hφ C c ε z₀ hr

/-- **Lemma 5.2**, lower bound for the maximum. -/
theorem measure_forall_le_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε : ℝ) (z₀ : ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | ∀ z ∈ ball z₀ r, ‖gaf u a ω z‖ ≤ Real.exp (L * φ z - δ * L)} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  obtain ⟨c₁, L₁, hc₁, hL₁, hpts⟩ := exists_almost_independent_points hφ C c ε z₀ hr
  refine ⟨δ * c₁, max L₁ (Real.log (2 * C) / δ), mul_pos hδ hc₁, lt_max_of_lt_left hL₁,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hLL : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := hL₁.trans_le hLL
  have hC : 0 < C := by linarith [hu.one_le]
  obtain ⟨S, hSsub, hScard, hSsum⟩ := hpts L hLL u hu
  have hsys := hu.isGAFSystem (hφ.scaled hL0)
  have hK : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by positivity) (hu.le_diag z)
  set η : ℝ := √C * Real.exp (-(δ * L)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hlaw := hasLaw_normGaf hsys ha (fun i : S ↦ (i : ℂ))
  have hsub : {ω | ∀ z ∈ ball z₀ r, ‖gaf u a ω z‖ ≤ Real.exp (L * φ z - δ * L)} ⊆
      (fun ω (i : S) ↦ normGaf u a ω i) ⁻¹' {x | ∀ i, ‖x i‖ ≤ η} := by
    intro ω hω i
    have h1 := hω i (hSsub i.property)
    have h2 := hu.le_diag (i : ℂ)
    set K := (covKernel u (i : ℂ) i).re with hKdef
    have hKi : 0 < K := hK i
    have h3 : Real.exp (L * φ i) ≤ √C * √K := by
      rw [← Real.sqrt_mul hC.le]
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_mul_le_iff₀ hC, show 2 * (L * φ i) = L * φ i + L * φ i by ring,
        Real.exp_add, ← sq] at h2
      exact h2
    simp only [normGaf, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← hKdef, div_le_iff₀ (Real.sqrt_pos.2 hKi)]
    refine h1.trans ?_
    rw [sub_eq_add_neg, Real.exp_add, hη]
    calc Real.exp (L * φ i) * Real.exp (-(δ * L))
        ≤ √C * √K * Real.exp (-(δ * L)) := by gcongr
      _ = _ := by ring
  have hdom := measure_forall_norm_le_le (ι := S)
    (S := Matrix.of fun i j : S ↦ corr u (i : ℂ) j)
    (posSemidef_corr hu.summable _).1 (fun i ↦ corr_self (hK i)) (fun i ↦ ?_) hη0
  swap
  · have h := hSsum i i.property
    rw [Finset.sum_erase_eq_sub i.property, ← Finset.sum_coe_sort S] at h
    simp only [Matrix.of_apply]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact h
  refine (measure_mono hsub).trans ((Measure.le_map_apply hlaw.aemeasurable _).trans ?_)
  rw [hlaw.map_eq]
  refine hdom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsmall : 2 * C * Real.exp (-(δ * L)) ≤ 1 := by
    have h1 : Real.log (2 * C) ≤ δ * L := by
      have h2 := (le_max_right L₁ (Real.log (2 * C) / δ)).trans hL
      rwa [div_le_iff₀' hδ] at h2
    have h3 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by positivity)] at h3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h3
  have hb : 2 * η ^ 2 ≤ Real.exp (-(δ * L)) := by
    have e : 2 * η ^ 2 = (2 * C * Real.exp (-(δ * L))) * Real.exp (-(δ * L)) := by
      rw [hη, mul_pow, Real.sq_sqrt hC.le]
      ring
    rw [e]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hsmall
  refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
  rw [Fintype.card_coe, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right hScard (mul_nonneg hδ.le hL0.le)
  nlinarith

/-- If `|f| ≤ e^{Lφ + AL}` on a neighbourhood of a disc `D(w, s)`, `|f| > e^{Lφ - AL}` at some
point of it, and `μ(D(w, 3s)) ≤ A`, then `∫_{D(w, s)} |log |f| - Lφ| ≤ 8 C s² A L`, where `C` is
the constant of `integral_abs_log_sub_weight_le`. -/
private theorem integral_abs_log_le_of_exists_gt {Cd : ℝ≥0} {Cl : ℝ} (hCl : 0 < Cl)
    (hlem : ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ (ζ : ℂ) (s A : ℝ), 0 < s → 0 ≤ A → g ζ ≠ 0 →
        -A ≤ Real.log ‖g ζ‖ - φ ζ → (∀ z ∈ ball ζ s, ‖g z‖ ≤ Real.exp (φ z + A)) →
        ∫ z in ball ζ s, |Real.log ‖g z‖ - φ z| ≤ Cl * s ^ 2 * (A + μ.real (ball ζ s)))
    {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (hd : IsDoublingWith μ Cd)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {L A R s : ℝ} (hL : 0 < L) (hA : 0 < A) (hs : 0 < s)
    (hs1 : s ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ R) (hsmall : μ.real (ball w (3 * s)) ≤ A)
    (hup : ∀ z ∈ closedBall (0 : ℂ) (R + 3), ‖f z‖ ≤ Real.exp (L * φ z + A * L))
    (hlow : ∃ ζ ∈ ball w s, Real.exp (L * φ ζ - A * L) < ‖f ζ‖) :
    IntegrableOn (fun z ↦ |Real.log ‖f z‖ - L * φ z|) (ball w s) ∧
      ∫ z in ball w s, |Real.log ‖f z‖ - L * φ z| ≤ Cl * (2 * s) ^ 2 * (L * (2 * A)) := by
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨ζ, hζ, hζf⟩ := hlow
  have hfζ : 0 < ‖f ζ‖ := (Real.exp_pos _).trans hζf
  have hζ0 : f ζ ≠ 0 := norm_pos_iff.1 hfζ
  have hf0 : f ≠ 0 := fun h ↦ hζ0 (by rw [h]; rfl)
  have hζw : dist ζ w < s := hζ
  have hζR : ‖ζ‖ ≤ R + 1 := by
    have := norm_le_norm_add_norm_sub' ζ w
    rw [← dist_eq_norm] at this
    linarith
  have hsubw : ball w s ⊆ ball ζ (2 * s) := ball_subset_ball' (by
    rw [dist_comm]; linarith)
  set v : ℂ → ℝ := fun z ↦ |Real.log ‖f z‖ - L * φ z|
  have hvi : IntegrableOn v (ball ζ (2 * s)) :=
    ((integrableOn_log_ball hf hf0 ζ (2 * s)).sub
      (continuous_const.mul hφc).continuousOn.integrableOn_ball).abs
  have h4 := hlem (fun z ↦ L * φ z) (scaled L μ) (hφ.scaled hL) (hd.scaled L) f hf ζ
    (2 * s) (A * L) (by positivity) (by positivity) hζ0 ?_ ?_
  rotate_left
  · have h5 := Real.log_lt_log (Real.exp_pos _) hζf
    rw [Real.log_exp] at h5
    linarith
  · intro z hz
    refine hup z ?_
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z ζ
    rw [← dist_eq_norm] at this
    rw [mem_ball] at hz
    linarith
  refine ⟨hvi.mono_set hsubw, ?_⟩
  refine (setIntegral_mono_set hvi (ae_of_all _ fun _ ↦ abs_nonneg _)
    (ae_of_all _ hsubw)).trans (h4.trans ?_)
  have h5 : (scaled L μ).real (ball ζ (2 * s)) ≤ L * A := by
    rw [scaled, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hL.le]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsmall) hL.le
    exact measureReal_mono (ball_subset_ball' (by linarith)) (hμ.measure_ball_lt_top _ _).ne
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The sum of the bounds over a covering of `D(0, R)` by at most `(8 R / s + 5)²` discs of radius
`s ≤ 1` is at most `δ L`, for `A` small. -/
private theorem card_mul_le {J R s Cl A δ L : ℝ} (hR : 0 < R) (hs : 0 < s) (hs1 : s ≤ 1)
    (hCl : 0 < Cl) (hL : 0 < L) (hJ : J ≤ (8 * R / s + 5) ^ 2)
    (hA : A = δ / (2 * (676 * Cl * (R + 1) ^ 2))) (hA0 : 0 ≤ A) :
    J * (Cl * (2 * s) ^ 2 * (L * (2 * A))) ≤ δ * L := by
  have h1 : J * s ^ 2 ≤ 169 * (R + 1) ^ 2 := by
    have h4 : (8 * R / s + 5) * s ≤ 13 * (R + 1) := by
      rw [add_mul, div_mul_cancel₀ _ hs.ne']
      linarith
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, mul_pow] at h5
    have h6 := mul_le_mul_of_nonneg_right hJ (sq_nonneg s)
    linarith
  have h2 : 676 * Cl * (R + 1) ^ 2 * A = δ / 2 := by
    rw [hA]
    field_simp
  calc J * (Cl * (2 * s) ^ 2 * (L * (2 * A)))
      = (J * s ^ 2) * (8 * Cl * L * A) := by ring
    _ ≤ (169 * (R + 1) ^ 2) * (8 * Cl * L * A) := by gcongr
    _ = 2 * (676 * Cl * (R + 1) ^ 2 * A) * L := by ring
    _ = δ * L := by rw [h2]; ring

/-- The union bound for one event, finitely many others and a null set, all of the first two
kinds of probability at most `b`. -/
private theorem measure_union_union_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) {E₀ Z : Set Ω} {E : ι → Set Ω} {b : ℝ} (h0 : P E₀ ≤ ENNReal.ofReal b)
    (h1 : ∀ i ∈ S, P (E i) ≤ ENNReal.ofReal b) (hZ : P Z = 0) :
    P (E₀ ∪ (⋃ i ∈ S, E i) ∪ Z) ≤ ENNReal.ofReal (((S.card : ℝ) + 1) * b) := by
  refine (measure_union_le _ _).trans ?_
  rw [hZ, add_zero]
  refine (measure_union_le _ _).trans
    ((add_le_add h0 ((measure_biUnion_finset_le S E).trans (Finset.sum_le_sum h1))).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]
  ring

/-- **Lemma 5.1.** -/
theorem measure_integral_abs_log_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ * L < ∫ z in ball (0 : ℂ) R, |Real.log ‖gaf u a ω z‖ - L * φ z|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨1, 1, one_pos, one_pos, fun L hL u _ Ω _ P a _ ↦ ?_⟩
    have h : {ω | δ * L < ∫ z in ball (0 : ℂ) R,
        |Real.log ‖gaf u a ω z‖ - L * φ z|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      rw [mem_ofPred_eq, ball_eq_empty.2 hR, setIntegral_empty] at hω
      have := mul_pos hδ (show 0 < L by linarith)
      linarith
    rw [h, measure_empty]
    exact zero_le
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  obtain ⟨Cl, hCl, hlem⟩ := integral_abs_log_sub_weight_le Cd
  set A' : ℝ := δ / (2 * (676 * Cl * (R + 1) ^ 2)) with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨s, hs0, hs1, hsmall⟩ := exists_measure_ball_le hμ R hA'0
  obtain ⟨S, hSR, hScard, hScov⟩ := exists_finset_cover hR.le hs0
  have hpts : ∀ w : ℂ, ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
        P {ω | ∀ z ∈ ball w s, ‖gaf u a ω z‖ ≤ Real.exp (L * φ z - A' * L)} ≤
          ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := fun w ↦
    measure_forall_le_le.{v} hφ C c ε w hs0 hA'0
  choose cp Lp hcp _ hP using hpts
  obtain ⟨c₀, ⟨hc₀1, hc₀S⟩, hc₀ : 0 < c₀⟩ : ∃ c₀ : ℝ, (c₀ ≤ 1 ∧ ∀ w ∈ S, c₀ ≤ cp w) ∧
      c₀ ∈ Ioi (0 : ℝ) := by
    refine (Filter.Eventually.and (f := 𝓝[>] (0 : ℝ)) (.and ?_ ?_) self_mem_nhdsWithin).exists
    · exact nhdsWithin_le_nhds (eventually_le_nhds one_pos)
    · exact (S.eventually_all).2 fun w _ ↦ nhdsWithin_le_nhds (eventually_le_nhds (hcp w))
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℝ, ∀ w ∈ S, Lp w ≤ L₁ :=
    ((S.eventually_all).2 fun w _ ↦ eventually_ge_atTop (Lp w)).exists
  obtain ⟨L₂, -, hup⟩ := measure_exists_gt_le.{v} hφ C c ε (R + 3) hA'0
  obtain ⟨L₃, hL₃0, htail⟩ := exists_mul_exp_neg_le (J := (S.card : ℝ) + 1) (by positivity) hc₀
  refine ⟨c₀ / 2, max L₃ (max L₁ L₂), by positivity, lt_max_of_lt_left hL₃0,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := hL₃0.trans_le hL3
  have hsys := hu.isGAFSystem (hφ.scaled hL0)
  set E₀ := {ω | ∃ z ∈ closedBall (0 : ℂ) (R + 3),
    Real.exp (L * φ z + A' * L) < ‖gaf u a ω z‖}
  set E : ℂ → Set Ω := fun w ↦
    {ω | ∀ z ∈ ball w s, ‖gaf u a ω z‖ ≤ Real.exp (L * φ z - A' * L)} with hE
  set Z := {ω | ¬ Differentiable ℂ (gaf u a ω)}
  have hZ0 : P Z = 0 := ae_iff.1 (ae_differentiable_gaf hsys ha)
  have hsub : {ω | δ * L < ∫ z in ball (0 : ℂ) R, |Real.log ‖gaf u a ω z‖ - L * φ z|} ⊆
      E₀ ∪ (⋃ w ∈ S, E w) ∪ Z := by
    intro ω hω
    by_contra hcontra
    simp only [mem_union, not_or, mem_iUnion₂, not_exists] at hcontra
    obtain ⟨⟨h0, h1⟩, h2⟩ := hcontra
    have hf : Differentiable ℂ (gaf u a ω) := not_not.1 h2
    set f := gaf u a ω with hfdef
    have hupb : ∀ z ∈ closedBall (0 : ℂ) (R + 3), ‖f z‖ ≤ Real.exp (L * φ z + A' * L) := by
      intro z hz
      by_contra h
      exact h0 ⟨z, hz, not_le.1 h⟩
    set v : ℂ → ℝ := fun z ↦ |Real.log ‖f z‖ - L * φ z|
    have hdisc : ∀ w ∈ S, IntegrableOn v (ball w s) ∧
        ∫ z in ball w s, v z ≤ Cl * (2 * s) ^ 2 * (L * (2 * A')) := by
      intro w hw
      have h3 := h1 w hw
      simp only [hE, mem_ofPred_eq, not_forall, not_le, ← hfdef] at h3
      obtain ⟨ζ, hζ, hζf⟩ := h3
      exact integral_abs_log_le_of_exists_gt hCl hlem hφ hd hf hL0 hA'0 hs0 hs1
        (by simpa using hSR w hw) (hsmall w (hSR w hw)) hupb ⟨ζ, hζ, hζf⟩
    have hcov : ball (0 : ℂ) R ⊆ ⋃ w ∈ S, ball w s := by
      intro x hx
      obtain ⟨w, hw, hxw⟩ := hScov x (ball_subset_closedBall hx)
      exact mem_iUnion₂.2 ⟨w, hw, hxw⟩
    have h3 := (setIntegral_le_sum_of_subset (ν := volume) (F := v) (fun _ ↦ abs_nonneg _) S
      (fun w hw ↦ (hdisc w hw).1) hcov).trans (Finset.sum_le_sum fun w hw ↦ (hdisc w hw).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (S.card : ℝ) * (Cl * (2 * s) ^ 2 * (L * (2 * A'))) ≤ δ * L :=
      card_mul_le hR hs0 hs1 hCl hL0 hScard hA' hA'0.le
    exact absurd hω (not_lt.2 (h3.trans h4))
  have h0 : P E₀ ≤ ENNReal.ofReal (Real.exp (-(c₀ * L ^ 2))) := by
    refine (hup L hL2 u hu Ω P a ha).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_right hc₀1 (sq_nonneg L)
    linarith
  have h1 : ∀ w ∈ S, P (E w) ≤ ENNReal.ofReal (Real.exp (-(c₀ * L ^ 2))) := by
    intro w hw
    refine (hP w L ((hL₁ w hw).trans hL1) u hu Ω P a ha).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_right (hc₀S w hw) (sq_nonneg L)
  refine (measure_mono hsub).trans ((measure_union_union_le S h0 h1 hZ0).trans ?_)
  exact ENNReal.ofReal_le_ofReal (htail L hL3)

/-- The large deviations estimate for `∫ ψ dn`, in additive form. -/
theorem measure_abs_integral_zeroMeasure_sub_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (C c ε : ℝ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |linStat (gaf u a ω) L ψ - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔc : Continuous (Δ ψ) := hψ2.continuous_laplacian
  have hΔs : HasCompactSupport (Δ ψ) := hψc.laplacian
  obtain ⟨M₀, hM₀⟩ := hΔs.exists_bound_of_continuous hΔc
  set M : ℝ := max M₀ 1
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hMb : ∀ z, |Δ ψ z| ≤ M := fun z ↦ (hM₀ z).trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hΔs.isCompact.isBounded.subset_ball (0 : ℂ)
  have : 0 < 2 * Real.pi := by positivity
  obtain ⟨c', L₀, hc', hL₀, h51⟩ := measure_integral_abs_log_gt_le.{v} hφ C c ε R
    (δ := 2 * Real.pi * δ / M) (by positivity)
  refine ⟨c', L₀, hc', hL₀, fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL0 : 0 < L := hL₀.trans_le hL
  have hsys := hu.isGAFSystem (hφ.scaled hL0)
  have hK : 0 < (covKernel u 0 0).re :=
    lt_of_lt_of_le (by have := hu.one_le; positivity) (hu.le_diag 0)
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hweak : ∫ z, φ z * Δ ψ z = ∫ z, ψ z ∂μ :=
    hφ.weight.integral_mul_laplacian ψ hψ hψc (subset_univ _)
  refine (measure_mono_ae ?_).trans (h51 L hL u hu Ω P a ha)
  have hae : ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) ∧ gaf u a ω 0 ≠ 0 :=
    (ae_differentiable_gaf hsys ha).and (ae_gaf_ne_zero hsys ha hK)
  filter_upwards [hae] with ω hω
  intro (h : δ < |linStat (gaf u a ω) L ψ - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ|)
  obtain ⟨hf, hf0'⟩ := hω
  set f := gaf u a ω
  have hf0 : f ≠ 0 := fun h ↦ hf0' (by rw [h]; rfl)
  have hlog := locallyIntegrable_log_norm hf hf0
  have i1 : Integrable fun z ↦ Δ ψ z * Real.log ‖f z‖ := by
    simpa only [smul_eq_mul] using hlog.integrable_smul_left_of_hasCompactSupport hΔc hΔs
  have i2 : Integrable fun z ↦ φ z * Δ ψ z :=
    (hφc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
  have i3 : IntegrableOn (fun z ↦ |Real.log ‖f z‖ - L * φ z|) (ball 0 R) :=
    ((integrableOn_log_ball hf hf0 0 R).sub
      (continuous_const.mul hφc).continuousOn.integrableOn_ball).abs
  set I := ∫ z in ball (0 : ℂ) R, |Real.log ‖f z‖ - L * φ z| with hI
  set J := ∫ z, Δ ψ z * (Real.log ‖f z‖ - L * φ z) with hJ
  have e : linStat f L ψ - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ = (2 * Real.pi * L)⁻¹ * J := by
    have h1 : J = (∫ z, Δ ψ z * Real.log ‖f z‖) - L * ∫ z, ψ z ∂μ := by
      rw [← hweak, ← integral_const_mul, ← integral_sub i1 (i2.const_mul L), hJ]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [linStat, integral_zeroMeasure hf hf0 hψ hψc, h1]
    field_simp
  have hJI : |J| ≤ M * I := by
    have h0 : J = ∫ z in ball (0 : ℂ) R, Δ ψ z * (Real.log ‖f z‖ - L * φ z) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hR h), zero_mul]
    rw [h0, hI, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i3.const_mul M) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMb z) (abs_nonneg _)
  rw [e, abs_mul, abs_of_pos (by positivity), inv_mul_eq_div,
    lt_div_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hM0]
  linarith

/-- Smooth functions between a compact set or an open set and its neighbourhoods. -/
theorem exists_smooth_approx {μ : Measure ℂ} (hμ : ∀ R : ℝ, μ (ball 0 R) < ∞) {U : Set ℂ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ₁ ψ₂ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ₁ ∧ HasCompactSupport ψ₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ₂ ∧ HasCompactSupport ψ₂ ∧
      (∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ U.indicator 1 z ∧ U.indicator 1 z ≤ ψ₂ z ∧ ψ₂ z ≤ 1) ∧
      μ.real U - δ ≤ ∫ z, ψ₁ z ∂μ ∧ ∫ z, ψ₂ z ∂μ ≤ μ.real U + δ := by
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact (measure_mono hR).trans_lt (hμ R)⟩
  obtain ⟨R, hR⟩ := hUb.closure.subset_ball (0 : ℂ)
  have hUR : U ⊆ ball (0 : ℂ) R := subset_closure.trans hR
  have hfin : μ U ≠ ∞ := ((measure_mono hUR).trans_lt (hμ R)).ne
  have hcl : μ (closure U) = μ U := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans (by rw [hUμ, add_zero])
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨K, hKU, hK, hKμ⟩ := hU.measurableSet.exists_isCompact_lt_add hfin hδ'
  obtain ⟨V₀, hV₀U, hV₀, hV₀μ⟩ :=
    (closure U).exists_isOpen_lt_add (μ := μ) (hcl ▸ hfin) hδ'
  set V := V₀ ∩ ball (0 : ℂ) R
  have hVo : IsOpen V := hV₀.inter isOpen_ball
  have hUV : closure U ⊆ V := subset_inter hV₀U hR
  have hVfin : μ V ≠ ∞ := ((measure_mono inter_subset_right).trans_lt (hμ R)).ne
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ ℂ) (n := (⊤ : ℕ∞)) hU.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKU)
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ ℂ) (n := (⊤ : ℕ∞)) hVo.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.2 hUV)
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := f.contMDiff.contDiff
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g := g.contMDiff.contDiff
  have hfs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz ↦
      hf0 fun h ↦ hz (ball_subset_closedBall (hUR h))
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz ↦
      hg0 fun h ↦ hz (ball_subset_closedBall h.2)
  have hfi : Integrable f μ := hfc.continuous.integrable_of_hasCompactSupport hfs
  have hgi : Integrable g μ := hgc.continuous.integrable_of_hasCompactSupport hgs
  refine ⟨f, g, hfc, hfs, hgc, hgs, fun z ↦ ⟨(hf01 z).1, ?_, ?_, (hg01 z).2⟩, ?_, ?_⟩
  · by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact (hf01 z).2
    · rw [indicator_of_notMem hz, hf0 hz]
      rfl
  · by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, hg1 (subset_closure hz)]
    · rw [indicator_of_notMem hz]
      exact (hg01 z).1
  · have hKfin : μ K ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hKU)
    have h1 : μ.real K ≤ ∫ z, f z ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_indicator_iff hK.measurableSet).2
        (integrableOn_const hKfin)) hfi fun z ↦ ?_
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, hf1 hz]
      · rw [indicator_of_notMem hz]
        exact (hf01 z).1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hKμ.le
    rw [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h2
    rw [measureReal_def] at h1 ⊢
    linarith
  · have h1 : ∫ z, g z ∂μ ≤ μ.real V := by
      rw [← integral_indicator_one hVo.measurableSet]
      refine integral_mono hgi ((integrable_indicator_iff hVo.measurableSet).2
        (integrableOn_const hVfin)) fun z ↦ ?_
      by_cases hz : z ∈ V
      · rw [indicator_of_mem hz]
        exact (hg01 z).2
      · rw [indicator_of_notMem hz, hg0 hz]
        rfl
    have h2 := (measure_mono (μ := μ) (inter_subset_left : V ⊆ V₀)).trans hV₀μ.le
    rw [hcl] at h2
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h3
    rw [measureReal_def] at h1 ⊢
    linarith

/-- The large deviations estimate for the number of zeros in an open set, in additive form. -/
theorem measure_abs_zeroMeasure_sub_gt_le {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (C c ε : ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUμ : μ (frontier U) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      P {ω | δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U - (2 * Real.pi)⁻¹ * μ.real U|} ≤
        ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  obtain ⟨ψ₁, ψ₂, h1c, h1s, h2c, h2s, hψ, hlow, hhigh⟩ := exists_smooth_approx
    (fun R ↦ hμ.measure_ball_lt_top 0 R) hU hUb hUμ (δ := Real.pi * δ) (by positivity)
  obtain ⟨c₁, L₁, hc₁, hL₁, hP₁⟩ := measure_abs_integral_zeroMeasure_sub_gt_le.{v} hφ C c ε h1c
    h1s (δ := δ / 2) (by positivity)
  obtain ⟨c₂, L₂, hc₂, -, hP₂⟩ := measure_abs_integral_zeroMeasure_sub_gt_le.{v} hφ C c ε h2c
    h2s (δ := δ / 2) (by positivity)
  set c₀ := min c₁ c₂
  have hc₀0 : 0 < c₀ := lt_min hc₁ hc₂
  obtain ⟨L₃, -, htail⟩ := exists_mul_exp_neg_le (J := 2) two_pos hc₀0
  refine ⟨c₀ / 2, max L₃ (max L₁ L₂), by positivity,
    lt_max_of_lt_right (lt_max_of_lt_left hL₁), fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
  have hLL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := hL₁.trans_le hLL1
  have hsys := hu.isGAFSystem (hφ.scaled hL0)
  have hK : 0 < (covKernel u 0 0).re :=
    lt_of_lt_of_le (by have := hu.one_le; positivity) (hu.le_diag 0)
  set E : (ℂ → ℝ) → Set Ω := fun ψ ↦
    {ω | δ / 2 < |linStat (gaf u a ω) L ψ - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ|} with hE
  have hexp : ∀ c' : ℝ, c₀ ≤ c' →
      ENNReal.ofReal (Real.exp (-(c' * L ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-(c₀ * L ^ 2))) := fun c' h ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right h (sq_nonneg L))))
  have h1 : P (E ψ₁) ≤ ENNReal.ofReal (Real.exp (-(c₀ * L ^ 2))) :=
    (hP₁ L hLL1 u hu Ω P a ha).trans (hexp _ (min_le_left _ _))
  have h2 : P (E ψ₂) ≤ ENNReal.ofReal (Real.exp (-(c₀ * L ^ 2))) :=
    (hP₂ L hLL2 u hu Ω P a ha).trans (hexp _ (min_le_right _ _))
  have hsub : {ω | δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U -
      (2 * Real.pi)⁻¹ * μ.real U|} ≤ᵐ[P] (E ψ₁ ∪ E ψ₂ : Set Ω) := by
    have hae : ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) ∧ gaf u a ω 0 ≠ 0 :=
      (ae_differentiable_gaf hsys ha).and (ae_gaf_ne_zero hsys ha hK)
    filter_upwards [hae] with ω hω
    intro (h : δ < |L⁻¹ * (zeroMeasure (gaf u a ω)).real U - (2 * Real.pi)⁻¹ * μ.real U|)
    by_contra hcontra
    simp only [mem_union, not_or, hE, mem_ofPred_eq, not_lt, linStat] at hcontra
    obtain ⟨hA, hB⟩ := hcontra
    obtain ⟨hf, hf0'⟩ := hω
    set f := gaf u a ω
    have hf0 : f ≠ 0 := fun h ↦ hf0' (by rw [h]; rfl)
    set ν := zeroMeasure f with hν
    have : IsFiniteMeasureOnCompacts ν := ⟨fun _ hK ↦ zeroMeasure_lt_top hf hf0 hK.isBounded⟩
    have hνU : ν U ≠ ∞ := (zeroMeasure_lt_top hf hf0 hUb).ne
    have i1 : Integrable ψ₁ ν := h1c.continuous.integrable_of_hasCompactSupport h1s
    have i2 : Integrable ψ₂ ν := h2c.continuous.integrable_of_hasCompactSupport h2s
    have iU : Integrable (U.indicator (1 : ℂ → ℝ)) ν :=
      (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hνU)
    have hn1 : ∫ z, ψ₁ z ∂ν ≤ ν.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono i1 iU fun z ↦ ?_
      obtain ⟨-, h, -⟩ := hψ z
      exact h
    have hn2 : ν.real U ≤ ∫ z, ψ₂ z ∂ν := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono iU i2 fun z ↦ ?_
      obtain ⟨-, -, h, -⟩ := hψ z
      exact h
    have hLi : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
    have hm1 := mul_le_mul_of_nonneg_left hn1 hLi
    have hm2 := mul_le_mul_of_nonneg_left hn2 hLi
    have h2π : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    have e : (2 * Real.pi)⁻¹ * (Real.pi * δ) = δ / 2 := by
      field_simp
    have hl := mul_le_mul_of_nonneg_left hlow h2π
    have hh := mul_le_mul_of_nonneg_left hhigh h2π
    rw [mul_sub, e] at hl
    rw [mul_add, e] at hh
    rw [abs_le] at hA hB
    refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
    · linarith [hA.1]
    · linarith [hB.2]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (htail L hL3)

end RandomZeros
