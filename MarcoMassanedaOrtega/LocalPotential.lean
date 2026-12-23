/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Local.LogEstimates
public import AnalysisToolkit.Complex.LogPotential
public import AnalysisToolkit.Complex.WeakLaplacian

/-!
# The local logarithmic potential and Lemma 13 (Marco, Massaneda and Ortega-Cerdà, p. 875)

On `D^K(z)`, `φ = φ(z) + Re H_z + (p_z - p_z(z))` with `H_z` holomorphic, `H_z(z) = 0`, and `p_z`
the logarithmic potential of `μ|D^K(z)` (`localPotential`), which is bounded and Hölder continuous
at scale `ρ` with constants depending only on `Cd` (and `K`).  Also the weighted local maximum
principle (`norm_mul_exp_le_of_sphere`).  Adapted from MR2006561 (see `VENDORED_A.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## The local logarithmic potential and Lemma 13 -/

/-- The logarithmic potential of `μ|D(z,R)`:
`p_{z,R}(w) = (2π)⁻¹ ∫_{D(z,R)} log|w - η| dμ(η)`.  (`Δ p_{z,R} = μ|D(z,R)`.) -/
def localPotential (μ : Measure ℂ) (z : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ η in ball z R, Real.log ‖w - η‖ ∂μ

/-- `|p(w) - p(x)| ≤ (2π)⁻¹ ∫_{D(z,R)} |log|w - η| - log|x - η|| dμ(η)`. -/
theorem abs_localPotential_sub_le_lintegral {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (x w : ℂ) :
    |localPotential μ z R w - localPotential μ z R x| ≤ (2 * Real.pi)⁻¹ *
      (∫⁻ η in ball z R, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ).toReal := by
  unfold localPotential
  rw [← mul_sub, ← integral_sub (integrableOn_log_norm_sub_ball hμ w z R)
    (integrableOn_log_norm_sub_ball hμ x z R), abs_mul, abs_of_pos (by positivity)]
  gcongr
  have := norm_integral_le_lintegral_norm (μ := μ.restrict (ball z R))
    (fun η ↦ Real.log ‖w - η‖ - Real.log ‖x - η‖)
  simpa only [Real.norm_eq_abs] using this

/-- Boundedness of the local potential on its disc (the estimate in the proof of Lemma 13):
`|p_{z,R}(w) - p_{z,R}(z)| ≤ C μ(D(z,R))` for `w ∈ D(z,R)`. -/
theorem abs_localPotential_sub_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (R : ℝ),
      w ∈ ball z R →
        |localPotential μ z R w - localPotential μ z R z| ≤ C * (μ (ball z R)).toReal := by
  obtain ⟨C₀, hC₀, hnear⟩ := lintegral_abs_log_sub_le_near Cd
  refine ⟨(2 * Real.pi)⁻¹ * (C₀ * max (Cd : ℝ) 1), by positivity, fun μ hμ z w R hw ↦ ?_⟩
  have hR : 0 < R := pos_of_mem_ball hw
  refine (abs_localPotential_sub_le_lintegral hμ z R z w).trans ?_
  rw [mul_assoc]
  gcongr
  have hN : ball z R ⊆ ball w (2 * R) := fun η hη ↦ by
    rw [mem_ball] at hη hw ⊢
    linarith [dist_triangle η z w, dist_comm w z]
  have h1 := hnear μ hμ z w (2 * R) (ball z R) (by positivity) measurableSet_ball
    (ball_subset_ball (by linarith)) hN
  have h2 : μ (ball z (2 * R)) ≤ (Cd : ℝ≥0∞) * μ (ball z R) := hμ.doublingWith z R hR
  have hfin : μ (ball z R) ≠ ∞ := (hμ.measure_ball_lt_top z R).ne
  have h3 : ∫⁻ η in ball z R, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖z - η‖| ∂μ ≤
      ENNReal.ofReal (C₀ * max (Cd : ℝ) 1 * (μ (ball z R)).toReal) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_toReal hfin,
      mul_assoc]
    gcongr
    refine h2.trans ?_
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3

/-- The far part of the estimate for `localPotential`: `|log|w - η| - log|x - η|| ≤ 2u` for
`η` outside `D(x, L)`, where `|w - x| = t = u L`. -/
private theorem lintegral_abs_log_far_le {μ : Measure ℂ} {B : Set ℂ} {x w : ℂ} {t L u : ℝ}
    (hL0 : 0 < L) (h2tL : 2 * t ≤ L) (htL : t = u * L) (hdist : dist w x = t) (hu0 : 0 < u) :
    ∫⁻ η in B \ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal (2 * u) * μ B := by
  calc ∫⁻ η in B \ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ
      ≤ ∫⁻ _ in B \ ball x L, ENNReal.ofReal (2 * u) ∂μ := by
        refine setLIntegral_mono measurable_const fun η hη ↦ ENNReal.ofReal_le_ofReal ?_
        have hxη : L ≤ ‖x - η‖ := by
          have := hη.2; rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at this; exact this
        have hb : 0 < ‖x - η‖ := hL0.trans_le hxη
        have hab : |‖w - η‖ - ‖x - η‖| ≤ t := by
          rw [← hdist, dist_eq_norm]
          calc |‖w - η‖ - ‖x - η‖| ≤ ‖(w - η) - (x - η)‖ := abs_norm_sub_norm_le _ _
            _ = ‖w - x‖ := by congr 1; ring
        refine (abs_log_sub_log_le_of_two_mul_le hb hab (h2tL.trans hxη)).trans ?_
        rw [div_le_iff₀ hb, htL]
        nlinarith
    _ = ENNReal.ofReal (2 * u) * μ (B \ ball x L) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (2 * u) * μ B := by gcongr; exact sdiff_subset

/-- The final arithmetic of the Hölder estimate for `localPotential`. -/
private theorem localPotential_total {μ : Measure ℂ} {B : Set ℂ} {A C₀ γ s u : ℝ}
    (hC₀ : 0 < C₀) (hA : 0 < A) (hγ1 : γ ≤ 1) (hs0 : 0 < s) (hs4 : s ≤ 1 / 4)
    (hu : u = Real.sqrt s) (hBfin : μ B ≠ ∞) :
    ENNReal.ofReal C₀ * ENNReal.ofReal (2 * A * u ^ γ) + ENNReal.ofReal (2 * u) * μ B ≤
      ENNReal.ofReal (max 2 (2 * A * C₀) * (1 + (μ B).toReal) * s ^ (γ / 2)) := by
  have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.2 hs0
  have hus : u ^ γ = s ^ (γ / 2) := by
    rw [hu, Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]; ring_nf
  have hu1 : u ≤ s ^ (γ / 2) := by
    rw [show u = s ^ (1 / 2 : ℝ) by rw [hu, Real.sqrt_eq_rpow]]
    exact Real.rpow_le_rpow_of_exponent_ge hs0 (by linarith) (by linarith)
  rw [← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_toReal hBfin,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hus]
  set m := max 2 (2 * A * C₀)
  have hm1 : 2 ≤ m := le_max_left _ _
  have hm2 : 2 * A * C₀ ≤ m := le_max_right _ _
  set μB := (μ B).toReal
  have hμB : 0 ≤ μB := ENNReal.toReal_nonneg
  set X := s ^ (γ / 2)
  have hsp : 0 ≤ X := by positivity
  have e1 : C₀ * (2 * A * X) ≤ m * X := by
    calc C₀ * (2 * A * X) = (2 * A * C₀) * X := by ring
      _ ≤ m * X := mul_le_mul_of_nonneg_right hm2 hsp
  have e2 : 2 * u * μB ≤ m * μB * X := by
    calc 2 * u * μB ≤ 2 * X * μB :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hμB
      _ = 2 * (μB * X) := by ring
      _ ≤ m * (μB * X) := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hμB hsp)
      _ = m * μB * X := by ring
  rw [ENNReal.toReal_ofReal hμB]
  calc C₀ * (2 * A * X) + 2 * u * μB ≤ m * X + m * μB * X := add_le_add e1 e2
    _ = m * (1 + μB) * X := by ring

/-- **Hölder modulus of continuity of the local potential at scale `ρ`**: for `|w - x| ≤ ρ(x)/4`,
`|p_{z,R}(w) - p_{z,R}(x)| ≤ C (1 + μ(D(z,R))) (|w - x|/ρ(x))^κ`, with `C, κ` depending only on
`Cd`. -/
theorem abs_localPotential_sub_le_rpow (Cd : ℝ≥0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (R : ℝ) (x w : ℂ), dist w x ≤ massRadius μ x / 4 →
        |localPotential μ z R w - localPotential μ z R x| ≤
          C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ := by
  obtain ⟨C₀, hC₀, hnear⟩ := lintegral_abs_log_sub_le_near Cd
  obtain ⟨γ, A, hγ, hγ1, hA, hbd⟩ := measure_rhoBall_bounds Cd
  refine ⟨(2 * Real.pi)⁻¹ * max 2 (2 * A * C₀), γ / 2, by positivity, by positivity,
    by linarith, fun μ hμ z R x w hwx ↦ ?_⟩
  set ρ := massRadius μ x
  have hρ : 0 < ρ := hμ.massRadius_pos x
  set t := dist w x with ht
  set B := ball z R
  have hBfin : μ B ≠ ∞ := (hμ.measure_ball_lt_top z R).ne
  rcases (dist_nonneg : 0 ≤ t).eq_or_lt with ht0 | ht0
  · have hwx' : w = x := dist_eq_zero.1 ht0.symm
    rw [hwx', sub_self, abs_zero]
    positivity
  set s := t / ρ with hs
  have hs0 : 0 < s := div_pos ht0 hρ
  have hs4 : s ≤ 1 / 4 := by rw [hs, div_le_iff₀ hρ]; linarith
  set u := Real.sqrt s with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 hs0
  have huu : u * u = s := Real.mul_self_sqrt hs0.le
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hs4
  set L := u * ρ with hL
  have hL0 : 0 < L := by positivity
  have htL : t = u * L := by rw [hL, ← mul_assoc, huu, hs, div_mul_cancel₀ _ hρ.ne']
  have h2tL : 2 * t ≤ L := by rw [htL]; nlinarith
  -- the far part
  have hfar := lintegral_abs_log_far_le (μ := μ) (B := B) hL0 h2tL htL ht.symm hu0
  -- the near part
  set S := L + t with hS
  have hSρ : S ≤ 2 * u * ρ := by rw [hS, hL]; nlinarith
  have hnear' : ∫⁻ η in B ∩ ball x L, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (2 * A * u ^ γ) := by
    refine (hnear μ hμ x w S (B ∩ ball x L) (by positivity) (measurableSet_ball.inter
      measurableSet_ball) ((inter_subset_right).trans (ball_subset_ball (by linarith)))
      fun η hη ↦ ?_).trans ?_
    · have := hη.2
      rw [mem_ball] at this ⊢
      linarith [dist_triangle η x w, dist_comm x w]
    · gcongr
      have h2u : 2 * u ≤ 1 := by linarith
      calc μ (ball x S) ≤ μ (rhoBall μ x (2 * u)) := measure_mono (ball_subset_ball hSρ)
        _ ≤ ENNReal.ofReal (A * max ((2 * u) ^ γ) ((2 * u) ^ (1 / γ))) :=
            (hbd μ hμ x (2 * u) (by positivity)).2
        _ ≤ ENNReal.ofReal (2 * A * u ^ γ) := by
            apply ENNReal.ofReal_le_ofReal
            have hmax : max ((2 * u) ^ γ) ((2 * u) ^ (1 / γ)) = (2 * u) ^ γ := by
              refine max_eq_left (Real.rpow_le_rpow_of_exponent_ge (by positivity) h2u ?_)
              rw [le_div_iff₀ hγ]; nlinarith
            rw [hmax, Real.mul_rpow (by norm_num) hu0.le]
            have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
              calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
                _ = 2 := Real.rpow_one 2
            have hup : 0 ≤ u ^ γ := by positivity
            have := mul_le_mul_of_nonneg_right h2γ (mul_nonneg hA.le hup)
            linarith
  -- total
  have htot : ∫⁻ η in B, ENNReal.ofReal |Real.log ‖w - η‖ - Real.log ‖x - η‖| ∂μ ≤
      ENNReal.ofReal (max 2 (2 * A * C₀) * (1 + (μ B).toReal) * s ^ (γ / 2)) := by
    rw [← lintegral_inter_add_sdiff _ B (measurableSet_ball (x := x) (ε := L))]
    exact (add_le_add hnear' hfar).trans (localPotential_total hC₀ hA hγ1 hs0 hs4 hu hBfin)
  refine (abs_localPotential_sub_le_lintegral hμ z R x w).trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  rw [← mul_assoc]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

theorem continuous_localPotential {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    (z : ℂ) (R : ℝ) : Continuous (localPotential μ z R) := by
  obtain ⟨C, κ, -, hκ, -, h⟩ := abs_localPotential_sub_le_rpow Cd
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hρ := hμ.massRadius_pos x
  have hcont : Continuous fun w ↦
      C * (1 + (μ (ball z R)).toReal) * (dist w x / massRadius μ x) ^ κ :=
    continuous_const.mul (((continuous_id.dist continuous_const).div_const _).rpow_const
      fun _ ↦ Or.inr hκ.le)
  have hlim := hcont.tendsto x
  simp only [dist_self, zero_div, Real.zero_rpow hκ.ne', mul_zero] at hlim
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < massRadius μ x / 4)]
    with w hw
  rw [Real.dist_eq]
  exact h μ hμ z R x w hw

/-- `Δ p_{z,R} = μ|D(z,R)` in the sense of distributions. -/
theorem integral_localPotential_mul_laplacian {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (R : ℝ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∫ w, localPotential μ z R w * Laplacian.laplacian χ w = ∫ w in ball z R, χ w ∂μ := by
  have hfin : IsFiniteMeasure (μ.restrict (ball z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ.measure_ball_lt_top z R⟩
  have hL : (μ.restrict (ball z R)) (closedBall z R)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall.compl]
    have : (closedBall z R)ᶜ ∩ ball z R = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ hw.1 (ball_subset_closedBall hw.2)
    rw [this, measure_empty]
  have h := integral_integral_log_norm_sub_mul_laplacian (μ.restrict (ball z R))
    (isCompact_closedBall z R).isBounded (ae_iff.2 hL)
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc
  unfold localPotential
  simp_rw [mul_assoc]
  rw [integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Lemma 13, exact local decomposition** (per weight): on `D^K(z)`,
`φ(w) = φ(z) + Re H(w) + (p(w) - p(z))`, where `H` is holomorphic on `D^K(z)`, `H(z) = 0`,
and `p = localPotential μ z (Kρ(z))`. -/
theorem lemma13_decomposition {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (K : ℝ)
    (z : ℂ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
      ∀ w ∈ rhoBall μ z K, φ w = φ z + (H w).re +
        (localPotential μ z (K * massRadius μ z) w -
          localPotential μ z (K * massRadius μ z) z) := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  set R := K * massRadius μ z
  have hball : rhoBall μ z K = ball z R := rfl
  rw [hball]
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ?_, rfl, ?_⟩
    · rw [ball_eq_empty.2 hR]; exact differentiableOn_empty
    · intro w hw; rw [ball_eq_empty.2 hR] at hw; exact absurd hw (notMem_empty w)
  set p := localPotential μ z R
  have hpc : Continuous p := continuous_localPotential hμ z R
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hweak : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball z R → ∫ w, (φ w - p w) * Laplacian.laplacian χ w = 0 := by
    intro χ hχ hc hs
    have hΔc : Continuous (Laplacian.laplacian χ) :=
      (hχ.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 χ).continuous_laplacian
    have hΔs : HasCompactSupport (Laplacian.laplacian χ) := hc.laplacian
    have i1 : Integrable fun w ↦ φ w * Laplacian.laplacian χ w :=
      (hφc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    have i2 : Integrable fun w ↦ p w * Laplacian.laplacian χ w :=
      (hpc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, hφ.weight.integral_mul_laplacian χ hχ hc (subset_univ _),
      integral_localPotential_mul_laplacian hμ z R χ hχ hc,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hw (hs h)), sub_self]
  have hharm : InnerProductSpace.HarmonicOnNhd (fun w ↦ φ w - p w) (ball z R) :=
    harmonicOnNhd_of_integral_laplacian_smul_eq_zero (μ := volume) isOpen_ball
      (hφc.sub hpc).continuousOn fun χ hχ hc hs ↦ by
        simpa only [smul_eq_mul, mul_comm] using hweak χ hχ hc hs
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun w ↦ F w - F z, hF.differentiableOn.sub_const _, sub_self _, fun w hw ↦ ?_⟩
  have h1 : (F w).re = φ w - p w := hFre hw
  have h2 : (F z).re = φ z - p z := hFre (mem_ball_self hR)
  simp only [Complex.sub_re]
  linarith

/-- **Lemma 13, holomorphic form** (used in the proof of Lemma 19): `h_z = Re H_z` with `H_z`
holomorphic on `D^K(z)` and `H_z(z) = 0`. -/
theorem lemma13_holomorphic (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (rhoBall μ z K) ∧ H z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - (H w).re| ≤ A := by
  obtain ⟨C₁, hC₁, hP1⟩ := abs_localPotential_sub_le Cd
  obtain ⟨γ, A, -, -, hA, hbd⟩ := measure_rhoBall_bounds Cd
  set m := A * max (|K| ^ γ) (|K| ^ (1 / γ)) with hm
  have hm0 : 0 ≤ m := by positivity
  refine ⟨C₁ * m + 1, by positivity, fun φ μ hφ hd z ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨H, hH, hH0, hdec⟩ := lemma13_decomposition hφ K z
  refine ⟨H, hH, hH0, fun w hw ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hK : 0 < K := by
    have := pos_of_mem_ball hw
    exact pos_of_mul_pos_left this hρ.le
  rw [hdec w hw, show φ z + (H w).re + (localPotential μ z (K * massRadius μ z) w -
    localPotential μ z (K * massRadius μ z) z) - φ z - (H w).re =
    localPotential μ z (K * massRadius μ z) w - localPotential μ z (K * massRadius μ z) z by ring]
  refine (hP1 μ hμ z w _ hw).trans ?_
  have hmeas : (μ (ball z (K * massRadius μ z))).toReal ≤ m := by
    have h := (hbd μ hμ z K hK).2
    rw [abs_of_pos hK] at hm
    rw [hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  nlinarith

/-- **Lemma 13** (paper, p. 875), uniform: for every `K` there is `A = A(Cd, K)` such that for every
`z` there is `h_z` harmonic in `D^K(z)` with `h_z(z) = 0` and `|φ - φ(z) - h_z| ≤ A` on `D^K(z)`. -/
theorem lemma13 (Cd : ℝ≥0) (K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ z : ℂ, ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (rhoBall μ z K) ∧ h z = 0 ∧
        ∀ w ∈ rhoBall μ z K, |φ w - φ z - h w| ≤ A := by
  obtain ⟨A, hA, h⟩ := lemma13_holomorphic Cd K
  refine ⟨A, hA, fun φ μ hφ hd z ↦ ?_⟩
  obtain ⟨H, hH, hH0, hb⟩ := h φ μ hφ hd z
  refine ⟨fun w ↦ (H w).re, fun x hx ↦ ?_, by simp [hH0], hb⟩
  exact (hH.analyticAt (isOpen_ball.mem_nhds hx)).harmonicAt_re

/-- **Weighted local maximum principle** (Lemma 13 with `K = 2` and the maximum modulus principle
for `f e^{-H}`): if `|f| e^{-φ} ≤ B` on the circle `|w - z₀| = r ρ(z₀)`, `0 < r ≤ 1`, then
`|f| e^{-φ} ≤ C B` on the closed disc, with `C = C(Cd)`. -/
theorem norm_mul_exp_le_of_sphere (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ (z₀ : ℂ) (r B : ℝ), 0 < r →
        r ≤ 1 → (∀ w ∈ sphere z₀ (r * massRadius μ z₀), ‖f w‖ * Real.exp (-φ w) ≤ B) →
        ∀ z ∈ closedBall z₀ (r * massRadius μ z₀), ‖f z‖ * Real.exp (-φ z) ≤ C * B := by
  obtain ⟨A, -, hAH⟩ := lemma13_holomorphic Cd 2
  refine ⟨Real.exp (2 * A), by positivity, fun φ μ hφ hd f hf z₀ r B hr hr1 hB z hz ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ z₀
  have hρ : 0 < ρ := hμ.massRadius_pos z₀
  obtain ⟨H, hH, -, hHb⟩ := hAH φ μ hφ hd z₀
  set R := r * ρ
  have hR : 0 < R := mul_pos hr hρ
  have hsub : closedBall z₀ R ⊆ rhoBall μ z₀ 2 := closedBall_subset_ball (by nlinarith)
  set G : ℂ → ℂ := fun w ↦ f w * Complex.exp (-H w) with hGdef
  have hGd : DifferentiableOn ℂ G (rhoBall μ z₀ 2) := hf.differentiableOn.mul hH.neg.cexp
  have hdc : DiffContOnCl ℂ G (ball z₀ R) := hGd.diffContOnCl_ball hsub
  have hnormG : ∀ w, ‖G w‖ = ‖f w‖ * Real.exp (-(H w).re) := fun w ↦ by
    simp [hGdef, Complex.norm_exp]
  have hfront : ∀ w ∈ frontier (ball z₀ R), ‖G w‖ ≤ B * Real.exp (φ z₀ + A) := by
    intro w hw
    rw [frontier_ball z₀ hR.ne'] at hw
    have h1 := hHb w (hsub (sphere_subset_closedBall hw))
    rw [hnormG]
    have h2 : Real.exp (-(H w).re) ≤ Real.exp (-φ w) * Real.exp (φ z₀ + A) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [abs_le.1 h1])
    calc ‖f w‖ * Real.exp (-(H w).re) ≤ ‖f w‖ * (Real.exp (-φ w) * Real.exp (φ z₀ + A)) := by
          gcongr
      _ = (‖f w‖ * Real.exp (-φ w)) * Real.exp (φ z₀ + A) := by ring
      _ ≤ B * Real.exp (φ z₀ + A) := by gcongr; exact hB w hw
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfront
    (by rw [closure_ball z₀ hR.ne']; exact hz)
  have h3 := hHb z (hsub hz)
  rw [hnormG] at hmax
  have h4 : Real.exp (-φ z) ≤ Real.exp (-(H z).re) * Real.exp (-φ z₀ + A) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [abs_le.1 h3])
  calc ‖f z‖ * Real.exp (-φ z) ≤ ‖f z‖ * (Real.exp (-(H z).re) * Real.exp (-φ z₀ + A)) := by
        gcongr
    _ = (‖f z‖ * Real.exp (-(H z).re)) * Real.exp (-φ z₀ + A) := by ring
    _ ≤ (B * Real.exp (φ z₀ + A)) * Real.exp (-φ z₀ + A) := by gcongr
    _ = Real.exp (2 * A) * B := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

end MMO
