/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Defs
public import AnalysisToolkit.Measures.LocallyDoubling
public import AnalysisToolkit.Measures.Porous
public import AnalysisToolkit.Measures.BallGeometry

/-!
# Doubling measures: core API (§2.1 of Marco, Massaneda and Ortega-Cerdà, pp. 868–869)

Every quantitative statement is *uniform*: its constants depend only on the doubling constant
`Cd` (and on the explicit parameters).

The qualitative facts (null circles and lines, continuity of `r ↦ μ(D(z,r))`, `μ(D(z,ρ(z))) = 1`)
come from the common library (global doubling implies Mathlib's `IsUnifLocDoublingMeasure`);
the quantitative ones (Lemma 1 at all scales, reverse doubling, Lemma 2, Corollary 3) are proved
directly, with scale-invariant constants.  The first section collects facts about `ρ` and about
doubling that hold for an arbitrary measure.  Adapted from MR2006561 (see `VENDORED_A.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## `ρ` and doubling for arbitrary measures

These facts need no doubling (or hold for every scaling factor).  -/

/-- `ρ` is continuous for every measure (so `sigmaMeasure μ` has a measurable density). -/
theorem continuous_massRadius_any (μ : Measure ℂ) : Continuous (massRadius μ) :=
  AnalysisToolkit.continuous_massRadius μ

/-- A larger measure has a smaller mass radius (at a point where some disc has `μ`-mass `≥ 1`;
otherwise `ρ_μ(z) = sInf ∅ = 0`). -/
theorem massRadius_antitone_measure {μ ν : Measure ℂ} (h : μ ≤ ν) {z : ℂ}
    (hz : ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r)) : massRadius ν z ≤ massRadius μ z :=
  massRadius_anti h (hz.imp fun _ hr ↦ hr.2)

/-- Scaling the measure: `IsDoublingWith (c • μ) Cd` for every `c : ℝ≥0∞`. -/
theorem isDoublingWith_smul {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (c : ℝ≥0∞) :
    IsDoublingWith (c • μ) Cd := by
  intro z r hr
  simp only [smul_apply, smul_eq_mul]
  calc c * μ (ball z (2 * r)) ≤ c * (Cd * μ (ball z r)) := by gcongr; exact h z r hr
    _ = Cd * (c * μ (ball z r)) := mul_left_comm _ _ _

/-- `cφ` is a doubling weight with Laplacian `cμ`, for `c > 0` (the weights `εφ`, `(1 ± ε)φ`). -/
theorem IsDoublingWeight.const_mul {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {c : ℝ} (hc : 0 < c) : IsDoublingWeight (fun z ↦ c * φ z) (ENNReal.ofReal c • μ) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact continuousOn_const.mul hφ.weight.continuousOn
  · intro K hK hKc
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ.weight.measure_lt_top K hK hKc)
  · rw [smul_apply, hφ.weight.measure_compl, smul_zero]
  · intro χ hχ hχc hχs
    simp_rw [mul_assoc]
    rw [integral_const_mul, hφ.weight.integral_mul_laplacian χ hχ hχc hχs, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  · obtain ⟨Cd, hd⟩ := hφ.doubling
    exact ⟨Cd, isDoublingWith_smul hd _⟩
  · intro h0
    apply hφ.ne_zero
    rw [← Measure.measure_univ_eq_zero] at h0 ⊢
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hc0


/-! ## Qualitative facts -/

theorem IsDoublingWeight.isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (hφ : IsDoublingWeight φ μ) (hd : IsDoublingWith μ Cd) : IsDoublingMeasure μ Cd :=
  ⟨hd, hφ.ne_zero, fun z r ↦ (measure_mono ball_subset_closedBall).trans_lt
    (hφ.weight.measure_lt_top _ (subset_univ _) (isCompact_closedBall z r))⟩

theorem IsDoublingWeight.exists_isDoublingMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : ∃ Cd : ℝ≥0, IsDoublingMeasure μ Cd := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  exact ⟨Cd, hφ.isDoublingMeasure hd⟩

/-- A point at prescribed distance `a ≥ 0` from `z` (used for the disjoint-disc arguments). -/
private theorem dist_add_ofReal (z : ℂ) {a : ℝ} (ha : 0 ≤ a) : dist z (z + (a : ℂ)) = a := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha]

namespace IsDoublingMeasure

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- A doubling measure with constant `Cd` is doubling with every larger constant. -/
theorem mono {Cd' : ℝ≥0} (h : IsDoublingMeasure μ Cd) (hC : Cd ≤ Cd') :
    IsDoublingMeasure μ Cd' :=
  ⟨fun z r hr ↦ (h.doublingWith z r hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hC) _),
    h.ne_zero, h.measure_ball_lt_top⟩

/-- A globally doubling measure is uniformly locally doubling in Mathlib's sense. -/
theorem isUnifLocDoublingMeasure (h : IsDoublingMeasure μ Cd) : IsUnifLocDoublingMeasure μ := by
  refine isUnifLocDoublingMeasure_of_measure_ball_two_mul_le (C := Cd) (r₀ := 1) one_pos
    fun x r _ ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 (by linarith : 2 * r ≤ 0), measure_empty]
    exact zero_le
  · exact h.doublingWith x r hr

/-- Iterated doubling: `μ(D(z, 2^k r)) ≤ Cd^k μ(D(z, r))` (every `r`; both sides vanish if
`r ≤ 0`). -/
theorem measure_ball_two_pow_le (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) (k : ℕ) :
    μ (ball z (2 ^ k * r)) ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr), measure_empty]
    exact zero_le
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball z (2 ^ (k + 1) * r)) = μ (ball z (2 * (2 ^ k * r))) := by
          rw [show (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) by ring]
      _ ≤ Cd * μ (ball z (2 ^ k * r)) := h.doublingWith z _ (by positivity)
      _ ≤ Cd * ((Cd : ℝ≥0∞) ^ k * μ (ball z r)) := by gcongr
      _ = (Cd : ℝ≥0∞) ^ (k + 1) * μ (ball z r) := by ring

theorem measure_ball_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball z r) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (ball (0 : ℂ) n) ≠ 0 := by
    by_contra hcon
    apply h.ne_zero
    rw [← Measure.measure_univ_eq_zero, ← iUnion_ball_nat (0 : ℂ)]
    exact measure_iUnion_null fun n ↦ by_contra fun hn ↦ hcon ⟨n, hn⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((n : ℝ) + ‖z‖) / r) (by norm_num : (1 : ℝ) < 2)
  have hk' : (n : ℝ) + ‖z‖ ≤ 2 ^ k * r := by
    rw [div_lt_iff₀ hr] at hk
    linarith
  have hsub : ball (0 : ℂ) n ⊆ ball z (2 ^ k * r) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ < n + ‖z‖ := by linarith
      _ ≤ _ := hk'
  have h1 := (measure_mono hsub).trans (h.measure_ball_two_pow_le z r k)
  rw [pos_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at h1
  exact hn (le_antisymm h1 zero_le)

theorem one_le_const (h : IsDoublingMeasure μ Cd) : 1 ≤ Cd := by
  have ha0 := (h.measure_ball_pos 0 one_pos).ne'
  have hat := (h.measure_ball_lt_top 0 1).ne
  have h2 : 1 * μ (ball (0 : ℂ) 1) ≤ Cd * μ (ball 0 1) := by
    rw [one_mul]
    calc μ (ball (0 : ℂ) 1) ≤ μ (ball 0 (2 * 1)) := measure_mono (ball_subset_ball (by norm_num))
      _ ≤ _ := h.doublingWith 0 1 one_pos
  exact_mod_cast (ENNReal.mul_le_mul_iff_left ha0 hat).1 h2

theorem measure_closedBall_lt_top (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) < ∞ :=
  (measure_mono (closedBall_subset_ball (lt_add_one r))).trans_lt (h.measure_ball_lt_top z _)

theorem isLocallyFiniteMeasure (h : IsDoublingMeasure μ Cd) : IsLocallyFiniteMeasure μ :=
  ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z one_pos, h.measure_ball_lt_top z 1⟩⟩

theorem sigmaFinite (h : IsDoublingMeasure μ Cd) : SigmaFinite μ := by
  have := h.isLocallyFiniteMeasure
  infer_instance

/-- **Reverse doubling** at every scale: `(1 + Cd⁻³) μ(D(z, t)) ≤ μ(D(z, 2t))`
(for `t ≤ 0` both sides vanish). -/
theorem reverse_doubling (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * μ (ball z t) ≤ μ (ball z (2 * t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ball_eq_empty.2 ht, measure_empty, mul_zero]
    exact zero_le
  set y : ℂ := z + ((3 * t / 2 : ℝ) : ℂ)
  have hzy : dist z y = 3 * t / 2 := dist_add_ofReal z (by positivity)
  have h4 : μ (ball z t) ≤ (Cd : ℝ≥0∞) ^ 3 * μ (ball y (t / 2)) := by
    have hsub : ball z t ⊆ ball y (2 ^ 3 * (t / 2)) := by
      intro w hw
      rw [mem_ball] at hw ⊢
      have := dist_triangle w z y
      linarith
    exact (measure_mono hsub).trans (h.measure_ball_two_pow_le y _ 3)
  have hdisj : Disjoint (ball z t) (ball y (t / 2)) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [mem_ball] at hw1 hw2
    have := dist_triangle z w y
    rw [dist_comm z w] at this
    linarith
  have hsub : ball z t ∪ ball y (t / 2) ⊆ ball z (2 * t) := by
    rintro w (hw | hw) <;> rw [mem_ball] at hw ⊢
    · linarith
    · have := dist_triangle w y z
      rw [dist_comm y z] at this
      linarith
  have hC0 : (Cd : ℝ≥0∞) ^ 3 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans_le h.one_le_const).ne')
  have hCt : (Cd : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hη : ((Cd : ℝ≥0∞) ^ 3)⁻¹ * μ (ball z t) ≤ μ (ball y (t / 2)) := by
    calc ((Cd : ℝ≥0∞) ^ 3)⁻¹ * μ (ball z t)
        ≤ ((Cd : ℝ≥0∞) ^ 3)⁻¹ * ((Cd : ℝ≥0∞) ^ 3 * μ (ball y (t / 2))) := by gcongr
      _ = μ (ball y (t / 2)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, one_mul]
  calc (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * μ (ball z t)
      = μ (ball z t) + ((Cd : ℝ≥0∞) ^ 3)⁻¹ * μ (ball z t) := by rw [add_mul, one_mul]
    _ ≤ μ (ball z t) + μ (ball y (t / 2)) := by gcongr
    _ = μ (ball z t ∪ ball y (t / 2)) := (measure_union hdisj measurableSet_ball).symm
    _ ≤ μ (ball z (2 * t)) := measure_mono hsub

/-- Iterated reverse doubling: `(1 + Cd⁻³)^k μ(D(z, t)) ≤ μ(D(z, 2^k t))`. -/
theorem reverse_doubling_pow (h : IsDoublingMeasure μ Cd) (z : ℂ) (t : ℝ) (k : ℕ) :
    (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball z t) ≤ μ (ball z (2 ^ k * t)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) ^ (k + 1) * μ (ball z t)
        = (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * ((1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball z t)) := by
          ring
      _ ≤ (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) * μ (ball z (2 ^ k * t)) := by gcongr
      _ ≤ μ (ball z (2 * (2 ^ k * t))) := h.reverse_doubling z _
      _ = μ (ball z (2 ^ (k + 1) * t)) := by
          rw [show (2 : ℝ) ^ (k + 1) * t = 2 * (2 ^ k * t) by ring]

/-- Circles are null (paper, p. 862: "doubling measures have no mass on circles"). -/
theorem measure_sphere (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : μ (sphere z r) = 0 := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  exact IsUnifLocDoublingMeasure.measure_sphere_eq_zero z r

/-- Real lines in `ℂ` are null. -/
private theorem measure_line (h : IsDoublingMeasure μ Cd) (p v : ℂ) :
    μ {w : ℂ | w - p ∈ Submodule.span ℝ {v}} = 0 := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  refine (isPorous_setOf_sub_mem p (Submodule.isClosed_of_finiteDimensional _)
    fun htop ↦ ?_).measure_eq_zero
  have h1 := finrank_span_le_card (R := ℝ) ({v} : Set ℂ)
  rw [htop, finrank_top, Complex.finrank_real_complex] at h1
  simp at h1

/-- Vertical lines are null (needed for the partition into rectangles). -/
theorem measure_re_eq (h : IsDoublingMeasure μ Cd) (x : ℝ) : μ {w : ℂ | w.re = x} = 0 := by
  refine measure_mono_null ?_ (h.measure_line (x : ℂ) I)
  intro w hw
  have hw' : w.re = x := hw
  refine Submodule.mem_span_singleton.2 ⟨w.im, ?_⟩
  apply Complex.ext <;> simp [hw']

/-- Horizontal lines are null. -/
theorem measure_im_eq (h : IsDoublingMeasure μ Cd) (y : ℝ) : μ {w : ℂ | w.im = y} = 0 := by
  refine measure_mono_null ?_ (h.measure_line ((y : ℂ) * I) 1)
  intro w hw
  have hw' : w.im = y := hw
  refine Submodule.mem_span_singleton.2 ⟨w.re, ?_⟩
  apply Complex.ext <;> simp [hw']

theorem measure_singleton (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ {z} = 0 := by
  rw [← sphere_zero]
  exact h.measure_sphere z 0

/-- Closed and open discs have the same mass. -/
theorem measure_closedBall_eq (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    μ (closedBall z r) = μ (ball z r) := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  exact IsUnifLocDoublingMeasure.measure_closedBall_eq_measure_ball z r

/-- `r ↦ μ(D(z, r))` is continuous (as an `ℝ≥0∞`-valued function on all of `ℝ`). -/
theorem continuous_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Continuous fun r : ℝ ↦ μ (ball z r) := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  exact IsUnifLocDoublingMeasure.continuous_measure_ball z

/-- `r ↦ μ(D(z, r))` is continuous on `(0, ∞)`. -/
theorem continuousOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    ContinuousOn (fun r : ℝ ↦ (μ (ball z r)).toReal) (Ioi 0) := fun r _ ↦
  (ContinuousAt.comp (g := ENNReal.toReal) (f := fun r : ℝ ↦ μ (ball z r))
    (ENNReal.continuousAt_toReal (h.measure_ball_lt_top z r).ne)
    (h.continuous_measure_ball z).continuousAt).continuousWithinAt

/-- `r ↦ μ(D(z, r))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_measure_ball (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    StrictMonoOn (fun r : ℝ ↦ μ (ball z r)) (Ioi 0) := by
  intro r hr r' _ hrr'
  rw [mem_Ioi] at hr
  set y : ℂ := z + (((r + r') / 2 : ℝ) : ℂ)
  have hzy : dist z y = (r + r') / 2 := dist_add_ofReal z (by linarith)
  have hsub : ball y ((r' - r) / 2) ⊆ ball z r' := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have := dist_triangle w y z
    rw [dist_comm y z] at this
    linarith
  have hdisj : Disjoint (ball z r) (ball y ((r' - r) / 2)) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [mem_ball] at hw1 hw2
    have := dist_triangle z w y
    rw [dist_comm z w] at this
    linarith
  calc μ (ball z r) < μ (ball z r) + μ (ball y ((r' - r) / 2)) :=
        ENNReal.lt_add_right (h.measure_ball_lt_top z r).ne
          (h.measure_ball_pos y (by linarith)).ne'
    _ = μ (ball z r ∪ ball y ((r' - r) / 2)) := (measure_union hdisj measurableSet_ball).symm
    _ ≤ μ (ball z r') := measure_mono (union_subset (ball_subset_ball hrr'.le) hsub)

/-- `μ(ℂ) = ∞`; more precisely `μ(D(z, r)) → ∞` as `r → ∞`. -/
theorem tendsto_measure_ball_atTop (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    Tendsto (fun r : ℝ ↦ μ (ball z r)) atTop (𝓝 ∞) := by
  set q : ℝ≥0∞ := 1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹
  have hq1 : 1 < q := ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  have ha0 : μ (ball z 1) ≠ 0 := (h.measure_ball_pos z one_pos).ne'
  have hlim : Tendsto (fun k : ℕ ↦ q ^ k * μ (ball z 1)) atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.mul_const (b := μ (ball z 1))
      (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hq1) (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul ha0] at this
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds ENNReal.coe_lt_top)).exists
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ k)] with r hr
  calc (M : ℝ≥0∞) < q ^ k * μ (ball z 1) := hk
    _ ≤ μ (ball z (2 ^ k * 1)) := h.reverse_doubling_pow z 1 k
    _ ≤ μ (ball z r) := measure_mono (ball_subset_ball (by linarith))

/-- Every point has a disc of mass `≥ 1` around it (the hypothesis of the library's
theory of the mass radius). -/
private theorem exists_one_le (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ 1 ≤ μ (ball z r) := by
  obtain ⟨r, hr1, hr2⟩ := (((h.tendsto_measure_ball_atTop z).eventually
    (lt_mem_nhds ENNReal.one_lt_top)).and (eventually_gt_atTop 0)).exists
  exact ⟨r, hr2, hr1.le⟩

theorem massRadius_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) : 0 < massRadius μ z := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  exact AnalysisToolkit.massRadius_pos ((h.exists_one_le z).imp fun _ hr ↦ hr.2)

/-- `μ(D(z, ρ(z))) = 1` (paper, p. 862). -/
theorem measure_ball_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (ball z (massRadius μ z)) = 1 := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  exact AnalysisToolkit.measure_ball_massRadius ((h.exists_one_le z).imp fun _ hr ↦ hr.2)

theorem measure_closedBall_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    μ (closedBall z (massRadius μ z)) = 1 := by
  rw [h.measure_closedBall_eq]
  exact h.measure_ball_massRadius z

/-- `μ(D^1(z)) = 1`. -/
theorem measure_rhoBall_one (h : IsDoublingMeasure μ Cd) (z : ℂ) : μ (rhoBall μ z 1) = 1 := by
  rw [rhoBall, one_mul]
  exact h.measure_ball_massRadius z

/-- `μ(D(z, r)) < 1 ↔ r < ρ(z)`.  (For `r ≤ 0` both sides hold.) -/
theorem measure_ball_lt_one_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    μ (ball z r) < 1 ↔ r < massRadius μ z := by
  constructor
  · intro h1
    by_contra hcon
    have := (h.measure_ball_massRadius z).symm.le.trans
      (measure_mono (ball_subset_ball (not_lt.1 hcon)))
    exact absurd h1 (not_lt.2 this)
  · exact measure_ball_lt_one_of_lt_massRadius

/-- `1 ≤ μ(D(z, r)) ↔ ρ(z) ≤ r` (the contrapositive form of `measure_ball_lt_one_iff`). -/
theorem one_le_measure_ball_iff (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} :
    1 ≤ μ (ball z r) ↔ massRadius μ z ≤ r := by
  rw [← not_lt, h.measure_ball_lt_one_iff, not_lt]

/-- **(6), p. 869**: `ρ` is 1-Lipschitz, `|ρ(z) - ρ(ζ)| ≤ |z - ζ|`. -/
theorem lipschitzWith_massRadius (_h : IsDoublingMeasure μ Cd) :
    LipschitzWith 1 (massRadius μ) :=
  AnalysisToolkit.lipschitzWith_massRadius μ

theorem continuous_massRadius (h : IsDoublingMeasure μ Cd) : Continuous (massRadius μ) :=
  h.lipschitzWith_massRadius.continuous

/-- Scaling the measure: `c μ` is doubling with the same constant. -/
theorem smul (h : IsDoublingMeasure μ Cd) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    IsDoublingMeasure (c • μ) Cd := by
  refine ⟨isDoublingWith_smul h.doublingWith c, ?_, fun z r ↦ ?_⟩
  · intro h0
    apply h.ne_zero
    rw [← Measure.measure_univ_eq_zero] at h0 ⊢
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left hc
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc'.lt_top (h.measure_ball_lt_top z r)

/-- `0 < μ(D(z, r))` as a real number, for `r > 0`. -/
private theorem toReal_measure_ball_pos (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < (μ (ball z r)).toReal :=
  ENNReal.toReal_pos (h.measure_ball_pos z hr).ne' (h.measure_ball_lt_top z r).ne

/-- `μ(D(z, ρ(z))) = 1` as a real number. -/
private theorem toReal_measure_ball_massRadius (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    (μ (ball z (massRadius μ z))).toReal = 1 := by
  rw [h.measure_ball_massRadius z, ENNReal.toReal_one]

/-- `ρ(z) ≤ r` as soon as `μ(D(z, r)) ≥ 1` in real terms. -/
private theorem massRadius_le_of_one_le_toReal (h : IsDoublingMeasure μ Cd) (z : ℂ) {r : ℝ}
    (hr : 1 ≤ (μ (ball z r)).toReal) : massRadius μ z ≤ r := by
  refine (h.one_le_measure_ball_iff z).1 ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_iff_le_toReal (h.measure_ball_lt_top z r).ne).2 hr

end IsDoublingMeasure

/-! ## Lemma 1 and its consequences (uniform constants) -/

/-- `a ^ log₂ q = q ^ log₂ a`.  Copied from `OrtegaCerdaMultipliers/Doubling/Abstract.lean` of
MR2006561 (`OC.rpow_logb_comm`). -/
private theorem rpow_logb_comm {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    a ^ Real.logb 2 q = q ^ Real.logb 2 a := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hq, Real.logb, Real.logb]
  ring_nf

/-- Pass an inequality `a ≤ x b` from `ℝ≥0∞` to `ℝ`. -/
private theorem toReal_le_mul_toReal {a b : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (hb : b ≠ ∞)
    (h : a ≤ ENNReal.ofReal x * b) : a.toReal ≤ x * b.toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx] at this

/-- **Upper doubling bound**: for discs `D(z, r) ⊆ D(z', R)`-like configurations,
`μ(D(z', R)) ≤ A (R/r)^s μ(D(z, r))` whenever `r ≤ R` and `|z - z'| ≤ R`. -/
theorem measure_ball_le_rpow (Cd : ℝ≥0) :
    ∃ A s : ℝ, 1 ≤ A ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → r ≤ R → dist z z' ≤ R →
        μ (ball z' R) ≤ ENNReal.ofReal (A * (R / r) ^ s) * μ (ball z r) := by
  set D : ℝ≥0 := max Cd 2
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast le_max_right Cd 2
  have hDpos : (0 : ℝ) < D := by linarith
  refine ⟨(D : ℝ) ^ 2, Real.logb 2 D, by nlinarith, Real.logb_pos (by norm_num) (by linarith),
    ?_⟩
  intro μ hμ z z' r R hr hrR hzz'
  have hμD := hμ.mono (le_max_left Cd 2 : Cd ≤ D)
  have hq1 : 1 ≤ R / r := (one_le_div hr).2 hrR
  have hqpos : 0 < R / r := by linarith
  set L := Real.logb 2 (R / r)
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hq1
  set k := ⌈L⌉₊
  have hk : R ≤ 2 ^ k * r := by
    have : R / r ≤ 2 ^ k := by
      calc R / r = 2 ^ L := (Real.rpow_logb (by norm_num) (by norm_num) hqpos).symm
        _ ≤ 2 ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
        _ = 2 ^ k := Real.rpow_natCast 2 k
    rwa [div_le_iff₀ hr] at this
  have hsub : ball z' R ⊆ ball z (2 ^ (k + 1) * r) := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have := dist_triangle w z' z
    rw [dist_comm z' z] at this
    have e : (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) := by ring
    linarith
  have h1 := (measure_mono hsub).trans (hμD.measure_ball_two_pow_le z r (k + 1))
  have hreal : (D : ℝ) ^ (k + 1) ≤ (D : ℝ) ^ 2 * (R / r) ^ Real.logb 2 D := by
    calc (D : ℝ) ^ (k + 1) = (D : ℝ) ^ ((k : ℝ) + 1) := by
          rw [← Real.rpow_natCast]; push_cast; ring_nf
      _ ≤ (D : ℝ) ^ (L + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.ceil_lt_add_one hL0])
      _ = (D : ℝ) ^ 2 * (D : ℝ) ^ L := by rw [Real.rpow_add hDpos, Real.rpow_two, mul_comm]
      _ = (D : ℝ) ^ 2 * (R / r) ^ Real.logb 2 D := by rw [rpow_logb_comm hDpos hqpos]
  have hpow : (D : ℝ≥0∞) ^ (k + 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * (R / r) ^ Real.logb 2 D) := by
    have e : (D : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal ((D : ℝ) ^ (k + 1)) := by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [e]
    exact ENNReal.ofReal_le_ofReal hreal
  calc μ (ball z' R) ≤ (D : ℝ≥0∞) ^ (k + 1) * μ (ball z r) := h1
    _ ≤ _ := by gcongr

/-- **Reverse doubling bound**: `(R/r)^δ μ(D(z, r)) ≲ μ(D(z', R))` whenever
`D(z, r) ⊆ D(z', R)`. -/
theorem rpow_le_measure_ball (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → ball z r ⊆ ball z' R →
        ENNReal.ofReal ((R / r) ^ δ) * μ (ball z r) ≤ ENNReal.ofReal A * μ (ball z' R) := by
  set D : ℝ≥0 := max Cd 2
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast le_max_right Cd 2
  have hDpos : (0 : ℝ) < D := by linarith
  set a : ℝ := 1 + ((D : ℝ) ^ 3)⁻¹ with ha
  have ha1 : 1 < a := by
    have : 0 < ((D : ℝ) ^ 3)⁻¹ := by positivity
    linarith
  have ha2 : a ≤ 2 := by
    have : ((D : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith
  refine ⟨2 * D, Real.logb 2 a, by linarith, Real.logb_pos (by norm_num) ha1, ?_⟩
  intro μ hμ z z' r R hr hsub
  have hμD := hμ.mono (le_max_left Cd 2 : Cd ≤ D)
  have hzz' : dist z z' < R := hsub (mem_ball_self hr)
  have hA1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * D) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hδ0 : 0 ≤ Real.logb 2 a := Real.logb_nonneg (by norm_num) ha1.le
  rcases lt_or_ge R r with hRr | hrR
  · -- `R < r`: then `(R/r)^δ ≤ 1` and the inclusion suffices
    have hR : 0 < R := dist_nonneg.trans_lt hzz'
    have h1 : (R / r) ^ Real.logb 2 a ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr).2 hRr.le) hδ0
    calc ENNReal.ofReal ((R / r) ^ Real.logb 2 a) * μ (ball z r) ≤ 1 * μ (ball z' R) := by
          gcongr
          exact ENNReal.ofReal_le_one.2 h1
      _ ≤ _ := by gcongr
  · have hq1 : 1 ≤ R / r := (one_le_div hr).2 hrR
    have hqpos : 0 < R / r := by linarith
    set L := Real.logb 2 (R / r)
    have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hq1
    set k := ⌊L⌋₊
    have hk : 2 ^ k * r ≤ R := by
      have : (2 : ℝ) ^ k ≤ R / r := by
        calc (2 : ℝ) ^ k = 2 ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
          _ ≤ 2 ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hL0)
          _ = R / r := Real.rpow_logb (by norm_num) (by norm_num) hqpos
      rwa [le_div_iff₀ hr] at this
    have hsub2 : ball z R ⊆ ball z' (2 * R) := by
      intro w hw
      rw [mem_ball] at hw ⊢
      have := dist_triangle w z z'
      linarith
    have hR : 0 < R := by linarith
    have hmain : (1 + ((D : ℝ≥0∞) ^ 3)⁻¹) ^ k * μ (ball z r) ≤ D * μ (ball z' R) :=
      (hμD.reverse_doubling_pow z r k).trans ((measure_mono (ball_subset_ball hk)).trans
        ((measure_mono hsub2).trans (hμD.doublingWith z' R hR)))
    have ea : (1 + ((D : ℝ≥0∞) ^ 3)⁻¹) = ENNReal.ofReal a := by
      rw [ha, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hDpos.le,
        ENNReal.ofReal_coe_nnreal]
    rw [ea] at hmain
    have hreal : (R / r) ^ Real.logb 2 a ≤ a * a ^ k := by
      rw [← rpow_logb_comm (by linarith) hqpos]
      have h1 : a ^ L ≤ a ^ ((k : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le ha1.le (Nat.lt_floor_add_one L).le
      rwa [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_natCast, mul_comm] at h1
    have hDa : ENNReal.ofReal a * (D : ℝ≥0∞) ≤ ENNReal.ofReal (2 * D) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ENNReal.ofReal ((R / r) ^ Real.logb 2 a) * μ (ball z r)
        ≤ ENNReal.ofReal (a * a ^ k) * μ (ball z r) := by gcongr
      _ = ENNReal.ofReal a * (ENNReal.ofReal a ^ k * μ (ball z r)) := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow (by linarith), mul_assoc]
      _ ≤ ENNReal.ofReal a * (D * μ (ball z' R)) := by gcongr
      _ = (ENNReal.ofReal a * D) * μ (ball z' R) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (2 * D) * μ (ball z' R) := by gcongr

/-- Real-valued form of `measure_ball_le_rpow`. -/
private theorem measure_ball_le_rpow_real (Cd : ℝ≥0) :
    ∃ A s : ℝ, 1 ≤ A ∧ 0 < s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → r ≤ R → dist z z' ≤ R →
        (μ (ball z' R)).toReal ≤ A * (R / r) ^ s * (μ (ball z r)).toReal := by
  obtain ⟨A, s, hA, hs, h⟩ := measure_ball_le_rpow Cd
  refine ⟨A, s, hA, hs, fun μ hμ z z' r R hr hrR hzz' ↦ ?_⟩
  have hq : 0 ≤ R / r := div_nonneg (hr.le.trans hrR) hr.le
  exact toReal_le_mul_toReal (by positivity) (hμ.measure_ball_lt_top z r).ne
    (h μ hμ z z' r R hr hrR hzz')

/-- Real-valued form of `rpow_le_measure_ball`. -/
private theorem rpow_le_measure_ball_real (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r R : ℝ), 0 < r → ball z r ⊆ ball z' R →
        (R / r) ^ δ * (μ (ball z r)).toReal ≤ A * (μ (ball z' R)).toReal := by
  obtain ⟨A, δ, hA, hδ, h⟩ := rpow_le_measure_ball Cd
  refine ⟨A, δ, hA, hδ, fun μ hμ z z' r R hr hsub ↦ ?_⟩
  have hR : 0 < R := by
    have := mem_ball.1 (hsub (mem_ball_self hr))
    exact (dist_nonneg).trans_lt this
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hμ.measure_ball_lt_top z' R).ne) (h μ hμ z z' r R hr hsub)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by linarith)] at this

/-- **Lemma 1** (paper, p. 868; [Chr91, Lemma 2.1]) in the printed form: there is `γ > 0` such that
for discs `D = D(z, r)`, `D' = D(z', r')` with `r ≥ r'` and `D ∩ D' ≠ ∅`,
`(μ(D)/μ(D'))^γ ≲ r/r' ≲ (μ(D)/μ(D'))^{1/γ}`. -/
theorem lemma1 (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z z' : ℂ) (r r' : ℝ), 0 < r' → r' ≤ r → (ball z r ∩ ball z' r').Nonempty →
        ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ γ ≤ A * (r / r') ∧
          r / r' ≤ A * ((μ (ball z r)).toReal / (μ (ball z' r')).toReal) ^ (1 / γ) := by
  obtain ⟨Au, s, hAu, hs, hup⟩ := measure_ball_le_rpow_real Cd
  obtain ⟨Al, δ, hAl, hδ, hlow⟩ := rpow_le_measure_ball_real Cd
  set γ : ℝ := min 1 (min (1 / s) δ)
  have hγ : 0 < γ := lt_min one_pos (lt_min (by positivity) hδ)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγs : γ ≤ 1 / s := (min_le_right _ _).trans (min_le_left _ _)
  have hγδ : γ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℝ := Al * (Au * 3 ^ s) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ (3 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
    have : 1 ≤ Au * 3 ^ s := one_le_mul_of_one_le_of_one_le hAu this
    exact one_le_mul_of_one_le_of_one_le hAl this
  refine ⟨γ, max (max 1 (2 * Au ^ (1 / s))) (K ^ (1 / γ)), hγ, hγ1,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro μ hμ z z' r r' hr' hrr ⟨w₀, hw₀, hw₀'⟩
  rw [mem_ball] at hw₀ hw₀'
  have hr : 0 < r := hr'.trans_le hrr
  have hzz' : dist z' z < 2 * r := by
    have := dist_triangle z' w₀ z
    rw [dist_comm z' w₀] at this
    linarith
  set a := (μ (ball z r)).toReal
  set a' := (μ (ball z' r')).toReal
  have ha0 : 0 < a := hμ.toReal_measure_ball_pos z hr
  have ha'0 : 0 < a' := hμ.toReal_measure_ball_pos z' hr'
  set Q := a / a' with hQ
  have hQ0 : 0 < Q := div_pos ha0 ha'0
  set q := r / r' with hq
  have hq1 : 1 ≤ q := (one_le_div hr').2 hrr
  constructor
  · -- upper bound: `Q ≤ Au (2q)^s`
    have h2 : (μ (ball z (2 * r))).toReal ≤ Au * (2 * r / r') ^ s * a' :=
      hup μ hμ z' z r' (2 * r) hr' (by linarith) hzz'.le
    have hmono : a ≤ (μ (ball z (2 * r))).toReal :=
      ENNReal.toReal_mono (hμ.measure_ball_lt_top z _).ne
        (measure_mono (ball_subset_ball (by linarith)))
    have h2q : 2 * r / r' = 2 * q := by rw [hq, mul_div_assoc]
    have hQU : Q ≤ Au * (2 * q) ^ s := by
      rw [hQ, div_le_iff₀ ha'0]
      rw [h2q] at h2
      linarith
    rcases le_or_gt 1 Q with hQ1 | hQ1
    · calc Q ^ γ ≤ Q ^ (1 / s) := Real.rpow_le_rpow_of_exponent_le hQ1 hγs
        _ ≤ (Au * (2 * q) ^ s) ^ (1 / s) := Real.rpow_le_rpow hQ0.le hQU (by positivity)
        _ = Au ^ (1 / s) * (2 * q) := by
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hs.ne', Real.rpow_one]
        _ = 2 * Au ^ (1 / s) * q := by ring
        _ ≤ _ := by
            gcongr
            exact (le_max_right _ _).trans (le_max_left _ _)
    · calc Q ^ γ ≤ 1 := Real.rpow_le_one hQ0.le hQ1.le hγ.le
        _ ≤ 1 * q := by linarith
        _ ≤ _ := by
            gcongr
            exact (le_max_left _ _).trans (le_max_left _ _)
  · -- lower bound: `q^γ ≤ q^δ ≤ (3q)^δ ≤ K Q`
    have hsub : ball z' r' ⊆ ball z (3 * r) := by
      intro w hw
      rw [mem_ball] at hw ⊢
      have := dist_triangle w z' z
      linarith
    have h3 := hlow μ hμ z' z r' (3 * r) hr' hsub
    have h4 : (μ (ball z (3 * r))).toReal ≤ Au * (3 * r / r) ^ s * a :=
      hup μ hμ z z r (3 * r) hr (by linarith) (by rw [dist_self]; linarith)
    rw [show 3 * r / r = 3 by field_simp] at h4
    have h3q : 3 * r / r' = 3 * q := by rw [hq, mul_div_assoc]
    rw [h3q] at h3
    have hqKQ : q ^ γ ≤ K * Q := by
      have e1 : q ^ γ ≤ q ^ δ := Real.rpow_le_rpow_of_exponent_le hq1 hγδ
      have e2 : q ^ δ ≤ (3 * q) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
      have e3 : (3 * q) ^ δ * a' ≤ K * a := by
        calc (3 * q) ^ δ * a' ≤ Al * (μ (ball z (3 * r))).toReal := h3
          _ ≤ Al * (Au * 3 ^ s * a) := by gcongr
          _ = K * a := by rw [hK]; ring
      have e4 : (3 * q) ^ δ ≤ K * Q := by
        rw [hQ, ← mul_div_assoc K a a', le_div_iff₀ ha'0]
        exact e3
      linarith
    calc q = (q ^ γ) ^ (1 / γ) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hγ.ne', Real.rpow_one]
      _ ≤ (K * Q) ^ (1 / γ) := Real.rpow_le_rpow (by positivity) hqKQ (by positivity)
      _ = K ^ (1 / γ) * Q ^ (1 / γ) := Real.mul_rpow (by linarith) hQ0.le
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

/-- **Remark 1, (4)** (p. 868): `r^γ ≲ μ(D^r(z)) ≲ r^{1/γ}` for `r ≥ 1`, and
`r^{1/γ} ≲ μ(D^r(z)) ≲ r^γ` for `0 < r ≤ 1`, uniformly in `z`. -/
theorem measure_rhoBall_bounds (Cd : ℝ≥0) :
    ∃ γ A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z : ℂ) (r : ℝ), 0 < r →
        ENNReal.ofReal (A⁻¹ * min (r ^ γ) (r ^ (1 / γ))) ≤ μ (rhoBall μ z r) ∧
          μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * max (r ^ γ) (r ^ (1 / γ))) := by
  obtain ⟨Au, s, hAu, hs, hup⟩ := measure_ball_le_rpow_real Cd
  obtain ⟨Al, δ, -, hδ, hlow⟩ := rpow_le_measure_ball_real Cd
  set γ : ℝ := min 1 (min (1 / s) δ)
  have hγ : 0 < γ := lt_min one_pos (lt_min (by positivity) hδ)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγs : γ ≤ 1 / s := (min_le_right _ _).trans (min_le_left _ _)
  have hγδ : γ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hsγ : s ≤ 1 / γ := by
    rw [le_one_div hs hγ]
    exact hγs
  set A := max Au Al
  have hA1 : 1 ≤ A := hAu.trans (le_max_left _ _)
  refine ⟨γ, A, hγ, hγ1, by linarith, ?_⟩
  intro μ hμ z r hr
  have hρ := hμ.massRadius_pos z
  have hρ1 := hμ.toReal_measure_ball_massRadius z
  have hfin := (hμ.measure_ball_lt_top z (r * massRadius μ z)).ne
  rw [rhoBall]
  set m := (μ (ball z (r * massRadius μ z))).toReal
  have hm0 : 0 < m := hμ.toReal_measure_ball_pos z (by positivity)
  -- it suffices to prove the bounds for `m`
  suffices H : A⁻¹ * min (r ^ γ) (r ^ (1 / γ)) ≤ m ∧ m ≤ A * max (r ^ γ) (r ^ (1 / γ)) by
    refine ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).2 H.1, ?_⟩
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).2 H.2
  rcases le_or_gt 1 r with hr1 | hr1
  · -- `r ≥ 1`
    have hrr : massRadius μ z ≤ r * massRadius μ z := le_mul_of_one_le_left hρ.le hr1
    have hu := hup μ hμ z z (massRadius μ z) (r * massRadius μ z) hρ hrr
      (by rw [dist_self]; positivity)
    have hl := hlow μ hμ z z (massRadius μ z) (r * massRadius μ z) hρ (ball_subset_ball hrr)
    rw [mul_div_assoc, div_self hρ.ne', mul_one, hρ1, mul_one] at hu hl
    constructor
    · -- `A⁻¹ min ≤ A⁻¹ r^δ ≤ m`
      have e1 : min (r ^ γ) (r ^ (1 / γ)) ≤ r ^ δ :=
        (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hr1 hγδ)
      have e2 : r ^ δ ≤ A * m := hl.trans (by gcongr; exact le_max_right _ _)
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    · calc m ≤ Au * r ^ s := hu
        _ ≤ A * max (r ^ γ) (r ^ (1 / γ)) := by
            gcongr
            · exact le_max_left _ _
            · exact (Real.rpow_le_rpow_of_exponent_le hr1 hsγ).trans (le_max_right _ _)
  · -- `r < 1`
    have hrr : r * massRadius μ z ≤ massRadius μ z := mul_le_of_le_one_left hρ.le hr1.le
    have hrρ : 0 < r * massRadius μ z := by positivity
    have hu := hup μ hμ z z (r * massRadius μ z) (massRadius μ z) hrρ hrr
      (by rw [dist_self]; positivity)
    have hl := hlow μ hμ z z (r * massRadius μ z) (massRadius μ z) hrρ (ball_subset_ball hrr)
    have e : massRadius μ z / (r * massRadius μ z) = r⁻¹ := by field_simp
    rw [e, hρ1] at hu hl
    rw [mul_one] at hl
    have hrinv : ∀ t : ℝ, (r⁻¹) ^ t * r ^ t = 1 := fun t ↦ by
      rw [Real.inv_rpow hr.le, inv_mul_cancel₀ (by positivity)]
    constructor
    · -- `1 ≤ Au r^{-s} m`, so `r^s ≤ A m`
      have e1 : min (r ^ γ) (r ^ (1 / γ)) ≤ r ^ s :=
        (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hr hr1.le hsγ)
      have e2 : r ^ s ≤ A * m := by
        have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ r ^ s)
        calc r ^ s ≤ r ^ s * (Au * r⁻¹ ^ s * m) := by simpa using this
          _ = Au * m * (r⁻¹ ^ s * r ^ s) := by ring
          _ = Au * m := by rw [hrinv, mul_one]
          _ ≤ A * m := by gcongr; exact le_max_left _ _
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    · -- `r^{-δ} m ≤ Al`, so `m ≤ Al r^δ`
      have e1 : r ^ δ ≤ max (r ^ γ) (r ^ (1 / γ)) :=
        (Real.rpow_le_rpow_of_exponent_ge hr hr1.le hγδ).trans (le_max_left _ _)
      have e2 : m ≤ Al * r ^ δ := by
        have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ r ^ δ)
        calc m = r ^ δ * (r⁻¹ ^ δ * m) := by
              rw [← mul_assoc, mul_comm (r ^ δ), hrinv, one_mul]
          _ ≤ r ^ δ * Al := this
          _ = Al * r ^ δ := mul_comm _ _
      calc m ≤ Al * r ^ δ := e2
        _ ≤ A * max (r ^ γ) (r ^ (1 / γ)) := by
            gcongr
            exact le_max_right _ _

/-- **Core of Lemma 2**: if `|z - ζ| ≥ ρ(ζ)` then
`ρ(z) ≤ A₂ ρ(ζ) (|z - ζ|/ρ(ζ))^{1-δ₂}`, with `A₂, δ₂` depending only on `Cd`. -/
private theorem massRadius_le_core (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, massRadius μ ζ ≤ dist z ζ →
        massRadius μ z ≤ A * massRadius μ ζ * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  obtain ⟨Au, s, hAu, hs, hup⟩ := measure_ball_le_rpow_real Cd
  obtain ⟨Al, δ₀, hAl, hδ₀, hlow⟩ := rpow_le_measure_ball_real Cd
  set K : ℝ := Al * Au with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hAl hAu
  set δ : ℝ := min (δ₀ / s) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hδs : δ ≤ δ₀ / s := min_le_left _ _
  have hK1s : 1 ≤ K ^ (1 / s) := Real.one_le_rpow hK1 (by positivity)
  refine ⟨2 * K ^ (1 / s), δ, by linarith, hδ, hδ2, ?_⟩
  intro μ hμ z ζ hd
  set d := dist z ζ
  set ρz := massRadius μ z
  set ρζ := massRadius μ ζ
  have hρζ : 0 < ρζ := hμ.massRadius_pos ζ
  have hρz : 0 < ρz := hμ.massRadius_pos z
  have hd0 : 0 < d := hρζ.trans_le hd
  -- `B(ζ, ρ(ζ)) ⊆ B(z, 2d)`
  have hsub : ball ζ ρζ ⊆ ball z (2 * d) := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have := dist_triangle w ζ z
    rw [dist_comm ζ z] at this
    linarith
  have hl := hlow μ hμ ζ z ρζ (2 * d) hρζ hsub
  rw [hμ.toReal_measure_ball_massRadius, mul_one] at hl
  -- `ρ(z) ≤ 2d`
  have hρz2d : ρz ≤ 2 * d := by
    refine hμ.massRadius_le_of_one_le_toReal z ?_
    have h2 := ENNReal.toReal_mono (hμ.measure_ball_lt_top z _).ne (measure_mono hsub)
    rwa [hμ.toReal_measure_ball_massRadius] at h2
  have hu := hup μ hμ z z ρz (2 * d) hρz hρz2d (by rw [dist_self]; positivity)
  rw [hμ.toReal_measure_ball_massRadius, mul_one] at hu
  -- `y^{δ₀} ≤ K w^s` with `y = 2d/ρ(ζ)`, `w = 2d/ρ(z)`
  set y := 2 * d / ρζ with hy
  set w := 2 * d / ρz with hw
  have hy0 : 0 < y := by positivity
  have hw0 : 0 < w := by positivity
  have hy1 : 1 ≤ y := (one_le_div hρζ).2 (by linarith)
  have hyw : y ^ δ₀ ≤ K * w ^ s := by
    calc y ^ δ₀ ≤ Al * (μ (ball z (2 * d))).toReal := hl
      _ ≤ Al * (Au * w ^ s) := by gcongr
      _ = K * w ^ s := by rw [hK]; ring
  have hyw' : y ^ (δ₀ / s) ≤ K ^ (1 / s) * w := by
    calc y ^ (δ₀ / s) = (y ^ δ₀) ^ (1 / s) := by
          rw [← Real.rpow_mul hy0.le, mul_one_div]
      _ ≤ (K * w ^ s) ^ (1 / s) := Real.rpow_le_rpow (by positivity) hyw (by positivity)
      _ = K ^ (1 / s) * w := by
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hw0.le,
            mul_one_div_cancel hs.ne', Real.rpow_one]
  -- `ρ(z)/ρ(ζ) = y/w ≤ K^{1/s} y^{1 - δ₀/s} ≤ K^{1/s} y^{1-δ}`
  have hy_split : y = y ^ (1 - δ₀ / s) * y ^ (δ₀ / s) := by
    rw [← Real.rpow_add hy0, sub_add_cancel, Real.rpow_one]
  have hratio : ρz / ρζ = y / w := by
    rw [hy, hw]
    field_simp
  have hyw2 : y / w ≤ K ^ (1 / s) * y ^ (1 - δ) := by
    rw [div_le_iff₀ hw0]
    have e1 : y ^ (1 - δ₀ / s) ≤ y ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    calc y = y ^ (1 - δ₀ / s) * y ^ (δ₀ / s) := hy_split
      _ ≤ y ^ (1 - δ) * (K ^ (1 / s) * w) := by gcongr
      _ = K ^ (1 / s) * y ^ (1 - δ) * w := by ring
  -- `y^{1-δ} = 2^{1-δ} (d/ρ(ζ))^{1-δ} ≤ 2 (d/ρ(ζ))^{1-δ}`
  have hy2 : y ^ (1 - δ) ≤ 2 * (d / ρζ) ^ (1 - δ) := by
    rw [hy, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    calc (2 : ℝ) ^ (1 - δ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have : ρz / ρζ ≤ 2 * K ^ (1 / s) * (d / ρζ) ^ (1 - δ) := by
    rw [hratio]
    calc y / w ≤ K ^ (1 / s) * y ^ (1 - δ) := hyw2
      _ ≤ K ^ (1 / s) * (2 * (d / ρζ) ^ (1 - δ)) := by gcongr
      _ = 2 * K ^ (1 / s) * (d / ρζ) ^ (1 - δ) := by ring
  rw [div_le_iff₀ hρζ] at this
  linarith

/-- **Lemma 2** (p. 869; [Chr91, p. 205]): if `ζ ∉ D(z)` then
`ρ(z)/ρ(ζ) ≲ (|z - ζ|/ρ(ζ))^{1-δ}` for some `δ ∈ (0, 1)` depending only on `Cd`. -/
theorem lemma2 (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, massRadius μ z ≤ dist z ζ →
        massRadius μ z / massRadius μ ζ ≤ A * (dist z ζ / massRadius μ ζ) ^ (1 - δ) := by
  obtain ⟨A, δ, hA, hδ, hδ2, hcore⟩ := massRadius_le_core Cd
  refine ⟨A, δ, by linarith, hδ, by linarith, fun μ hμ z ζ hz ↦ ?_⟩
  have hρζ : 0 < massRadius μ ζ := hμ.massRadius_pos ζ
  rcases le_or_gt (massRadius μ ζ) (dist z ζ) with hd | hd
  · rw [div_le_iff₀ hρζ]
    have := hcore μ hμ z ζ hd
    linarith
  · have hx0 : 0 ≤ dist z ζ / massRadius μ ζ := div_nonneg dist_nonneg hρζ.le
    have hx1 : dist z ζ / massRadius μ ζ ≤ 1 := (div_le_one hρζ).2 hd.le
    calc massRadius μ z / massRadius μ ζ ≤ dist z ζ / massRadius μ ζ := by gcongr
      _ ≤ (dist z ζ / massRadius μ ζ) ^ (1 - δ) :=
          Real.self_le_rpow_of_le_one hx0 hx1 (by linarith)
      _ ≤ A * (dist z ζ / massRadius μ ζ) ^ (1 - δ) :=
          le_mul_of_one_le_left (by positivity) hA

/-- **Global comparison of `ρ`** (scale-invariant form of Remark 1, (5), p. 868, and of
Lemma 2): `ρ(ζ) ≤ A ρ(z) (1 + |z-ζ|/ρ(z))^{1-δ}` and `ρ(z) ≤ A ρ(ζ) (1 + |z-ζ|/ρ(z))^η`. -/
theorem massRadius_comparison (Cd : ℝ≥0) :
    ∃ A δ η : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧ 0 < η ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ,
        massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) ∧
          massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := by
  obtain ⟨A₂, δ, hA₂, hδ, hδ2, hcore⟩ := massRadius_le_core Cd
  have hδ1 : δ < 1 := by linarith
  set η : ℝ := (1 - δ) / δ with hηdef
  have hη : 0 < η := div_pos (by linarith) hδ
  have hA₂le : A₂ ≤ A₂ ^ (1 / δ) := by
    calc A₂ = A₂ ^ (1 : ℝ) := (Real.rpow_one A₂).symm
      _ ≤ A₂ ^ (1 / δ) :=
          Real.rpow_le_rpow_of_exponent_le hA₂ (by rw [le_div_iff₀ hδ]; linarith)
  set A : ℝ := max 2 (A₂ ^ (1 / δ))
  have h2A : 2 ≤ A := le_max_left _ _
  have hA₂A : A₂ ^ (1 / δ) ≤ A := le_max_right _ _
  refine ⟨A, δ, η, by linarith, hδ, hδ1, hη, ?_⟩
  intro μ hμ z ζ
  set d := dist z ζ with hddef
  set ρz := massRadius μ z
  set ρζ := massRadius μ ζ
  have hρz : 0 < ρz := hμ.massRadius_pos z
  have hρζ : 0 < ρζ := hμ.massRadius_pos ζ
  set t := qdist μ z ζ
  have ht : t = d / ρz := rfl
  have ht0 : 0 ≤ t := div_nonneg dist_nonneg hρz.le
  have hp1 : 1 ≤ (1 + t) ^ (1 - δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hp2 : 1 ≤ (1 + t) ^ η := Real.one_le_rpow (by linarith) hη.le
  constructor
  · rcases le_or_gt ρz d with hd | hd
    · have h1 := hcore μ hμ ζ z (by rw [dist_comm]; exact hd)
      rw [dist_comm ζ z, ← hddef, ← ht] at h1
      calc ρζ ≤ A₂ * ρz * t ^ (1 - δ) := h1
        _ ≤ A * ρz * (1 + t) ^ (1 - δ) := by
            gcongr
            · linarith
            · linarith
    · have h1 : ρζ ≤ ρz + d := by
        have := massRadius_le_add_dist μ ζ z
        rwa [dist_comm] at this
      calc ρζ ≤ 2 * ρz := by linarith
        _ = 2 * ρz * 1 := (mul_one _).symm
        _ ≤ A * ρz * (1 + t) ^ (1 - δ) := by gcongr
  · rcases le_or_gt ρζ d with hd | hd
    · have h1 := hcore μ hμ z ζ hd
      -- `q := ρ(z)/ρ(ζ)`, `d/ρ(ζ) = t q`
      set q := ρz / ρζ with hq
      have hq0 : 0 < q := div_pos hρz hρζ
      have hdq : d / ρζ = t * q := by rw [ht, hq]; field_simp
      have h2 : q ≤ A₂ * (t * q) ^ (1 - δ) := by
        rw [hq, div_le_iff₀ hρζ, ← hdq]
        linarith
      rw [Real.mul_rpow ht0 hq0.le] at h2
      have h3 : q ^ δ ≤ A₂ * t ^ (1 - δ) := by
        have hsplit : q = q ^ δ * q ^ (1 - δ) := by
          rw [← Real.rpow_add hq0, add_sub_cancel, Real.rpow_one]
        have hqpos : 0 < q ^ (1 - δ) := Real.rpow_pos_of_pos hq0 _
        have : q ^ δ * q ^ (1 - δ) ≤ A₂ * t ^ (1 - δ) * q ^ (1 - δ) := by
          rw [← hsplit]
          linarith
        exact le_of_mul_le_mul_right this hqpos
      have h4 : q ≤ A₂ ^ (1 / δ) * t ^ η := by
        calc q = (q ^ δ) ^ (1 / δ) := by
              rw [← Real.rpow_mul hq0.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
          _ ≤ (A₂ * t ^ (1 - δ)) ^ (1 / δ) :=
              Real.rpow_le_rpow (by positivity) h3 (by positivity)
          _ = A₂ ^ (1 / δ) * t ^ η := by
              rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul ht0, hηdef,
                mul_one_div]
      have h5 : q ≤ A * (1 + t) ^ η := by
        calc q ≤ A₂ ^ (1 / δ) * t ^ η := h4
          _ ≤ A * (1 + t) ^ η := by
              gcongr
              linarith
      rw [hq, div_le_iff₀ hρζ] at h5
      linarith
    · have h1 : ρz ≤ ρζ + d := massRadius_le_add_dist μ z ζ
      calc ρz ≤ 2 * ρζ := by linarith
        _ = 2 * ρζ * 1 := (mul_one _).symm
        _ ≤ A * ρζ * (1 + t) ^ η := by gcongr

/-- **Corollary 3** (p. 869): for every `r ≥ 1` there are `A, γ` with
`r^{-γ}/A ≤ ρ(z)/ρ(ζ) ≤ A r^γ` whenever `ζ ∈ D^r(z)`.  We state it with an explicit power of `r`
and constants depending only on `Cd` (one `γ` for all `r`). -/
theorem corollary3 (Cd : ℝ≥0) :
    ∃ A γ : ℝ, 1 ≤ A ∧ 0 < γ ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (z ζ : ℂ) (r : ℝ), 1 ≤ r → dist z ζ ≤ r * massRadius μ z →
        A⁻¹ * r ^ (-γ) ≤ massRadius μ z / massRadius μ ζ ∧
          massRadius μ z / massRadius μ ζ ≤ A * r ^ γ := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, hη, hcomp⟩ := massRadius_comparison Cd
  set γ : ℝ := max η (1 - δ)
  have hγ : 0 < γ := hη.trans_le (le_max_left _ _)
  have h2γ : 1 ≤ (2 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ.le
  refine ⟨A * 2 ^ γ, γ, one_le_mul_of_one_le_of_one_le hA h2γ, hγ, ?_⟩
  intro μ hμ z ζ r hr hzζ
  have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
  have hρζ : 0 < massRadius μ ζ := hμ.massRadius_pos ζ
  have ht0 : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρz.le
  have htr : qdist μ z ζ ≤ r := by
    rw [qdist, div_le_iff₀ hρz]
    exact hzζ
  have h1t : 1 + qdist μ z ζ ≤ 2 * r := by linarith
  have h2r : (2 * r) ^ γ = 2 ^ γ * r ^ γ := Real.mul_rpow (by norm_num) (by linarith)
  obtain ⟨hc1, hc2⟩ := hcomp μ hμ z ζ
  have hb1 : (1 + qdist μ z ζ) ^ (1 - δ) ≤ (2 * r) ^ γ :=
    calc (1 + qdist μ z ζ) ^ (1 - δ) ≤ (2 * r) ^ (1 - δ) :=
          Real.rpow_le_rpow (by linarith) h1t (by linarith)
      _ ≤ (2 * r) ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hb2 : (1 + qdist μ z ζ) ^ η ≤ (2 * r) ^ γ :=
    calc (1 + qdist μ z ζ) ^ η ≤ (2 * r) ^ η := Real.rpow_le_rpow (by linarith) h1t hη.le
      _ ≤ (2 * r) ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  constructor
  · -- `ρ(ζ) ≤ A 2^γ r^γ ρ(z)`
    have h1 : massRadius μ ζ ≤ A * 2 ^ γ * r ^ γ * massRadius μ z := by
      calc massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) := hc1
        _ ≤ A * massRadius μ z * (2 * r) ^ γ := by gcongr
        _ = A * 2 ^ γ * r ^ γ * massRadius μ z := by rw [h2r]; ring
    rw [le_div_iff₀ hρζ, Real.rpow_neg (by linarith)]
    calc (A * 2 ^ γ)⁻¹ * (r ^ γ)⁻¹ * massRadius μ ζ
        ≤ (A * 2 ^ γ)⁻¹ * (r ^ γ)⁻¹ * (A * 2 ^ γ * r ^ γ * massRadius μ z) := by gcongr
      _ = massRadius μ z := by field_simp
  · rw [div_le_iff₀ hρζ]
    calc massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := hc2
      _ ≤ A * massRadius μ ζ * (2 * r) ^ γ := by gcongr
      _ = A * 2 ^ γ * r ^ γ * massRadius μ ζ := by rw [h2r]; ring

/-- **Quasi-triangle inequality for `qdist`** (the substitute for the triangle inequality of
`d_φ`): `1 + |z-ζ|/ρ(z) ≤ A (1 + |z-w|/ρ(z)) (1 + |w-ζ|/ρ(w))`, with `A` depending only on `Cd`
(from `massRadius_comparison`: `ρ(w)/ρ(z) ≤ A (1 + |z-w|/ρ(z))`). -/
theorem qdist_triangle (Cd : ℝ≥0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z w ζ : ℂ,
      1 + qdist μ z ζ ≤ A * (1 + qdist μ z w) * (1 + qdist μ w ζ) := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, -, hcomp⟩ := massRadius_comparison Cd
  refine ⟨A, hA, fun μ hμ z w ζ ↦ ?_⟩
  have hρz : 0 < massRadius μ z := hμ.massRadius_pos z
  have hρw : 0 < massRadius μ w := hμ.massRadius_pos w
  set a := qdist μ z w with ha
  set b := qdist μ w ζ with hb
  have ha0 : 0 ≤ a := div_nonneg dist_nonneg hρz.le
  have hb0 : 0 ≤ b := div_nonneg dist_nonneg hρw.le
  -- `ρ(w) ≤ A ρ(z) (1 + a)`
  have hw : massRadius μ w ≤ A * massRadius μ z * (1 + a) := by
    calc massRadius μ w ≤ A * massRadius μ z * (1 + a) ^ (1 - δ) := (hcomp μ hμ z w).1
      _ ≤ A * massRadius μ z * (1 + a) ^ (1 : ℝ) := by
          gcongr
          · linarith
          · linarith
      _ = A * massRadius μ z * (1 + a) := by rw [Real.rpow_one]
  have hza : dist z w = a * massRadius μ z := by rw [ha, qdist]; field_simp
  have hwb : dist w ζ = b * massRadius μ w := by rw [hb, qdist]; field_simp
  have hdist : dist z ζ ≤ (a + b * (A * (1 + a))) * massRadius μ z := by
    calc dist z ζ ≤ dist z w + dist w ζ := dist_triangle z w ζ
      _ = a * massRadius μ z + b * massRadius μ w := by rw [hza, hwb]
      _ ≤ a * massRadius μ z + b * (A * massRadius μ z * (1 + a)) := by gcongr
      _ = (a + b * (A * (1 + a))) * massRadius μ z := by ring
  have hq : qdist μ z ζ ≤ a + b * (A * (1 + a)) := by
    rw [qdist, div_le_iff₀ hρz]
    exact hdist
  have hA1a : 1 + a ≤ A * (1 + a) := le_mul_of_one_le_left (by linarith) hA
  nlinarith

/-- **Remark 1, (5)** (p. 868) as printed: `C₀⁻¹ |z|^{-η} ≤ ρ(z) ≤ C₀ |z|^β` for `|z| > 1`, with
`β < 1` (here the constants depend on `μ`, through `ρ(0)`). -/
theorem remark1_five {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    ∃ C₀ η β : ℝ, 0 < C₀ ∧ 0 < η ∧ 0 < β ∧ β < 1 ∧ ∀ z : ℂ, 1 < ‖z‖ →
      C₀⁻¹ * ‖z‖ ^ (-η) ≤ massRadius μ z ∧ massRadius μ z ≤ C₀ * ‖z‖ ^ β := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, hη, hcomp⟩ := massRadius_comparison Cd
  set ρ0 := massRadius μ 0
  have hρ0 : 0 < ρ0 := h.massRadius_pos 0
  set B : ℝ := 1 + 1 / ρ0 with hB
  have hB1 : 1 ≤ B := by
    have : 0 < 1 / ρ0 := by positivity
    linarith
  set C₀ : ℝ := max (A * ρ0 * B ^ (1 - δ)) (A * B ^ η / ρ0)
  have hC₀pos : 0 < C₀ := lt_max_of_lt_left (by positivity)
  refine ⟨C₀, η, 1 - δ, hC₀pos, hη, by linarith, by linarith, fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have ht : qdist μ 0 z = ‖z‖ / ρ0 := by rw [qdist, dist_zero_left]
  have h1t : 1 + qdist μ 0 z ≤ B * ‖z‖ := by
    rw [ht, hB, add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  have ht0 : 0 ≤ qdist μ 0 z := by rw [ht]; positivity
  obtain ⟨hc1, hc2⟩ := hcomp μ h 0 z
  have hBz : (B * ‖z‖) ^ η = B ^ η * ‖z‖ ^ η := Real.mul_rpow (by linarith) hz0.le
  constructor
  · -- `ρ(0) ≤ A ρ(z) B^η |z|^η`
    have h1 : ρ0 ≤ A * massRadius μ z * (B ^ η * ‖z‖ ^ η) := by
      calc ρ0 ≤ A * massRadius μ z * (1 + qdist μ 0 z) ^ η := hc2
        _ ≤ A * massRadius μ z * (B * ‖z‖) ^ η :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h1t hη.le)
              (mul_nonneg (by linarith) (massRadius_nonneg μ z))
        _ = _ := by rw [hBz]
    have hC₀ge : A * B ^ η / ρ0 ≤ C₀ := le_max_right _ _
    rw [Real.rpow_neg hz0.le]
    calc C₀⁻¹ * (‖z‖ ^ η)⁻¹ ≤ (A * B ^ η / ρ0)⁻¹ * (‖z‖ ^ η)⁻¹ := by
          gcongr
      _ = ρ0 / (A * B ^ η * ‖z‖ ^ η) := by field_simp
      _ ≤ massRadius μ z := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  · calc massRadius μ z ≤ A * ρ0 * (1 + qdist μ 0 z) ^ (1 - δ) := hc1
      _ ≤ A * ρ0 * (B * ‖z‖) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h1t (by linarith))
            (mul_nonneg (by linarith) hρ0.le)
      _ = A * ρ0 * B ^ (1 - δ) * ‖z‖ ^ (1 - δ) := by
          rw [Real.mul_rpow (by linarith) hz0.le]
          ring
      _ ≤ C₀ * ‖z‖ ^ (1 - δ) := by
          gcongr
          exact le_max_left _ _

/-- Scaling: for `c ≥ 1`, `ρ_{cμ} ≤ ρ_μ ≤ A(c) ρ_{cμ}`, and for `0 < c ≤ 1`,
`ρ_μ ≤ ρ_{cμ} ≤ A(c) ρ_μ` (the weights `(1 ± ε)φ`). -/
theorem massRadius_smul_comparison (Cd : ℝ≥0) (c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      A⁻¹ * massRadius μ z ≤ massRadius (ENNReal.ofReal c • μ) z ∧
        massRadius (ENNReal.ofReal c • μ) z ≤ A * massRadius μ z := by
  obtain ⟨Al, δ, hAl, hδ, hlow⟩ := rpow_le_measure_ball_real Cd
  set M : ℝ := max c c⁻¹
  have hM1 : 1 ≤ M := by
    rcases le_or_gt 1 c with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hc).2 h1.le).trans (le_max_right _ _)
  set K : ℝ := (Al * M) ^ (1 / δ) with hK
  have hAlM : 1 ≤ Al * M := one_le_mul_of_one_le_of_one_le hAl hM1
  have hK1 : 1 ≤ K := Real.one_le_rpow hAlM (by positivity)
  have hKδ : K ^ δ = Al * M := by
    rw [hK, ← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one]
  -- generic step: if `λ(D(z, r)) ≥ m` and `Al ≤ K^δ m` then `ρ_λ(z) ≤ K r`
  have key : ∀ ν : Measure ℂ, IsDoublingMeasure ν Cd → ∀ (z : ℂ) (r m : ℝ), 0 < r →
      m ≤ (ν (ball z r)).toReal → Al ≤ K ^ δ * m → massRadius ν z ≤ K * r := by
    intro ν hν z r m hr hm hKm
    refine hν.massRadius_le_of_one_le_toReal z ?_
    have h1 := hlow ν hν z z r (K * r) hr (ball_subset_ball (le_mul_of_one_le_left hr.le hK1))
    rw [mul_div_assoc, div_self hr.ne', mul_one] at h1
    have h2 : Al ≤ Al * (ν (ball z (K * r))).toReal := by
      calc Al ≤ K ^ δ * m := hKm
        _ ≤ K ^ δ * (ν (ball z r)).toReal := by gcongr
        _ ≤ _ := h1
    by_contra hcon
    have : Al * (ν (ball z (K * r))).toReal < Al * 1 := by
      gcongr
      exact not_le.1 hcon
    linarith
  refine ⟨K, hK1, fun μ hμ z ↦ ?_⟩
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hν := hμ.smul hc0 ENNReal.ofReal_ne_top
  set ν := ENNReal.ofReal c • μ with hνdef
  have hνapp : ∀ s, (ν s).toReal = c * (μ s).toReal := fun s ↦ by
    rw [hνdef, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hρμ := hμ.massRadius_pos z
  have hρν := hν.massRadius_pos z
  constructor
  · -- `ρ_μ ≤ K ρ_ν`: `μ(D(z, ρ_ν)) = c⁻¹`
    have hm : c⁻¹ ≤ (μ (ball z (massRadius ν z))).toReal := by
      have := hν.toReal_measure_ball_massRadius z
      rw [hνapp] at this
      rw [inv_le_iff_one_le_mul₀' hc, this]
    have h1 := key μ hμ z (massRadius ν z) c⁻¹ hρν hm (by
      rw [hKδ, mul_assoc]
      have : 1 ≤ M * c⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hc]
        exact le_max_left _ _
      exact le_mul_of_one_le_right (by linarith) this)
    rw [inv_mul_le_iff₀ (by linarith)]
    exact h1
  · -- `ρ_ν ≤ K ρ_μ`: `ν(D(z, ρ_μ)) = c`
    have hm : c ≤ (ν (ball z (massRadius μ z))).toReal := by
      rw [hνapp, hμ.toReal_measure_ball_massRadius, mul_one]
    exact key ν hν z (massRadius μ z) c hρμ hm (by
      rw [hKδ, mul_assoc]
      have : 1 ≤ M * c := by
        calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
          _ ≤ M * c := by gcongr; exact le_max_right _ _
      exact le_mul_of_one_le_right (by linarith) this)

end MMO
