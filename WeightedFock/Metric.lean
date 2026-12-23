/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import MarcoMassanedaOrtega.Metric

/-!
# The distance `d_φ` (Lemma 2.6)

`phiDist μ` is a symmetric, continuous distance, and it satisfies the two estimates of Lemma 2.6 of
J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009), 890–910: `d_φ(z, ζ) ≃ |z - ζ| / ρ(z)` for `ζ` in a disc
`D^r(z)`, and powers of `|z - ζ| / ρ(z)` bound `d_φ` from both sides outside it.  The upper
exponent `2 - δ` printed in Lemma 2.6 is false; the correct one is `1/δ`.

The estimates are known for the infimum over polygonal paths, `MMO.rhoDist`, so the main step is
that the infimum over piecewise `C¹` curves is the same number (`phiDist_eq_rhoDist`):

* a segment is a `C¹` curve, and curves can be concatenated, so `d_φ` is at most the length of
  every polygonal path;
* a function which is `1`-Lipschitz for the lengths of segments is `1`-Lipschitz for the lengths of
  piecewise `C¹` curves (`sub_le_curveLength`): first on a `C¹` piece, by comparing derivatives,
  then by induction on the finite set of breakpoints.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- Every curve has nonnegative length. -/
private theorem curveLength_nonneg (μ : Measure ℂ) (γ : ℝ → ℂ) : 0 ≤ curveLength μ γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    div_nonneg (norm_nonneg _) (massRadius_nonneg _ _)

/-- `d_φ ≥ 0`. -/
theorem phiDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ phiDist μ z ζ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, -, -, -, rfl⟩
  exact curveLength_nonneg μ γ

/-- The mean of `ρ⁻¹` on the segment `[p, q]` depends continuously on `(p, q)`. -/
private theorem continuous_meanInvRadius {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) :
    Continuous fun p : ℂ × ℂ ↦
      ∫ t in (0 : ℝ)..1, (massRadius μ (p.1 + (t : ℂ) * (p.2 - p.1)))⁻¹ := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((continuous_massRadius μ).comp (by fun_prop)).inv₀
    fun _ ↦ (h.massRadius_pos _).ne'

/-- `segLength μ p q` depends continuously on `(p, q)`. -/
private theorem continuous_segLength {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    Continuous fun p : ℂ × ℂ ↦ segLength μ p.1 p.2 :=
  (continuous_snd.sub continuous_fst).norm.mul (continuous_meanInvRadius h)

/-- A function which is `1`-Lipschitz for the lengths of segments is continuous. -/
private theorem continuous_of_sub_le_segLength {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) {F : ℂ → ℝ} (hF : ∀ a b, F b - F a ≤ segLength μ a b) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have h1 : Tendsto (fun b ↦ segLength μ a b) (𝓝 a) (𝓝 0) := by
    have := ((continuous_segLength h).comp (Continuous.prodMk_right a)).tendsto a
    simpa [Function.comp_def, segLength] using this
  have h2 : Tendsto (fun b ↦ segLength μ b a) (𝓝 a) (𝓝 0) := by
    have := ((continuous_segLength h).comp (Continuous.prodMk_left a)).tendsto a
    simpa [Function.comp_def, segLength] using this
  have h3 : Tendsto (fun b ↦ F b - F a) (𝓝 a) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h2.neg) h1 (fun b ↦ ?_)
      (fun b ↦ hF a b)
    have := hF b a
    change -segLength μ b a ≤ F b - F a
    linarith
  simpa [ContinuousAt] using h3.add_const (F a)

/-- The estimate of `sub_le_curveLength` on an interval on which the curve is `C¹`. -/
private theorem sub_le_integral_of_contDiffOn {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) {F : ℂ → ℝ} (hF : ∀ a b, F b - F a ≤ segLength μ a b)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    IntervalIntegrable (fun t ↦ ‖deriv γ t‖ / massRadius μ (γ t)) volume a b ∧
      F (γ b) - F (γ a) ≤ ∫ t in a..b, ‖deriv γ t‖ / massRadius μ (γ t) := by
  set v : ℝ → ℝ := fun t ↦ ‖derivWithin γ (Icc a b) t‖ / massRadius μ (γ t) with hv
  have hvc : ContinuousOn v (Icc a b) :=
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.div
      ((continuous_massRadius μ).comp_continuousOn hγ.continuousOn)
      fun _ _ ↦ (h.massRadius_pos _).ne'
  set w : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict v) with hw
  have hwc : Continuous w := hvc.domRestrict.Icc_extend'
  have hwv : ∀ t ∈ Icc a b, w t = v t := fun t ht ↦ by
    rw [hw, IccExtend_of_mem _ _ ht, domRestrict_apply]
  have hae : ∀ᵐ t, t ∈ uIoc a b → w t = ‖deriv γ t‖ / massRadius μ (γ t) := by
    filter_upwards [Measure.ae_ne volume b] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    have ht' : t < b := lt_of_le_of_ne ht.2 htb
    rw [hwv t (Ioc_subset_Icc_self ht), hv]
    simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht')]
  refine ⟨(hwc.intervalIntegrable a b).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae]
  set B : ℝ → ℝ := fun t ↦ F (γ a) + ∫ u in a..t, w u with hB
  have hBd : ∀ t, HasDerivAt B (w t) t := fun t ↦
    (hwc.integral_hasStrictDerivAt a t).hasDerivAt.const_add _
  have key : F (γ b) ≤ B b := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := F ∘ γ) (B := B) (B' := w)
      ((continuous_of_sub_le_segLength h hF).comp_continuousOn hγ.continuousOn)
      (by simp [hB]) (fun t _ ↦ (hBd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hBd t).hasDerivWithinAt) (fun t ht r hr ↦ ?_) (right_mem_Icc.2 hab.le)
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hγd : HasDerivWithinAt γ (derivWithin γ (Icc a b) t) (Ioi t) t :=
      ((hγ.differentiableOn one_ne_zero t htI).hasDerivWithinAt).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT ht.2)
          fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2.le⟩)
    have hsl : Tendsto (slope γ t) (𝓝[>] t) (𝓝 (derivWithin γ (Icc a b) t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hγd
    have hJ : Tendsto (fun s ↦ ∫ x in (0 : ℝ)..1,
        (massRadius μ (γ t + (x : ℂ) * (γ s - γ t)))⁻¹) (𝓝[>] t)
        (𝓝 (massRadius μ (γ t))⁻¹) := by
      have := ((continuous_meanInvRadius h).comp (Continuous.prodMk_right (γ t))).tendsto (γ t)
      have h2 := this.comp hγd.continuousWithinAt.tendsto
      simpa [Function.comp_def] using h2
    have hlim := hsl.norm.mul hJ
    have hlt : ‖derivWithin γ (Icc a b) t‖ * (massRadius μ (γ t))⁻¹ < r := by
      rwa [hwv t htI, hv] at hr
    refine Eventually.frequently ?_
    filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with s hs hts
    refine lt_of_le_of_lt ?_ hs
    have hts' : 0 < s - t := sub_pos.2 hts
    rw [slope_def_field, slope_def_module, norm_smul, norm_inv, Real.norm_of_nonneg hts'.le,
      mul_assoc, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hF _ _) hts'.le
  simp only [hB] at key
  linarith

/-- The estimate of `sub_le_curveLength` on an interval on which the curve is `C¹` away from a
finite set of parameters. -/
private theorem sub_le_integral_of_finset {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) {F : ℂ → ℝ} (hF : ∀ a b, F b - F a ≤ segLength μ a b)
    {γ : ℝ → ℂ} (S : Finset ℝ) : ∀ a b : ℝ, a < b →
    (∀ c d : ℝ, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) (S : Set ℝ) →
      ContDiffOn ℝ 1 γ (Icc c d)) →
    IntervalIntegrable (fun t ↦ ‖deriv γ t‖ / massRadius μ (γ t)) volume a b ∧
      F (γ b) - F (γ a) ≤ ∫ t in a..b, ‖deriv γ t‖ / massRadius μ (γ t) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hγ
    exact sub_le_integral_of_contDiffOn h hF hab (hγ a b le_rfl hab le_rfl (by simp))
  | insert s S _ ih =>
    intro a b hab hγ
    have hsub : ∀ a' b' : ℝ, a ≤ a' → b' ≤ b → s ∉ Ioo a' b' →
        ∀ c d : ℝ, a' ≤ c → c < d → d ≤ b' → Disjoint (Ioo c d) (S : Set ℝ) →
          ContDiffOn ℝ 1 γ (Icc c d) := by
      intro a' b' ha hb hs c d hac hcd hdb hd
      refine hγ c d (ha.trans hac) hcd (hdb.trans hb) ?_
      rw [Finset.coe_insert, disjoint_insert_right]
      exact ⟨fun hs' ↦ hs ⟨hac.trans_lt hs'.1, hs'.2.trans_le hdb⟩, hd⟩
    by_cases hs : s ∈ Ioo a b
    · obtain ⟨i1, l1⟩ := ih a s hs.1 (hsub a s le_rfl hs.2.le fun h' ↦ lt_irrefl _ h'.2)
      obtain ⟨i2, l2⟩ := ih s b hs.2 (hsub s b hs.1.le le_rfl fun h' ↦ lt_irrefl _ h'.1)
      refine ⟨i1.trans i2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      linarith
    · exact ih a b hab (hsub a b le_rfl le_rfl hs)

/-- A function which is `1`-Lipschitz for the lengths of segments is `1`-Lipschitz for the lengths
of piecewise `C¹` curves. -/
theorem sub_le_curveLength {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {F : ℂ → ℝ}
    (hF : ∀ a b, F b - F a ≤ segLength μ a b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1 γ) :
    F (γ 1) - F (γ 0) ≤ curveLength μ γ := by
  obtain ⟨S, hS⟩ := hγ.exists_finset
  exact (sub_le_integral_of_finset h hF S 0 1 one_pos hS).2

/-- The concatenation of two curves parametrised by `[0, 1]`. -/
private def concatCurve (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

private theorem concatCurve_right {γ₁ γ₂ : ℝ → ℂ} (h : γ₁ 1 = γ₂ 0) {t : ℝ} (ht : 1 / 2 ≤ t) :
    concatCurve γ₁ γ₂ t = γ₂ (2 * t - 1) := by
  rcases ht.eq_or_lt with rfl | h'
  · simp [concatCurve, h]
  · exact ite_eq_right (not_le.2 h')

private theorem isPiecewiseC1_concatCurve {γ₁ γ₂ : ℝ → ℂ} (h₁ : IsPiecewiseC1 γ₁)
    (h₂ : IsPiecewiseC1 γ₂) (h : γ₁ 1 = γ₂ 0) : IsPiecewiseC1 (concatCurve γ₁ γ₂) := by
  obtain ⟨c₁, S₁, H₁⟩ := h₁
  obtain ⟨c₂, S₂, H₂⟩ := h₂
  have e1 : EqOn (concatCurve γ₁ γ₂) (fun t ↦ γ₁ (2 * t)) (Icc 0 (1 / 2)) := fun t ht ↦ by
    simp only [concatCurve, ite_eq_left ht.2]
  have e2 : EqOn (concatCurve γ₁ γ₂) (fun t ↦ γ₂ (2 * t - 1)) (Icc (1 / 2) 1) := fun t ht ↦
    concatCurve_right h ht.1
  constructor
  · rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (c₁.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr e1
    · exact (c₂.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr e2
  · refine ⟨insert (1 / 2) (S₁.image (fun s ↦ s / 2) ∪ S₂.image (fun s ↦ (s + 1) / 2)),
      fun a b ha hab hb hd ↦ ?_⟩
    rw [Set.disjoint_right] at hd
    have hm : (1 / 2 : ℝ) ∉ Ioo a b := hd (by simp)
    rcases le_or_gt b (1 / 2) with hb' | hb'
    · refine ((H₁ (2 * a) (2 * b) (by linarith) (by linarith) (by linarith) ?_).comp
        (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht ↦ e1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.disjoint_right]
      intro s hs hs'
      refine hd (a := s / 2) ?_ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image]
      exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · have ha' : 1 / 2 ≤ a := by
        by_contra hc
        exact hm ⟨not_le.1 hc, hb'⟩
      refine ((H₂ (2 * a - 1) (2 * b - 1) (by linarith) (by linarith) (by linarith) ?_).comp
        (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht ↦ e2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.disjoint_right]
      intro s hs hs'
      refine hd (a := (s + 1) / 2) ?_ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image]
      exact Or.inr (Or.inr ⟨s, hs, rfl⟩)

private theorem curveLength_concatCurve_le (μ : Measure ℂ) (γ₁ γ₂ : ℝ → ℂ) :
    curveLength μ (concatCurve γ₁ γ₂) ≤ curveLength μ γ₁ + curveLength μ γ₂ := by
  set g := fun t ↦ ‖deriv (concatCurve γ₁ γ₂) t‖ / massRadius μ (concatCurve γ₁ γ₂ t)
  have i1 : ∫ t in (0 : ℝ)..(1 / 2), g t = curveLength μ γ₁ := by
    have : ∫ t in (0 : ℝ)..(1 / 2), g t =
        ∫ t in (0 : ℝ)..(1 / 2), 2 * (‖deriv γ₁ (2 * t)‖ / massRadius μ (γ₁ (2 * t))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with t hne ht
      rw [uIoc_of_le (by norm_num)] at ht
      have hlt : t < 1 / 2 := lt_of_le_of_ne ht.2 hne
      have he : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun t ↦ γ₁ (2 * t) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_left (le_of_lt hs)
      simp only [g]
      rw [he.deriv_eq, he.eq_of_nhds, deriv_comp_mul_left, norm_smul, Real.norm_ofNat,
        mul_div_assoc]
    rw [this, intervalIntegral.integral_const_mul,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
        (fun t ↦ ‖deriv γ₁ t‖ / massRadius μ (γ₁ t))]
    norm_num [curveLength]
  have i2 : ∫ t in (1 / 2 : ℝ)..1, g t = curveLength μ γ₂ := by
    have : ∫ t in (1 / 2 : ℝ)..1, g t =
        ∫ t in (1 / 2 : ℝ)..1, 2 * (‖deriv γ₂ (2 * t - 1)‖ / massRadius μ (γ₂ (2 * t - 1))) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      have he : concatCurve γ₁ γ₂ =ᶠ[𝓝 t] fun t ↦ γ₂ (2 * t - 1) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact ite_eq_right (not_le.2 hs)
      have hd : deriv (fun t ↦ γ₂ (2 * t - 1)) t = (2 : ℝ) • deriv γ₂ (2 * t - 1) := by
        rw [deriv_comp_mul_left (2 : ℝ) (fun x ↦ γ₂ (x - 1)) t, deriv_comp_sub_const]
      simp only [g]
      rw [he.deriv_eq, he.eq_of_nhds, hd, norm_smul, Real.norm_ofNat, mul_div_assoc]
    rw [this, intervalIntegral.integral_const_mul,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_sub
        (fun t ↦ ‖deriv γ₂ t‖ / massRadius μ (γ₂ t))]
    norm_num [curveLength]
  by_cases hi : IntervalIntegrable g volume 0 1
  · have s1 : IntervalIntegrable g volume 0 (1 / 2) := hi.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right (by norm_num))
    have s2 : IntervalIntegrable g volume (1 / 2) 1 := hi.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_left (by norm_num))
    have := intervalIntegral.integral_add_adjacent_intervals s1 s2
    rw [i1, i2] at this
    exact this.ge
  · have : curveLength μ (concatCurve γ₁ γ₂) = 0 := intervalIntegral.integral_undef hi
    rw [this]
    exact add_nonneg (curveLength_nonneg μ _) (curveLength_nonneg μ _)

/-- The segment from `z` to `ζ`. -/
private def segmentCurve (z ζ : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * (ζ - z)

private theorem isPiecewiseC1_segmentCurve (z ζ : ℂ) : IsPiecewiseC1 (segmentCurve z ζ) := by
  have hc : ContDiff ℝ 1 (segmentCurve z ζ) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact ⟨hc.continuous.continuousOn, ∅, fun _ _ _ _ _ _ ↦ hc.contDiffOn⟩

private theorem curveLength_segmentCurve (μ : Measure ℂ) (z ζ : ℂ) :
    curveLength μ (segmentCurve z ζ) = segLength μ z ζ := by
  have hd : ∀ t, deriv (segmentCurve z ζ) t = ζ - z := fun t ↦ by
    have h := (((hasDerivAt_id t).ofReal_comp).mul_const (ζ - z)).const_add z
    simp only [id, Complex.ofReal_one, one_mul] at h
    exact h.deriv
  rw [curveLength, segLength, ← intervalIntegral.integral_const_mul]
  simp only [hd, div_eq_mul_inv, segmentCurve]

/-- The set of lengths of which `phiDist` is the infimum. -/
private def lengthSet (μ : Measure ℂ) (z ζ : ℂ) : Set ℝ :=
  {l : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1 γ ∧ γ 0 = z ∧ γ 1 = ζ ∧ curveLength μ γ = l}

private theorem segLength_mem_lengthSet (μ : Measure ℂ) (z ζ : ℂ) :
    segLength μ z ζ ∈ lengthSet μ z ζ :=
  ⟨segmentCurve z ζ, isPiecewiseC1_segmentCurve z ζ, by simp [segmentCurve],
    by simp [segmentCurve], curveLength_segmentCurve μ z ζ⟩

private theorem phiDist_le_curveLength (μ : Measure ℂ) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1 γ)
    {z ζ : ℂ} (h0 : γ 0 = z) (h1 : γ 1 = ζ) : phiDist μ z ζ ≤ curveLength μ γ := by
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, h0, h1, rfl⟩
  rintro _ ⟨γ, -, -, -, rfl⟩
  exact curveLength_nonneg μ γ

private theorem phiDist_le_segLength (μ : Measure ℂ) (z ζ : ℂ) :
    phiDist μ z ζ ≤ segLength μ z ζ :=
  (phiDist_le_curveLength μ (isPiecewiseC1_segmentCurve z ζ) (by simp [segmentCurve])
    (by simp [segmentCurve])).trans_eq (curveLength_segmentCurve μ z ζ)

/-- The triangle inequality for `d_φ`, by concatenation of curves. -/
theorem phiDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) :
    phiDist μ z ζ ≤ phiDist μ z w + phiDist μ w ζ := by
  refine le_of_forall_pos_le_add fun e he ↦ ?_
  obtain ⟨_, ⟨γ₁, p1, a1, b1, rfl⟩, l1⟩ :=
    exists_lt_of_csInf_lt (s := lengthSet μ z w) ⟨_, segLength_mem_lengthSet μ z w⟩
      (show phiDist μ z w < phiDist μ z w + e / 2 by linarith)
  obtain ⟨_, ⟨γ₂, p2, a2, b2, rfl⟩, l2⟩ :=
    exists_lt_of_csInf_lt (s := lengthSet μ w ζ) ⟨_, segLength_mem_lengthSet μ w ζ⟩
      (show phiDist μ w ζ < phiDist μ w ζ + e / 2 by linarith)
  have h12 : γ₁ 1 = γ₂ 0 := b1.trans a2.symm
  have hle : phiDist μ z ζ ≤ curveLength μ (concatCurve γ₁ γ₂) := by
    refine phiDist_le_curveLength μ (isPiecewiseC1_concatCurve p1 p2 h12) ?_ ?_
    · simp [concatCurve, a1]
    · rw [concatCurve_right h12 (by norm_num)]
      norm_num [b2]
  linarith [curveLength_concatCurve_le μ γ₁ γ₂]

/-- The infimum over piecewise `C¹` curves is the infimum over polygonal paths. -/
theorem phiDist_eq_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (z ζ : ℂ) :
    phiDist μ z ζ = rhoDist μ z ζ := by
  apply le_antisymm
  · have key : ∀ (l : List ℂ) (a c : ℂ), phiDist μ a c ≤ polyLength μ (a :: (l ++ [c])) := by
      intro l
      induction l with
      | nil =>
        intro a c
        simpa [polyLength] using phiDist_le_segLength μ a c
      | cons b l ih =>
        intro a c
        have h1 := phiDist_triangle μ a b c
        have h2 := phiDist_le_segLength μ a b
        have h3 := ih b c
        simp only [List.cons_append, polyLength] at h3 ⊢
        linarith
    exact le_ciInf fun l ↦ key l z ζ
  · refine le_csInf ⟨_, segLength_mem_lengthSet μ z ζ⟩ ?_
    rintro _ ⟨γ, hγ, rfl, rfl, rfl⟩
    have hF : ∀ a b, rhoDist μ (γ 0) b - rhoDist μ (γ 0) a ≤ segLength μ a b := fun a b ↦ by
      have h1 := rhoDist_triangle μ (γ 0) a b
      have h2 := rhoDist_le_segLength μ a b
      linarith
    simpa [rhoDist_self] using sub_le_curveLength h hF hγ

private theorem isPiecewiseC1_reverse {γ : ℝ → ℂ} (h : IsPiecewiseC1 γ) :
    IsPiecewiseC1 fun t ↦ γ (1 - t) := by
  obtain ⟨hc, S, hS⟩ := h
  refine ⟨hc.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    S.image (fun s ↦ 1 - s), fun a b ha hab hb hd ↦ ?_⟩
  refine (hS (1 - b) (1 - a) (by linarith) (by linarith) (by linarith) ?_).comp
    (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [Set.disjoint_left] at hd ⊢
  intro x hx hxS
  exact hd (a := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (by simpa using hxS)

private theorem lengthSet_subset_swap (μ : Measure ℂ) (z ζ : ℂ) :
    lengthSet μ z ζ ⊆ lengthSet μ ζ z := by
  rintro _ ⟨γ, h, h0, h1, rfl⟩
  refine ⟨fun t ↦ γ (1 - t), isPiecewiseC1_reverse h, by simpa, by simpa, ?_⟩
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t ↦ ‖deriv γ t‖ / massRadius μ (γ t)) 1
  simp only [sub_self, sub_zero] at this
  rw [curveLength, curveLength, ← this]
  simp [deriv_comp_const_sub]

/-- `d_φ` is symmetric. -/
theorem phiDist_comm (μ : Measure ℂ) (z ζ : ℂ) :
    phiDist μ z ζ = phiDist μ ζ z := by
  change sInf (lengthSet μ z ζ) = sInf (lengthSet μ ζ z)
  rw [(lengthSet_subset_swap μ z ζ).antisymm (lengthSet_subset_swap μ ζ z)]

/-- `d_φ(z, z) = 0`. -/
theorem phiDist_self (μ : Measure ℂ) (z : ℂ) : phiDist μ z z = 0 := by
  refine le_antisymm ?_ (phiDist_nonneg μ z z)
  exact (phiDist_le_segLength μ z z).trans_eq (by simp [segLength])

/-- **Lemma 2.6**, first part: `d_φ(z, ζ) ≃ |z - ζ| / ρ(z)` for `ζ ∈ D^r(z)`. -/
theorem lemma2_6_near (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * (dist z ζ / massRadius μ z) ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) := by
  obtain ⟨C, hC, H⟩ := lemma4a Cd r
  refine ⟨C, hC, fun μ hμ z ζ hd ↦ ?_⟩
  rw [phiDist_eq_rhoDist hμ]
  exact H μ hμ z ζ hd

/-- **Lemma 2.6**, second part, with the correct upper exponent `1/δ`. -/
theorem lemma2_6_far (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * (dist z ζ / massRadius μ z) ^ δ ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) ^ (1 / δ) := by
  obtain ⟨δ, h0, h1, H⟩ := lemma4b Cd
  refine ⟨δ, h0, h1, fun r hr ↦ ?_⟩
  obtain ⟨C, hC, H'⟩ := H r hr
  refine ⟨C, hC, fun μ hμ z ζ hd ↦ ?_⟩
  rw [phiDist_eq_rhoDist hμ]
  exact H' μ hμ z ζ hd

/-- The two estimates of Lemma 2.6 in one global form. -/
theorem phiDist_global (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      (1 + qdist μ z ζ) ^ δ ≤ A * (1 + phiDist μ z ζ) ∧
        1 + phiDist μ z ζ ≤ A * (1 + qdist μ z ζ) ^ (1 / δ) := by
  obtain ⟨δ, h0, h1, H⟩ := lemma2_6_far Cd
  obtain ⟨C₂, hC₂, H2⟩ := H 1 one_pos
  obtain ⟨C₁, hC₁, H1⟩ := lemma2_6_near Cd 1
  refine ⟨2 + C₁ + 2 * C₂, δ, by linarith, h0, h1, fun μ hμ z ζ ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hq : 0 ≤ qdist μ z ζ := div_nonneg dist_nonneg hρ.le
  have hd := phiDist_nonneg μ z ζ
  have hone : 1 ≤ (1 + qdist μ z ζ) ^ (1 / δ) :=
    Real.one_le_rpow (by linarith) (by positivity)
  rcases le_or_gt (qdist μ z ζ) 1 with hc | hc
  · have hx := (H1 μ hμ z ζ (by rwa [one_mul, ← div_le_one hρ])).2
    change _ ≤ C₁ * qdist μ z ζ at hx
    constructor
    · have : (1 + qdist μ z ζ) ^ δ ≤ 2 :=
        (Real.rpow_le_self_of_one_le (by linarith) h1.le).trans (by linarith)
      nlinarith
    · nlinarith
  · have hx := H2 μ hμ z ζ (by rwa [one_mul, ← one_lt_div hρ])
    change C₂⁻¹ * qdist μ z ζ ^ δ ≤ _ ∧ _ ≤ C₂ * qdist μ z ζ ^ (1 / δ) at hx
    rw [inv_mul_le_iff₀ hC₂] at hx
    constructor
    · have a : (1 + qdist μ z ζ) ^ δ ≤ (2 * qdist μ z ζ) ^ δ := by
        gcongr
        linarith
      rw [Real.mul_rpow (by norm_num) hq] at a
      have b : (2 : ℝ) ^ δ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) h1.le
      have c := Real.rpow_nonneg hq δ
      nlinarith [mul_nonneg hC₂.le hd]
    · have a : qdist μ z ζ ^ (1 / δ) ≤ (1 + qdist μ z ζ) ^ (1 / δ) := by
        gcongr
        linarith
      nlinarith

/-- `d_φ` is jointly continuous. -/
theorem continuous_phiDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    Continuous fun p : ℂ × ℂ ↦ phiDist μ p.1 p.2 := by
  obtain ⟨C, -, H⟩ := lemma2_6_near Cd 1
  have h0 : ∀ a : ℂ, Tendsto (fun x ↦ phiDist μ a x) (𝓝 a) (𝓝 0) := by
    intro a
    have hρ := h.massRadius_pos a
    have hlim : Tendsto (fun x ↦ C * (dist a x / massRadius μ a)) (𝓝 a) (𝓝 0) := by
      have : Continuous fun x ↦ C * (dist a x / massRadius μ a) := by fun_prop
      simpa using this.tendsto a
    refine squeeze_zero' (Eventually.of_forall fun x ↦ phiDist_nonneg μ a x) ?_ hlim
    filter_upwards [closedBall_mem_nhds a hρ] with x hx
    exact (H μ h a x (by rwa [one_mul, dist_comm])).2
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have h1 : Tendsto (fun p : ℂ × ℂ ↦ phiDist μ p₀.1 p.1 + phiDist μ p₀.2 p.2) (𝓝 p₀) (𝓝 0) := by
    simpa using ((h0 p₀.1).comp (continuous_fst.tendsto p₀)).add
      ((h0 p₀.2).comp (continuous_snd.tendsto p₀))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) h1
  rw [Real.dist_eq, abs_sub_le_iff]
  have a1 := phiDist_triangle μ p.1 p₀.1 p.2
  have a2 := phiDist_triangle μ p₀.1 p₀.2 p.2
  have a3 := phiDist_triangle μ p₀.1 p.1 p₀.2
  have a4 := phiDist_triangle μ p.1 p.2 p₀.2
  have c1 := phiDist_comm μ p.1 p₀.1
  have c2 := phiDist_comm μ p.2 p₀.2
  constructor <;> linarith

end WeightedFock
