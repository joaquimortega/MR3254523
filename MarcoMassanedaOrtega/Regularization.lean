/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals
public import MarcoMassanedaOrtega.Regularization.Kernel
public import AnalysisToolkit.Weights.LocalPotentialLaplacian
public import AnalysisToolkit.Complex.LogPotential
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log
public import AnalysisToolkit.Complex.WeakLaplacian
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Regularisation of a doubling weight

Theorem 14 of Marco–Massaneda–Ortega-Cerdà (pp. 876–879).

**Construction (simplification of the paper's proof).**  Instead of discretising `μ` and smoothing
the point masses, we smooth `μ` itself at the scale of `ρ`: `ν = ∫ k_{s(ζ)}(· - ζ) dμ(ζ)`, where
`k_s = mollifierKernel s` is a smooth radial probability density supported in `D(0, s)` and
`s(ζ) ∈ (ρ(ζ)/4, ρ(ζ)/2]` is a *dyadic* value (`smoothingRadius`).  The potential of `k_s - δ₀`
is compactly supported (`mollifierPotential`), so `ψ = φ + V` with
`V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)` (`localPotential`) satisfies `Δψ = ν`, and `0 ≤ V ≤ C`.
Since `s` takes locally finitely many values, the density of `ν` is locally a finite sum of
convolutions of finite measures with smooth compactly supported kernels, hence `C^∞`; and `ψ` is
then `C^∞` by Weyl's lemma (`contDiff_of_isSubharmonicWeight`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Helpers -/

/-- Replaces `OC.hasCompactSupport_laplacian` of MR1949832. -/
private theorem hasCompactSupport_laplacian {f : ℂ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Laplacian.laplacian f) := by
  have e : Laplacian.laplacian f = fun z ↦ 4 * ddbar f z := by
    funext z
    exact laplacian_eq_four_mul_ddbar f z
  rw [e]
  exact (hasCompactSupport_ddbar hf).mul_left

/-- Replaces `OC.laplacian_eq_zero_of_notMem_tsupport` of MR1949832. -/
private theorem laplacian_eq_zero_of_notMem_tsupport {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) :
    Laplacian.laplacian f z = 0 := by
  have h : ddbar f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_ddbar_subset _ h)
  rw [laplacian_eq_four_mul_ddbar, h, mul_zero]

/-- From `OrtegaCerdaMultipliers/Potential/Local.lean` of MR1949832 (private in the toolkit). -/
private theorem lintegral_ofReal_mollifierKernel_le_one {r : ℝ} (hr : 0 < r) (ζ : ℂ) (S : Set ℂ) :
    ∫⁻ x in S, ENNReal.ofReal (mollifierKernel r (x - ζ)) ≤ 1 := by
  have hint : Integrable (fun x ↦ mollifierKernel r (x - ζ)) :=
    ((contDiff_mollifierKernel r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierKernel hr)).comp_sub_right ζ
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ mollifierKernel_nonneg hr _), integral_mollifierKernel_sub hr ζ,
    ENNReal.ofReal_one]

/-- The smoothing radius `s(ζ) = 2^{⌊log₂ ρ(ζ)⌋ - 1} ∈ (ρ(ζ)/4, ρ(ζ)/2]`.  It is dyadic, so it
takes only finitely many values on each bounded set. -/
def smoothingRadius (μ : Measure ℂ) (ζ : ℂ) : ℝ :=
  (2 : ℝ) ^ (⌊Real.logb 2 (massRadius μ ζ)⌋ - 1)

/-- The density `w(x) = ∫ k_{s(ζ)}(x - ζ) dμ(ζ)` of the regularised Laplacian. -/
def smoothedDens (μ : Measure ℂ) (x : ℂ) : ℝ :=
  (smoothedDensity μ (smoothingRadius μ) x).toReal

/-- The correction `V(z) = ∫ G_{s(ζ)}(z - ζ) dμ(ζ)`, with `ΔV = w dm - μ` and `0 ≤ V ≤ C`. -/
def smoothingPot (μ : Measure ℂ) (z : ℂ) : ℝ :=
  localPotential μ (smoothingRadius μ) z

variable {μ : Measure ℂ} {Cd : ℝ≥0}

/-- The dyadic index `⌊log₂ ρ(ζ)⌋`, so that `s(ζ) = 2^{index - 1}`. -/
def smoothingIndex (μ : Measure ℂ) (ζ : ℂ) : ℤ :=
  ⌊Real.logb 2 (massRadius μ ζ)⌋

/-- The piece `A_k = {ζ : ⌊log₂ ρ(ζ)⌋ = k}`, on which `s ≡ 2^{k-1}`. -/
def dyadicPiece (μ : Measure ℂ) (k : ℤ) : Set ℂ :=
  smoothingIndex μ ⁻¹' {k}

theorem smoothingRadius_eq_of_mem {k : ℤ} {ζ : ℂ} (hζ : ζ ∈ dyadicPiece μ k) :
    smoothingRadius μ ζ = (2 : ℝ) ^ (k - 1) := by
  have h : smoothingIndex μ ζ = k := hζ
  unfold smoothingRadius
  rw [← h]
  rfl

theorem smoothingRadius_pos (ζ : ℂ) : 0 < smoothingRadius μ ζ :=
  zpow_pos two_pos _

theorem smoothingRadius_bounds (hμ : IsDoublingMeasure μ Cd) (ζ : ℂ) :
    massRadius μ ζ / 4 < smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ ζ / 2 := by
  have hρ := hμ.massRadius_pos ζ
  set k := ⌊Real.logb 2 (massRadius μ ζ)⌋ with hk
  have h1 : (2 : ℝ) ^ (k : ℝ) ≤ massRadius μ ζ := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two hρ]
    exact Int.floor_le _
  have h2 : massRadius μ ζ < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    rw [← Real.logb_lt_iff_lt_rpow one_lt_two hρ]
    exact Int.lt_floor_add_one _
  have e : smoothingRadius μ ζ = (2 : ℝ) ^ (k : ℝ) / 2 := by
    unfold smoothingRadius
    rw [← hk, zpow_sub₀ two_ne_zero, zpow_one, Real.rpow_intCast]
  rw [Real.rpow_add_one two_ne_zero] at h2
  rw [e]
  constructor <;> linarith

theorem measurable_smoothingIndex (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingIndex μ) :=
  Int.measurable_floor.comp
    ((Real.measurable_log.div_const _).comp hμ.continuous_massRadius.measurable)

theorem measurable_smoothingRadius (hμ : IsDoublingMeasure μ Cd) :
    Measurable (smoothingRadius μ) :=
  (measurable_from_top (f := fun k : ℤ ↦ (2 : ℝ) ^ (k - 1))).comp
    (measurable_smoothingIndex hμ)

theorem measurableSet_dyadicPiece (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    MeasurableSet (dyadicPiece μ k) :=
  measurable_smoothingIndex hμ (measurableSet_singleton k)

theorem pairwiseDisjoint_dyadicPiece (μ : Measure ℂ) (T : Set ℤ) :
    T.Pairwise (Function.onFun Disjoint (dyadicPiece μ)) := fun _ _ _ _ hij ↦
  Disjoint.preimage _ (disjoint_singleton.2 hij)

/-- **Lemma A** (closed form): if `|x - ζ| ≤ s(ζ)` then `ρ(ζ) ≤ 2ρ(x)`, `2ρ(x) ≤ 3ρ(ζ)`,
`ρ(x) < 6 s(ζ)` and `s(ζ) ≤ ρ(x)`. -/
theorem smoothingRadius_local (hμ : IsDoublingMeasure μ Cd) {x ζ : ℂ}
    (h : dist x ζ ≤ smoothingRadius μ ζ) :
    massRadius μ ζ ≤ 2 * massRadius μ x ∧ 2 * massRadius μ x ≤ 3 * massRadius μ ζ ∧
      massRadius μ x < 6 * smoothingRadius μ ζ ∧ smoothingRadius μ ζ ≤ massRadius μ x := by
  have hL := hμ.lipschitzWith_massRadius.dist_le_mul x ζ
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
  obtain ⟨h1, h2⟩ := smoothingRadius_bounds hμ ζ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Finiteness of the relevant pieces**: on a bounded set only finitely many dyadic indices
occur among the `ζ` whose smoothing disc reaches it. -/
theorem exists_finset_smoothingIndex (hμ : IsDoublingMeasure μ Cd) (R : ℝ) :
    ∃ F : Finset ℤ, ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F := by
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨∅, fun x hx ↦ ?_⟩
    rw [mem_closedBall] at hx
    exact absurd (dist_nonneg.trans hx) (not_le.2 hR)
  obtain ⟨x₁, -, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    (nonempty_closedBall.2 hR) hμ.continuous_massRadius.continuousOn
  set m := massRadius μ x₁
  have hm : 0 < m := hμ.massRadius_pos x₁
  set M := massRadius μ 0 + R
  refine ⟨Finset.Icc ⌊Real.logb 2 (2 / 3 * m)⌋ ⌊Real.logb 2 (2 * M)⌋, fun x hx ζ hζ ↦ ?_⟩
  obtain ⟨h1, h2, -, -⟩ := smoothingRadius_local hμ hζ
  have hxm : m ≤ massRadius μ x := hmin hx
  have hxM : massRadius μ x ≤ M := by
    have hL := hμ.lipschitzWith_massRadius.dist_le_mul x 0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
    rw [mem_closedBall, dist_zero_right] at hx
    rw [dist_zero_right] at hL
    linarith [hL.2]
  rw [Finset.mem_Icc]
  constructor
  · exact Int.floor_le_floor (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith))
  · exact Int.floor_le_floor (Real.logb_le_logb_of_le one_lt_two (hμ.massRadius_pos ζ)
      (by linarith))

/-- Decomposition of a lintegral along the pieces. -/
theorem lintegral_eq_sum_dyadicPiece (hμ : IsDoublingMeasure μ Cd) {F : Finset ℤ}
    {f : ℂ → ℝ≥0∞} (hf : ∀ ζ, f ζ ≠ 0 → smoothingIndex μ ζ ∈ F) :
    ∫⁻ ζ, f ζ ∂μ = ∑ k ∈ F, ∫⁻ ζ in dyadicPiece μ k, f ζ ∂μ := by
  rw [← lintegral_biUnion_finset (pairwiseDisjoint_dyadicPiece μ _)
    (fun k _ ↦ measurableSet_dyadicPiece hμ k)]
  refine (setLIntegral_eq_of_support_subset fun ζ hζ ↦ ?_).symm
  exact mem_biUnion (hf ζ hζ) rfl

/-- Decomposition of a Bochner integral along the pieces. -/
theorem integral_eq_sum_dyadicPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : IsDoublingMeasure μ Cd) {F : Finset ℤ} {f : ℂ → E}
    (hf : ∀ ζ, f ζ ≠ 0 → smoothingIndex μ ζ ∈ F)
    (hint : ∀ k ∈ F, IntegrableOn f (dyadicPiece μ k) μ) :
    ∫ ζ, f ζ ∂μ = ∑ k ∈ F, ∫ ζ in dyadicPiece μ k, f ζ ∂μ := by
  rw [← integral_biUnion_finset F (fun k _ ↦ measurableSet_dyadicPiece hμ k)
    (pairwiseDisjoint_dyadicPiece μ _) hint]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_).symm
  by_contra hne
  exact hζ (mem_biUnion (hf ζ hne) rfl)

/-! ## The smoothed density -/

theorem smoothedDens_nonneg (x : ℂ) : 0 ≤ smoothedDens μ x := ENNReal.toReal_nonneg

theorem measurable_smoothedKernel (hμ : IsDoublingMeasure μ Cd) :
    Measurable (fun p : ℂ × ℂ ↦ mollifierKernel (smoothingRadius μ p.2) (p.1 - p.2)) := by
  have : Measurable (fun p : ℂ × ℂ ↦
      Function.uncurry mollifierKernel (smoothingRadius μ p.2, p.1 - p.2)) :=
    measurable_mollifierKernel.comp
      (((measurable_smoothingRadius hμ).comp measurable_snd).prodMk
        (measurable_fst.sub measurable_snd))
  exact this

/-- `W(x) ≤ 144/(π ρ(x)²)`; in particular `W(x) < ∞`. -/
theorem smoothedDensity_le (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    smoothedDensity μ (smoothingRadius μ) x ≤
      ENNReal.ofReal (144 / (Real.pi * massRadius μ x ^ 2)) := by
  have hρ := hμ.massRadius_pos x
  unfold smoothedDensity
  calc ∫⁻ ζ, ENNReal.ofReal (mollifierKernel (smoothingRadius μ ζ) (x - ζ)) ∂μ
      ≤ ∫⁻ ζ, (ball x (massRadius μ x)).indicator
          (fun _ ↦ ENNReal.ofReal (144 / (Real.pi * massRadius μ x ^ 2))) ζ ∂μ := by
        refine lintegral_mono fun ζ ↦ ?_
        have hs := smoothingRadius_pos (μ := μ) ζ
        by_cases hd : dist x ζ < smoothingRadius μ ζ
        · obtain ⟨-, -, h3, h4⟩ := smoothingRadius_local hμ hd.le
          rw [indicator_of_mem (by rw [mem_ball, dist_comm]; linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mollifierKernel_le_indicator hs _).trans ?_
          have hi : (ball (0 : ℂ) (smoothingRadius μ ζ)).indicator 1 (x - ζ) ≤ (1 : ℝ) := by
            by_cases hm : x - ζ ∈ ball (0 : ℂ) (smoothingRadius μ ζ)
            · rw [indicator_of_mem hm, Pi.one_apply]
            · rw [indicator_of_notMem hm]; exact zero_le_one
          have hπ := Real.pi_pos
          calc 4 / (Real.pi * smoothingRadius μ ζ ^ 2) *
                (ball (0 : ℂ) (smoothingRadius μ ζ)).indicator 1 (x - ζ)
              ≤ 4 / (Real.pi * smoothingRadius μ ζ ^ 2) * 1 := by gcongr
            _ ≤ 144 / (Real.pi * massRadius μ x ^ 2) := by
                rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
                have h36 : massRadius μ x ^ 2 ≤ 36 * smoothingRadius μ ζ ^ 2 := by nlinarith
                nlinarith [mul_le_mul_of_nonneg_left h36 hπ.le]
        · rw [mollifierKernel_eq_zero hs (by rw [← dist_eq_norm]; exact not_lt.1 hd),
            ENNReal.ofReal_zero]
          exact zero_le
    _ = ENNReal.ofReal (144 / (Real.pi * massRadius μ x ^ 2)) := by
        rw [lintegral_indicator_const measurableSet_ball, hμ.measure_ball_massRadius, mul_one]

theorem smoothedDensity_ne_top (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    smoothedDensity μ (smoothingRadius μ) x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (smoothedDensity_le hμ x)

theorem ofReal_smoothedDens (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    ENNReal.ofReal (smoothedDens μ x) = smoothedDensity μ (smoothingRadius μ) x :=
  ENNReal.ofReal_toReal (smoothedDensity_ne_top hμ x)

theorem densityMeasure_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    densityMeasure (smoothedDens μ) =
      volume.withDensity (smoothedDensity μ (smoothingRadius μ)) := by
  unfold densityMeasure
  simp_rw [ofReal_smoothedDens hμ]

/-- `∫ f d(w dm) = ∫ f w dm` for a measurable `w ≥ 0`. -/
theorem integral_densityMeasure {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (f : ℂ → ℝ) : ∫ z, f z ∂(densityMeasure w) = ∫ z, f z * w z := by
  have e : densityMeasure w = volume.withDensity (fun z ↦ ((w z).toNNReal : ℝ≥0∞)) := rfl
  rw [e, integral_withDensity_eq_integral_smul hw.real_toNNReal]
  congr 1
  funext z
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hw0 z), smul_eq_mul, mul_comm]

/-- The smooth piece `w_k(x) = ∫_{A_k} k_{2^{k-1}}(x - ζ) dμ(ζ)`. -/
def pieceDens (μ : Measure ℂ) (k : ℤ) (x : ℂ) : ℝ :=
  ∫ ζ, mollifierKernel ((2 : ℝ) ^ (k - 1)) (x - ζ) ∂(μ.restrict (dyadicPiece μ k))

theorem pieceDens_nonneg (k : ℤ) (x : ℂ) : 0 ≤ pieceDens μ k x :=
  integral_nonneg fun _ ↦ mollifierKernel_nonneg (zpow_pos two_pos _) _

theorem contDiff_pieceDens (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (pieceDens μ k) := by
  have := hμ.isLocallyFiniteMeasure
  exact contDiff_integral_comp_sub (contDiff_mollifierKernel _)
    (hasCompactSupport_mollifierKernel (zpow_pos two_pos _))

theorem integrable_bumpKernel_comp_sub (hμ : IsDoublingMeasure μ Cd) {t : ℝ} (ht : 0 < t)
    (A : Set ℂ) (x : ℂ) :
    Integrable (fun ζ ↦ mollifierKernel t (x - ζ)) (μ.restrict A) := by
  have := hμ.isLocallyFiniteMeasure
  exact ((contDiff_mollifierKernel t).continuous.comp
    (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    ((hasCompactSupport_mollifierKernel ht).comp_homeomorph (Homeomorph.subLeft x))

theorem eventually_mem_closedBall_norm_add_one (x₀ : ℂ) :
    ∀ᶠ x in 𝓝 x₀, x ∈ closedBall (0 : ℂ) (‖x₀‖ + 1) := by
  have hmem : x₀ ∈ ball (0 : ℂ) (‖x₀‖ + 1) := by
    rw [mem_ball, dist_zero_right]
    linarith
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hmem) ball_subset_closedBall

/-- Locally, `W = ∑_{k ∈ F} w_k`. -/
theorem smoothedDensity_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) R) :
    smoothedDensity μ (smoothingRadius μ) x = ∑ k ∈ F, ENNReal.ofReal (pieceDens μ k x) := by
  unfold smoothedDensity
  rw [lintegral_eq_sum_dyadicPiece hμ (F := F)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ht : (0 : ℝ) < 2 ^ (k - 1) := zpow_pos two_pos _
    rw [setLIntegral_congr_fun (measurableSet_dyadicPiece hμ k)
      (g := fun ζ ↦ ENNReal.ofReal (mollifierKernel ((2 : ℝ) ^ (k - 1)) (x - ζ)))
      (fun ζ hζ ↦ by simp only [smoothingRadius_eq_of_mem hζ]), pieceDens,
      ofReal_integral_eq_lintegral_ofReal (integrable_bumpKernel_comp_sub hμ ht _ x)
        (Eventually.of_forall fun _ ↦ mollifierKernel_nonneg ht _)]
  · intro ζ hζ
    refine hF x hx ζ ?_
    by_contra h
    apply hζ
    rw [mollifierKernel_eq_zero (smoothingRadius_pos ζ) (by rw [← dist_eq_norm]; exact (not_le.1
    h).le),
      ENNReal.ofReal_zero]

theorem smoothedDens_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) R) :
    smoothedDens μ x = ∑ k ∈ F, pieceDens μ k x := by
  rw [smoothedDens, smoothedDensity_eq_sum hμ hF hx,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pieceDens_nonneg k x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ pieceDens_nonneg k x)]

theorem smoothedDens_eventuallyEq_sum (hμ : IsDoublingMeasure μ Cd) (x₀ : ℂ) :
    ∃ F : Finset ℤ, smoothedDens μ =ᶠ[𝓝 x₀] fun x ↦ ∑ k ∈ F, pieceDens μ k x := by
  obtain ⟨F, hF⟩ := exists_finset_smoothingIndex hμ (‖x₀‖ + 1)
  exact ⟨F, (eventually_mem_closedBall_norm_add_one x₀).mono fun x hx ↦
    smoothedDens_eq_sum hμ hF hx⟩

theorem contDiff_smoothedDens (hμ : IsDoublingMeasure μ Cd) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨F, hev⟩ := smoothedDens_eventuallyEq_sum hμ x₀
  exact (ContDiff.sum fun k _ ↦ contDiff_pieceDens hμ k).contDiffAt.congr_of_eventuallyEq hev

/-- `‖D^j w(x)‖ ≤ M_j 6^{j+2} ρ(x)^{-j-2}` from `‖D^j k_t‖ ≤ M_j t^{-j-2}`. -/
theorem norm_iteratedFDeriv_smoothedDens_le (hμ : IsDoublingMeasure μ Cd) {j : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hk : ∀ t : ℝ, 0 < t → ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (mollifierKernel t) y‖ ≤ M / t ^ (j + 2)) (x : ℂ) :
    ‖iteratedFDeriv ℝ j (smoothedDens μ) x‖ ≤ M * 6 ^ (j + 2) / massRadius μ x ^ (j + 2) := by
  have := hμ.isLocallyFiniteMeasure
  have hρ := hμ.massRadius_pos x
  obtain ⟨F, hev⟩ := smoothedDens_eventuallyEq_sum hμ x
  set c := M * 6 ^ (j + 2) / massRadius μ x ^ (j + 2) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set B : ℂ → ℝ := (closedBall x (massRadius μ x)).indicator fun _ ↦ c with hBdef
  have hBint : Integrable B μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hμ.measure_closedBall_lt_top x _).ne)
  have hB0 : ∀ ζ, 0 ≤ B ζ := fun ζ ↦ indicator_nonneg (fun _ _ ↦ hc0) ζ
  have hpt : ∀ k : ℤ, ∀ ζ ∈ dyadicPiece μ k,
      ‖iteratedFDeriv ℝ j (mollifierKernel ((2 : ℝ) ^ (k - 1))) (x - ζ)‖ ≤ B ζ := by
    intro k ζ hζ
    rw [← smoothingRadius_eq_of_mem hζ]
    have hs := smoothingRadius_pos (μ := μ) ζ
    by_cases hd : dist x ζ ≤ smoothingRadius μ ζ
    · obtain ⟨-, -, h3, h4⟩ := smoothingRadius_local hμ hd
      rw [hBdef, indicator_of_mem (by rw [mem_closedBall, dist_comm]; linarith)]
      refine (hk _ hs _).trans ?_
      rw [hcdef, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : massRadius μ x ^ (j + 2) ≤ (6 * smoothingRadius μ ζ) ^ (j + 2) :=
        pow_le_pow_left₀ hρ.le h3.le _
      rw [mul_pow] at h5
      calc M * massRadius μ x ^ (j + 2) ≤ M * (6 ^ (j + 2) * smoothingRadius μ ζ ^ (j + 2)) := by
            gcongr
        _ = M * 6 ^ (j + 2) * smoothingRadius μ ζ ^ (j + 2) := by ring
    · rw [iteratedFDeriv_bumpKernel_eq_zero hs j (by rw [← dist_eq_norm]; exact not_le.1 hd),
        norm_zero]
      exact hB0 ζ
  calc ‖iteratedFDeriv ℝ j (smoothedDens μ) x‖
      = ‖∑ k ∈ F, iteratedFDeriv ℝ j (pieceDens μ k) x‖ := by
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds,
          iteratedFDeriv_sum (fun k _ ↦ (contDiff_pieceDens hμ k).of_le (by simp)),
          Finset.sum_apply]
    _ ≤ ∑ k ∈ F, ‖iteratedFDeriv ℝ j (pieceDens μ k) x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ F, ∫ ζ in dyadicPiece μ k, B ζ ∂μ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have ht : (0 : ℝ) < 2 ^ (k - 1) := zpow_pos two_pos _
        have e : pieceDens μ k = fun x ↦
            ∫ ζ, mollifierKernel ((2 : ℝ) ^ (k - 1)) (x - ζ) ∂(μ.restrict (dyadicPiece μ k)) := rfl
        rw [e]
        refine (norm_iteratedFDeriv_integral_comp_sub_le j (contDiff_mollifierKernel _)
          (hasCompactSupport_mollifierKernel ht) x).trans ?_
        refine setIntegral_mono_on ?_ hBint.integrableOn (measurableSet_dyadicPiece hμ k) (hpt k)
        exact (((contDiff_mollifierKernel _).continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport
          (((hasCompactSupport_mollifierKernel ht).iteratedFDeriv j).comp_homeomorph
            (Homeomorph.subLeft x)).norm
    _ = ∫ ζ in ⋃ k ∈ F, dyadicPiece μ k, B ζ ∂μ :=
        (integral_biUnion_finset F (fun k _ ↦ measurableSet_dyadicPiece hμ k)
          (pairwiseDisjoint_dyadicPiece μ _) (fun k _ ↦ hBint.integrableOn)).symm
    _ ≤ ∫ ζ, B ζ ∂μ := setIntegral_le_integral hBint (Eventually.of_forall hB0)
    _ = c := by
        rw [hBdef, integral_indicator_const _ measurableSet_closedBall, Measure.real,
          hμ.measure_closedBall_massRadius, ENNReal.toReal_one, one_smul]

/-- `W(x) ≥ (π ρ(x)²)⁻¹ μ(D(x, ρ(x)/10))`. -/
theorem smoothedDensity_ge (hμ : IsDoublingMeasure μ Cd) (x : ℂ) :
    ENNReal.ofReal (1 / (Real.pi * massRadius μ x ^ 2)) * μ (ball x (1 / 10 * massRadius μ x)) ≤
      smoothedDensity μ (smoothingRadius μ) x := by
  have hρ := hμ.massRadius_pos x
  unfold smoothedDensity
  rw [← lintegral_indicator_const measurableSet_ball]
  refine lintegral_mono fun ζ ↦ ?_
  by_cases hζ : ζ ∈ ball x (1 / 10 * massRadius μ x)
  · rw [indicator_of_mem hζ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_ball, dist_comm] at hζ
    have hL := hμ.lipschitzWith_massRadius.dist_le_mul x ζ
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
    obtain ⟨h1, h2⟩ := smoothingRadius_bounds hμ ζ
    have hs := smoothingRadius_pos (μ := μ) ζ
    have hin : x - ζ ∈ ball (0 : ℂ) (smoothingRadius μ ζ / 2) := by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      linarith
    refine le_trans ?_ (indicator_le_mollifierKernel hs (x - ζ))
    rw [indicator_of_mem hin, Pi.one_apply, mul_one]
    have hsρ : smoothingRadius μ ζ ≤ massRadius μ x := by linarith
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · rw [indicator_of_notMem hζ]
    exact zero_le

/-- `w ≃ ρ_μ⁻²`, with constants depending only on `Cd`. -/
theorem smoothedDens_bounds (Cd : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x ∧ smoothedDens μ x ≤ K / massRadius μ x ^ 2 := by
  obtain ⟨γ, A, -, -, hA, hball⟩ := measure_rhoBall_bounds Cd
  set c₀ := A⁻¹ * min ((1 / 10 : ℝ) ^ γ) ((1 / 10 : ℝ) ^ (1 / γ))
  set K := max 1 (max (144 / Real.pi) (Real.pi / c₀))
  refine ⟨K, le_max_left _ _, fun μ hμ x ↦ ?_⟩
  have hρ := hμ.massRadius_pos x
  have hW := smoothedDensity_ne_top hμ x
  constructor
  · have h1 : ENNReal.ofReal c₀ ≤ μ (ball x (1 / 10 * massRadius μ x)) :=
      (hball μ hμ x (1 / 10) (by norm_num)).1
    have h3 : ENNReal.ofReal (c₀ / (Real.pi * massRadius μ x ^ 2)) ≤
        smoothedDensity μ (smoothingRadius μ) x := by
      calc ENNReal.ofReal (c₀ / (Real.pi * massRadius μ x ^ 2))
          = ENNReal.ofReal (1 / (Real.pi * massRadius μ x ^ 2)) * ENNReal.ofReal c₀ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (1 / (Real.pi * massRadius μ x ^ 2)) *
            μ (ball x (1 / 10 * massRadius μ x)) := by gcongr
        _ ≤ _ := smoothedDensity_ge hμ x
    have h4 : c₀ / (Real.pi * massRadius μ x ^ 2) ≤ smoothedDens μ x :=
      (ENNReal.ofReal_le_iff_le_toReal hW).1 h3
    refine le_trans ?_ h4
    have hK : Real.pi / c₀ ≤ K := le_max_of_le_right (le_max_right _ _)
    have hKinv : K⁻¹ ≤ c₀ / Real.pi := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) hK
    calc K⁻¹ / massRadius μ x ^ 2 ≤ c₀ / Real.pi / massRadius μ x ^ 2 := by gcongr
      _ = c₀ / (Real.pi * massRadius μ x ^ 2) := by rw [div_div]
  · have h1 : smoothedDens μ x ≤ 144 / (Real.pi * massRadius μ x ^ 2) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (smoothedDensity_le hμ x)
    refine h1.trans ?_
    have hK : 144 / Real.pi ≤ K := le_max_of_le_right (le_max_left _ _)
    calc 144 / (Real.pi * massRadius μ x ^ 2) = 144 / Real.pi / massRadius μ x ^ 2 := by
          rw [div_div]
      _ ≤ K / massRadius μ x ^ 2 := by gcongr

/-- `|∇w| ≲ ρ_μ⁻³` and `|∇²w| ≲ ρ_μ⁻⁴`, with constants depending only on `Cd`. -/
theorem smoothedDens_deriv_bounds (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ x : ℂ,
      ‖fderiv ℝ (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 3 ∧
        ‖iteratedFDeriv ℝ 2 (smoothedDens μ) x‖ ≤ C / massRadius μ x ^ 4 := by
  obtain ⟨M₁, hM₁, h1⟩ := exists_norm_iteratedFDeriv_bumpKernel_le 1
  obtain ⟨M₂, hM₂, h2⟩ := exists_norm_iteratedFDeriv_bumpKernel_le 2
  refine ⟨216 * M₁ + 1296 * M₂ + 1, by positivity, fun μ hμ x ↦ ⟨?_, ?_⟩⟩
  · have hρ := hμ.massRadius_pos x
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_smoothedDens_le hμ hM₁ h1 x).trans ?_
    norm_num
    gcongr
    linarith
  · have hρ := hμ.massRadius_pos x
    refine (norm_iteratedFDeriv_smoothedDens_le hμ hM₂ h2 x).trans ?_
    norm_num
    gcongr
    linarith

/-- **Sandwich for discs**:
`μ{ζ : D(ζ, s(ζ)) ⊆ D(a, t)} ≤ ν(D(a, t)) ≤ μ{ζ : D(ζ, s(ζ)) ∩ D(a, t) ≠ ∅}`,
with the two sets written as (measurable) inequalities. -/
theorem smoothed_ball_sandwich (hμ : IsDoublingMeasure μ Cd) (a : ℂ) (t : ℝ) :
    μ {ζ | dist ζ a + smoothingRadius μ ζ ≤ t} ≤ densityMeasure (smoothedDens μ) (ball a t) ∧
      densityMeasure (smoothedDens μ) (ball a t) ≤ μ {ζ | dist ζ a < t + smoothingRadius μ ζ} := by
  have := hμ.sigmaFinite
  set g : ℂ → ℝ≥0∞ := fun ζ ↦
    ∫⁻ x in ball a t, ENNReal.ofReal (mollifierKernel (smoothingRadius μ ζ) (x - ζ)) with hgdef
  have hν : densityMeasure (smoothedDens μ) (ball a t) = ∫⁻ ζ, g ζ ∂μ := by
    rw [densityMeasure_smoothedDens hμ, withDensity_apply _ measurableSet_ball]
    unfold smoothedDensity
    exact lintegral_lintegral_swap
      ((ENNReal.measurable_ofReal.comp (measurable_smoothedKernel hμ)).aemeasurable)
  have hFm : MeasurableSet {ζ | dist ζ a + smoothingRadius μ ζ ≤ t} :=
    measurableSet_le ((measurable_id.dist measurable_const).add (measurable_smoothingRadius hμ))
      measurable_const
  have hGm : MeasurableSet {ζ | dist ζ a < t + smoothingRadius μ ζ} :=
    measurableSet_lt (measurable_id.dist measurable_const)
      (measurable_const.add (measurable_smoothingRadius hμ))
  rw [hν]
  constructor
  · rw [← lintegral_indicator_one hFm]
    refine lintegral_mono fun ζ ↦ ?_
    by_cases hζ : ζ ∈ {ζ | dist ζ a + smoothingRadius μ ζ ≤ t}
    · rw [indicator_of_mem hζ, Pi.one_apply]
      have hs := smoothingRadius_pos (μ := μ) ζ
      have hint : Integrable (fun x ↦ mollifierKernel (smoothingRadius μ ζ) (x - ζ)) :=
        ((contDiff_mollifierKernel _).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_mollifierKernel hs)).comp_sub_right ζ
      have hg1 : g ζ = 1 := by
        simp only [hgdef]
        rw [setLIntegral_eq_of_support_subset, ← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x ↦ mollifierKernel_nonneg hs _)]
        · rw [show (∫ x, mollifierKernel (smoothingRadius μ ζ) (x - ζ)) = 1 from
            integral_mollifierKernel_sub hs ζ, ENNReal.ofReal_one]
        · intro x hx
          rw [mem_ball]
          by_contra hxa
          apply hx
          have hd : smoothingRadius μ ζ ≤ ‖x - ζ‖ := by
            rw [← dist_eq_norm]
            have := dist_triangle x ζ a
            simp only [mem_ofPred_eq] at hζ
            linarith [not_lt.1 hxa]
          simp [mollifierKernel_eq_zero hs hd]
      rw [hg1]
    · rw [indicator_of_notMem hζ]
      exact zero_le
  · rw [← lintegral_indicator_one hGm]
    refine lintegral_mono fun ζ ↦ ?_
    have hs := smoothingRadius_pos (μ := μ) ζ
    by_cases hζ : ζ ∈ {ζ | dist ζ a < t + smoothingRadius μ ζ}
    · rw [indicator_of_mem hζ, Pi.one_apply]
      exact lintegral_ofReal_mollifierKernel_le_one hs ζ _
    · rw [indicator_of_notMem hζ]
      simp only [mem_ofPred_eq, not_lt] at hζ
      refine le_of_eq ?_
      simp only [hgdef]
      rw [← lintegral_zero (μ := volume.restrict (ball a t))]
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hd : smoothingRadius μ ζ ≤ ‖x - ζ‖ := by
        rw [← dist_eq_norm]
        rw [mem_ball] at hx
        have := dist_triangle ζ x a
        rw [dist_comm ζ x] at this
        linarith
      simp [mollifierKernel_eq_zero hs hd]

/-- `1 ≤ ν(D(z, 2ρ(z)))`. -/
theorem one_le_smoothed_ball (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    1 ≤ densityMeasure (smoothedDens μ) (ball z (2 * massRadius μ z)) := by
  refine le_trans ?_ (smoothed_ball_sandwich hμ z (2 * massRadius μ z)).1
  rw [← hμ.measure_ball_massRadius z]
  refine measure_mono fun ζ hζ ↦ ?_
  rw [mem_ball] at hζ
  simp only [mem_ofPred_eq]
  have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ z
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
  have h2 := (smoothingRadius_bounds hμ ζ).2
  linarith [hL.2]

theorem smoothed_ball_lt_top (hμ : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) :
    densityMeasure (smoothedDens μ) (ball z r) < ∞ := by
  refine (smoothed_ball_sandwich hμ z r).2.trans_lt ?_
  refine (measure_mono fun ζ hζ ↦ ?_).trans_lt (hμ.measure_ball_lt_top z (2 * r + massRadius μ z))
  simp only [mem_ofPred_eq] at hζ
  rw [mem_ball]
  have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ z
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
  have h2 := (smoothingRadius_bounds hμ ζ).2
  linarith [hL.2]

/-- Lower bound of `ν` on discs of radius `≤ ρ(a)` from the lower bound of the density. -/
theorem smoothed_ball_ge {K : ℝ} (hμ : IsDoublingMeasure μ Cd)
    (hK : ∀ x, K⁻¹ / massRadius μ x ^ 2 ≤ smoothedDens μ x) (hK0 : 0 < K) (a : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ massRadius μ a) :
    ENNReal.ofReal (K⁻¹ / (4 * massRadius μ a ^ 2) * (Real.pi * r ^ 2)) ≤
      densityMeasure (smoothedDens μ) (ball a r) := by
  have hρ := hμ.massRadius_pos a
  rw [ENNReal.ofReal_mul (by positivity), ← volume_ball_eq_ofReal a hr0, densityMeasure,
    withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [mem_ball] at hζ
  have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ a
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
  have hρζ := hμ.massRadius_pos ζ
  refine le_trans ?_ (hK ζ)
  have h4 : massRadius μ ζ ^ 2 ≤ 4 * massRadius μ a ^ 2 := by nlinarith [hL.2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4

/-- Upper bound of `ν` on discs of radius `≤ ρ(a)/2` from the upper bound of the density. -/
theorem smoothed_ball_le {K : ℝ} (hμ : IsDoublingMeasure μ Cd)
    (hK : ∀ x, smoothedDens μ x ≤ K / massRadius μ x ^ 2) (hK0 : 0 < K) (a : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ massRadius μ a / 2) :
    densityMeasure (smoothedDens μ) (ball a r) ≤
      ENNReal.ofReal (4 * K / massRadius μ a ^ 2 * (Real.pi * r ^ 2)) := by
  have hρ := hμ.massRadius_pos a
  rw [ENNReal.ofReal_mul (by positivity), ← volume_ball_eq_ofReal a hr0, densityMeasure,
    withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [mem_ball] at hζ
  have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ a
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
  have hρζ := hμ.massRadius_pos ζ
  refine (hK ζ).trans ?_
  have h4 : massRadius μ a ^ 2 ≤ 4 * massRadius μ ζ ^ 2 := by nlinarith [hL.1]
  calc K / massRadius μ ζ ^ 2 = 4 * K / (4 * massRadius μ ζ ^ 2) := by
        field_simp
    _ ≤ 4 * K / massRadius μ a ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4

/-- `ν = w dm` is doubling, with a constant depending only on `Cd`. -/
theorem isDoublingMeasure_smoothed (Cd : ℝ≥0) :
    ∃ Cd' : ℝ≥0, ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd' := by
  obtain ⟨K, hK1, hK⟩ := smoothedDens_bounds Cd
  have hK0 : 0 < K := by linarith
  refine ⟨Cd ^ 4 + Real.toNNReal (64 * K ^ 2) + Cd ^ 3 * Real.toNNReal (64 * K / Real.pi),
    fun μ hμ ↦ ⟨fun a t ht ↦ ?_, fun h0 ↦ ?_, smoothed_ball_lt_top hμ⟩⟩
  rotate_left
  · have h1 := one_le_smoothed_ball hμ 0
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at h1
    exact absurd h1 (by norm_num)
  set ν := densityMeasure (smoothedDens μ)
  set Cd' : ℝ≥0 := Cd ^ 4 + Real.toNNReal (64 * K ^ 2) + Cd ^ 3 * Real.toNNReal (64 * K / Real.pi)
  have hρ := hμ.massRadius_pos a
  set ρ := massRadius μ a with hρdef
  -- the two inclusions of the sandwich
  have hG : ∀ r : ℝ, ν (ball a r) ≤ μ (ball a (2 * r + ρ)) := fun r ↦ by
    refine (smoothed_ball_sandwich hμ a r).2.trans (measure_mono fun ζ hζ ↦ ?_)
    simp only [mem_ofPred_eq] at hζ
    rw [mem_ball]
    have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ a
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
    have h2 := (smoothingRadius_bounds hμ ζ).2
    linarith [hL.2]
  rcases le_or_gt ρ t with hlarge | hsmall
  · -- large scale
    have hF : μ (ball a (t / 3)) ≤ ν (ball a t) := by
      refine le_trans (measure_mono fun ζ hζ ↦ ?_) (smoothed_ball_sandwich hμ a t).1
      rw [mem_ball] at hζ
      simp only [mem_ofPred_eq]
      have hL := hμ.lipschitzWith_massRadius.dist_le_mul ζ a
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hL
      have h2 := (smoothingRadius_bounds hμ ζ).2
      linarith [hL.2]
    calc ν (ball a (2 * t)) ≤ μ (ball a (2 * (2 * t) + ρ)) := hG _
      _ ≤ μ (ball a (2 ^ 4 * (t / 3))) := measure_mono (ball_subset_ball (by linarith))
      _ ≤ (Cd : ℝ≥0∞) ^ 4 * μ (ball a (t / 3)) := hμ.measure_ball_two_pow_le a _ 4
      _ ≤ (Cd : ℝ≥0∞) ^ 4 * ν (ball a t) := by gcongr
      _ ≤ (Cd' : ℝ≥0∞) * ν (ball a t) := by
          gcongr
          rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
          exact le_add_right (le_add_right le_rfl)
  rcases lt_or_ge t (ρ / 4) with hsmall' | hmid
  · -- small scale
    have h1 := smoothed_ball_le hμ (fun x ↦ (hK μ hμ x).2) hK0 a (r := 2 * t) (by linarith)
      (by linarith)
    have h2 := smoothed_ball_ge hμ (fun x ↦ (hK μ hμ x).1) hK0 a (r := t) ht.le (by linarith)
    calc ν (ball a (2 * t)) ≤ ENNReal.ofReal (4 * K / ρ ^ 2 * (Real.pi * (2 * t) ^ 2)) := h1
      _ = ENNReal.ofReal (64 * K ^ 2) *
          ENNReal.ofReal (K⁻¹ / (4 * ρ ^ 2) * (Real.pi * t ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal (64 * K ^ 2) * ν (ball a t) := by gcongr
      _ ≤ (Cd' : ℝ≥0∞) * ν (ball a t) := by
          gcongr
          rw [ENNReal.ofReal, ENNReal.coe_le_coe]
          exact le_add_right (le_add_left le_rfl)
  · -- intermediate scale
    have h1 : ν (ball a (2 * t)) ≤ (Cd : ℝ≥0∞) ^ 3 := by
      calc ν (ball a (2 * t)) ≤ μ (ball a (2 * (2 * t) + ρ)) := hG _
        _ ≤ μ (ball a (2 ^ 3 * ρ)) := measure_mono (ball_subset_ball (by linarith))
        _ ≤ (Cd : ℝ≥0∞) ^ 3 * μ (ball a ρ) := hμ.measure_ball_two_pow_le a _ 3
        _ = (Cd : ℝ≥0∞) ^ 3 := by rw [hρdef, hμ.measure_ball_massRadius, mul_one]
    have h2 : ENNReal.ofReal (K⁻¹ / (4 * ρ ^ 2) * (Real.pi * (ρ / 4) ^ 2)) ≤ ν (ball a t) :=
      (smoothed_ball_ge hμ (fun x ↦ (hK μ hμ x).1) hK0 a (by positivity) (by linarith)).trans
        (measure_mono (ball_subset_ball hmid))
    calc ν (ball a (2 * t)) ≤ (Cd : ℝ≥0∞) ^ 3 := h1
      _ = (Cd : ℝ≥0∞) ^ 3 * (ENNReal.ofReal (64 * K / Real.pi) *
          ENNReal.ofReal (K⁻¹ / (4 * ρ ^ 2) * (Real.pi * (ρ / 4) ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have : 64 * K / Real.pi * (K⁻¹ / (4 * ρ ^ 2) * (Real.pi * (ρ / 4) ^ 2)) = 1 := by
            field_simp
            ring
          rw [this, ENNReal.ofReal_one, mul_one]
      _ ≤ (Cd : ℝ≥0∞) ^ 3 * (ENNReal.ofReal (64 * K / Real.pi) * ν (ball a t)) := by gcongr
      _ ≤ (Cd' : ℝ≥0∞) * ν (ball a t) := by
          rw [← mul_assoc]
          gcongr
          rw [ENNReal.ofReal, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          exact le_add_left le_rfl

/-- `ρ_ν ≃ ρ_μ`, with a constant depending only on `Cd`. -/
theorem massRadius_smoothed (Cd : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      massRadius (densityMeasure (smoothedDens μ)) z ≤ C * massRadius μ z ∧
        massRadius μ z ≤ C * massRadius (densityMeasure (smoothedDens μ)) z := by
  obtain ⟨K, hK1, hK⟩ := smoothedDens_bounds Cd
  have hK0 : 0 < K := by linarith
  refine ⟨4 * K, by linarith, fun μ hμ z ↦ ?_⟩
  set ν := densityMeasure (smoothedDens μ)
  have hρ := hμ.massRadius_pos z
  have h1 := one_le_smoothed_ball hμ z
  have hbdd : BddBelow {r : ℝ | 0 < r ∧ 1 ≤ ν (ball z r)} := ⟨0, fun r hr ↦ hr.1.le⟩
  have hup : massRadius ν z ≤ 2 * massRadius μ z := csInf_le hbdd ⟨by positivity, h1⟩
  constructor
  · nlinarith
  · have hsmall : ν (ball z (massRadius μ z / (4 * K))) < 1 := by
      have hr : massRadius μ z / (4 * K) ≤ massRadius μ z / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine (smoothed_ball_le hμ (fun x ↦ (hK μ hμ x).2) hK0 z (by positivity) hr).trans_lt ?_
      rw [ENNReal.ofReal_lt_one]
      have e : 4 * K / massRadius μ z ^ 2 * (Real.pi * (massRadius μ z / (4 * K)) ^ 2) =
          Real.pi / (4 * K) := by
        field_simp
      rw [e, div_lt_one (by positivity)]
      nlinarith [Real.pi_lt_four]
    have hlow : massRadius μ z / (4 * K) ≤ massRadius ν z := by
      refine le_csInf ⟨2 * massRadius μ z, by positivity, h1⟩ fun r hr ↦ ?_
      by_contra hlt
      exact absurd (hr.2.trans (measure_mono (ball_subset_ball (not_le.1 hlt).le)))
        (not_le.2 hsmall)
    rw [div_le_iff₀ (by positivity)] at hlow
    linarith

/-! ## The correction potential -/


theorem ae_ne_of_isDoublingMeasure (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : ∀ᵐ ζ ∂μ, ζ ≠ z := by
  rw [ae_iff]
  simpa using hμ.measure_singleton z

theorem measurable_smoothingPot_integrand (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    Measurable (fun ζ ↦ mollifierPotential (smoothingRadius μ ζ) (z - ζ)) := by
  have : Measurable (fun ζ ↦ Function.uncurry mollifierPotential (smoothingRadius μ ζ, z - ζ)) :=
    measurable_mollifierPotential.comp
      ((measurable_smoothingRadius hμ).prodMk (measurable_const.sub measurable_id))
  exact this

theorem smoothingPot_integrand_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    0 ≤ᵐ[μ] fun ζ ↦ mollifierPotential (smoothingRadius μ ζ) (z - ζ) := by
  filter_upwards [ae_ne_of_isDoublingMeasure hμ z] with ζ hζ
  exact mollifierPotential_nonneg (smoothingRadius_pos ζ) (sub_ne_zero.2 hζ.symm)

theorem smoothingPot_nonneg (hμ : IsDoublingMeasure μ Cd) (z : ℂ) : 0 ≤ smoothingPot μ z :=
  integral_nonneg_of_ae (smoothingPot_integrand_nonneg hμ z)

/-- `∫ G_{s(ζ)}(z - ζ) dμ(ζ) ≤ C(Cd)`, by Lemma 5(a). -/
theorem exists_lintegral_bumpPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      ∫⁻ ζ, ENNReal.ofReal (mollifierPotential (smoothingRadius μ ζ) (z - ζ)) ∂μ ≤
        ENNReal.ofReal C := by
  obtain ⟨C₅, hC₅, h5⟩ := lemma5a Cd
  obtain ⟨C₀, hC₀, hb⟩ := exists_mollifierPotential_le_log
  refine ⟨(2 * Real.pi)⁻¹ * C₅ + (4 * Real.pi)⁻¹ * C₀ + 1, by positivity, fun μ hμ z ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  set B := ball z (massRadius μ z) with hBdef
  calc ∫⁻ ζ, ENNReal.ofReal (mollifierPotential (smoothingRadius μ ζ) (z - ζ)) ∂μ
      ≤ ∫⁻ ζ, B.indicator (fun ζ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹) *
          ENNReal.ofReal (Real.log (2 * massRadius μ z / dist z ζ)) +
            ENNReal.ofReal ((4 * Real.pi)⁻¹ * C₀)) ζ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ne_of_isDoublingMeasure hμ z] with ζ hζz
        have hne : z - ζ ≠ 0 := sub_ne_zero.2 hζz.symm
        have hs := smoothingRadius_pos (μ := μ) ζ
        by_cases hd : dist z ζ < smoothingRadius μ ζ
        · obtain ⟨-, -, -, h4⟩ := smoothingRadius_local hμ hd.le
          have hζB : ζ ∈ B := by rw [hBdef, mem_ball, dist_comm]; linarith
          rw [indicator_of_mem hζB]
          have hdpos : 0 < dist z ζ := dist_pos.2 hζz.symm
          have hbnd := hb _ hs (z - ζ) hne (by rwa [← dist_eq_norm])
          rw [← dist_eq_norm] at hbnd
          have hlog : Real.log (smoothingRadius μ ζ ^ 2 / dist z ζ ^ 2) ≤
              2 * Real.log (2 * massRadius μ z / dist z ζ) := by
            rw [← div_pow, Real.log_pow]
            push_cast
            gcongr
            linarith
          calc ENNReal.ofReal (mollifierPotential (smoothingRadius μ ζ) (z - ζ))
              ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.log (2 * massRadius μ z / dist z ζ) +
                  (4 * Real.pi)⁻¹ * C₀) := by
                refine ENNReal.ofReal_le_ofReal (hbnd.trans (le_of_eq_of_le rfl ?_))
                have e : (2 * Real.pi)⁻¹ = (4 * Real.pi)⁻¹ * 2 := by field_simp; norm_num
                rw [e]
                have h4π : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
                nlinarith [mul_le_mul_of_nonneg_left hlog h4π]
            _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.log (2 * massRadius μ z / dist z ζ)) +
                  ENNReal.ofReal ((4 * Real.pi)⁻¹ * C₀) := ENNReal.ofReal_add_le
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
        · rw [mollifierPotential_eq_zero hs (by rw [← dist_eq_norm]; exact not_lt.1 hd),
            ENNReal.ofReal_zero]
          exact zero_le
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹) *
          ∫⁻ ζ in B, ENNReal.ofReal (Real.log (2 * massRadius μ z / dist z ζ)) ∂μ +
          ENNReal.ofReal ((4 * Real.pi)⁻¹ * C₀) * μ B := by
        rw [lintegral_indicator measurableSet_ball, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) * (ENNReal.ofReal C₅ * μ B) +
          ENNReal.ofReal ((4 * Real.pi)⁻¹ * C₀) * μ B := by
        gcongr
        exact h5 μ hμ z _ hρ
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * C₅ + (4 * Real.pi)⁻¹ * C₀) := by
        rw [hμ.measure_ball_massRadius, mul_one, mul_one, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * C₅ + (4 * Real.pi)⁻¹ * C₀ + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith)

theorem integrable_smoothingPot_integrand (hμ : IsDoublingMeasure μ Cd) (z : ℂ) :
    Integrable (fun ζ ↦ mollifierPotential (smoothingRadius μ ζ) (z - ζ)) μ := by
  obtain ⟨C, -, h⟩ := exists_lintegral_bumpPot_le Cd
  exact ⟨(measurable_smoothingPot_integrand hμ z).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (smoothingPot_integrand_nonneg hμ z)).2
      ((h μ hμ z).trans_lt ENNReal.ofReal_lt_top)⟩

/-- `V ≤ C(Cd)` (the estimate `|ψ - φ| ≤ C` of Theorem 14), by Lemma 5(a). -/
theorem smoothingPot_le (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ, smoothingPot μ z ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_bumpPot_le Cd
  refine ⟨C, hC, fun μ hμ z ↦ ?_⟩
  have h1 : ENNReal.ofReal (smoothingPot μ z) ≤
      ∫⁻ ζ, ENNReal.ofReal (mollifierPotential (smoothingRadius μ ζ) (z - ζ)) ∂μ := by
    unfold smoothingPot localPotential
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_smoothingPot_integrand hμ z)
      (smoothingPot_integrand_nonneg hμ z)]
  exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 (h1.trans (h μ hμ z))

/-- Uniform smallness of the logarithmic integral near a compact set. -/
private theorem exists_setLIntegral_one_add_log_le (hμ : IsDoublingMeasure μ Cd) {K : Set ℂ}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K,
      ∫⁻ ζ in ball z δ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ∂μ ≤ ENNReal.ofReal η := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₁, -, hmin⟩ := hK.exists_isMinOn hne hμ.continuous_massRadius.continuousOn
  set m := massRadius μ x₁
  have hm : 0 < m := hμ.massRadius_pos x₁
  obtain ⟨γ, A, hγ, hγ1, hA, hball⟩ := measure_rhoBall_bounds Cd
  obtain ⟨C, hC, h5⟩ := lemma5a Cd
  set B : ℝ → ℝ := fun δ ↦ (C + 1 - Real.log δ) * (A * (δ / m) ^ γ) with hBdef
  have hlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
      rw [Real.zero_rpow hγ.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := tendsto_log_mul_rpow_nhdsGT_zero hγ
    have h3 := ((h1.const_mul (C + 1)).sub h2).const_mul (A * (m ^ γ)⁻¹)
    rw [mul_zero, sub_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [hBdef]
    simp only
    rw [Real.div_rpow (le_of_lt hδ) hm.le]
    ring
  obtain ⟨δ, ⟨hδη, hδm⟩, hδ0⟩ := (((hlim.eventually_lt_const hη).and
    (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hm one_pos)))).and self_mem_nhdsWithin).exists
  replace hδ0 : 0 < δ := hδ0
  have hδm' : δ < m := lt_of_lt_of_le hδm (min_le_left _ _)
  have hδ1 : δ < 1 := lt_of_lt_of_le hδm (min_le_right _ _)
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1.le
  refine ⟨δ, hδ0, fun z hz ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hmz : m ≤ massRadius μ z := hmin hz
  have hμδ : μ (ball z δ) ≤ ENNReal.ofReal (A * (δ / m) ^ γ) := by
    set r := δ / massRadius μ z with hrdef
    have hr : 0 < r := div_pos hδ0 hρ
    have hr1 : r ≤ 1 := (div_le_one hρ).2 (hδm'.le.trans hmz)
    have hb : rhoBall μ z r = ball z δ := by
      rw [rhoBall, hrdef, div_mul_cancel₀ _ hρ.ne']
    have h := (hball μ hμ z r hr).2
    rw [hb] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax : max (r ^ γ) (r ^ (1 / γ)) ≤ r ^ γ := by
      refine max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_)
      exact le_trans hγ1 ((one_le_div hγ).2 hγ1)
    have hrm : r ^ γ ≤ (δ / m) ^ γ :=
      Real.rpow_le_rpow hr.le (div_le_div_of_nonneg_left hδ0.le hm hmz) hγ.le
    exact mul_le_mul_of_nonneg_left (hmax.trans hrm) hA.le
  calc ∫⁻ ζ in ball z δ, ENNReal.ofReal (1 + Real.log (1 / ‖z - ζ‖)) ∂μ
      ≤ ∫⁻ ζ in ball z δ, (ENNReal.ofReal (Real.log (2 * δ / dist z ζ)) +
          ENNReal.ofReal (1 - Real.log δ)) ∂μ := by
        refine setLIntegral_mono_ae' measurableSet_ball ?_
        filter_upwards [ae_ne_of_isDoublingMeasure hμ z] with ζ hζz _
        have hd : 0 < dist z ζ := dist_pos.2 hζz.symm
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        rw [← dist_eq_norm, one_div, Real.log_inv,
          Real.log_div (by positivity) hd.ne', Real.log_mul two_ne_zero hδ0.ne']
        have := Real.log_nonneg (one_le_two (α := ℝ))
        linarith
    _ = (∫⁻ ζ in ball z δ, ENNReal.ofReal (Real.log (2 * δ / dist z ζ)) ∂μ) +
          ENNReal.ofReal (1 - Real.log δ) * μ (ball z δ) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal C * μ (ball z δ) + ENNReal.ofReal (1 - Real.log δ) * μ (ball z δ) := by
        gcongr
        exact h5 μ hμ z δ hδ0
    _ = ENNReal.ofReal (C + 1 - Real.log δ) * μ (ball z δ) := by
        rw [← add_mul, ← ENNReal.ofReal_add hC.le (by linarith),
          show C + (1 - Real.log δ) = C + 1 - Real.log δ by ring]
    _ ≤ ENNReal.ofReal (C + 1 - Real.log δ) * ENNReal.ofReal (A * (δ / m) ^ γ) := by gcongr
    _ = ENNReal.ofReal (B δ) := (ENNReal.ofReal_mul (by linarith)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hδη.le

/-- The piece `V_k(z) = ∫_{A_k} G_{2^{k-1}}(z - ζ) dμ(ζ)` of the correction potential. -/
def piecePot (μ : Measure ℂ) (k : ℤ) (z : ℂ) : ℝ :=
  localPotential (μ.restrict (dyadicPiece μ k)) (fun _ ↦ (2 : ℝ) ^ (k - 1)) z

/-- Each piece `(μ|_{A_k}, 2^{k-1})` satisfies the hypotheses of the vendored local potentials
(constant, hence bounded, radius). -/
theorem isLocalPotData_piece (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    IsLocalPotentialData univ (μ.restrict (dyadicPiece μ k)) (fun _ ↦ (2 : ℝ) ^ (k - 1)) where
  isOpen := isOpen_univ
  measurable := measurable_const
  pos := fun _ _ ↦ zpow_pos two_pos _
  exists_le := ⟨_, fun _ ↦ le_rfl⟩
  ball_subset := fun _ _ ↦ subset_univ _
  measure_compl := by simp
  measure_nbhd_lt_top := fun K _ hK ↦ by
    obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
    refine ((Measure.le_iff'.1 Measure.restrict_le_self _).trans
      (measure_mono fun ζ hζ ↦ ?_)).trans_lt
      (hμ.measure_closedBall_lt_top 0 (T + (2 : ℝ) ^ (k - 1)))
    obtain ⟨z, hz, hd⟩ := hζ
    have h1 := hT hz
    rw [mem_closedBall] at h1 ⊢
    have := dist_triangle ζ z 0
    rw [dist_comm ζ z] at this
    linarith
  exists_setLIntegral_log_le := fun K _ hK η hη ↦ by
    obtain ⟨δ, hδ, h⟩ := exists_setLIntegral_one_add_log_le hμ hK hη
    exact ⟨δ, hδ, fun z hz ↦
      (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl).trans
        (h z hz)⟩

theorem continuous_piecePot (hμ : IsDoublingMeasure μ Cd) (k : ℤ) :
    Continuous (piecePot μ k) :=
  continuousOn_univ.mp (isLocalPotData_piece hμ k).continuousOn_localPotential

/-- Locally, `V = ∑_{k ∈ F} V_k`. -/
theorem smoothingPot_eq_sum (hμ : IsDoublingMeasure μ Cd) {R : ℝ} {F : Finset ℤ}
    (hF : ∀ x ∈ closedBall (0 : ℂ) R, ∀ ζ : ℂ, dist x ζ ≤ smoothingRadius μ ζ →
      smoothingIndex μ ζ ∈ F) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    smoothingPot μ z = ∑ k ∈ F, piecePot μ k z := by
  unfold smoothingPot localPotential
  rw [integral_eq_sum_dyadicPiece hμ (F := F)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold piecePot localPotential
    exact setIntegral_congr_fun (measurableSet_dyadicPiece hμ k) fun ζ hζ ↦ by
      simp only [smoothingRadius_eq_of_mem hζ]
  · intro ζ hζ
    refine hF z hz ζ ?_
    by_contra h
    exact hζ (mollifierPotential_eq_zero (smoothingRadius_pos ζ)
      (by rw [← dist_eq_norm]; exact (not_le.1 h).le))
  · exact fun k _ ↦ (integrable_smoothingPot_integrand hμ z).integrableOn

theorem continuous_smoothingPot (hμ : IsDoublingMeasure μ Cd) : Continuous (smoothingPot μ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨F, hF⟩ := exists_finset_smoothingIndex hμ (‖z₀‖ + 1)
  have hev : (fun z ↦ ∑ k ∈ F, piecePot μ k z) =ᶠ[𝓝 z₀] smoothingPot μ :=
    (eventually_mem_closedBall_norm_add_one z₀).mono fun z hz ↦
      (smoothingPot_eq_sum hμ hF hz).symm
  exact (continuous_finsetSum F fun k _ ↦ continuous_piecePot hμ k).continuousAt.congr hev

/-- **`ΔV = w dm - μ`** in the sense of distributions. -/
theorem integral_smoothingPot_mul_laplacian (hμ : IsDoublingMeasure μ Cd) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, smoothingPot μ z * Laplacian.laplacian χ z =
      (∫ z, χ z * smoothedDens μ z) - ∫ z, χ z ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨F, hF⟩ := exists_finset_smoothingIndex hμ R
  have hΔc := hχ.continuous_laplacian
  have hΔs := hasCompactSupport_laplacian hc
  have hχ0 : ∀ z, z ∉ closedBall (0 : ℂ) R → χ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hR h)
  have e1 : (fun z ↦ smoothingPot μ z * Laplacian.laplacian χ z) =
      fun z ↦ ∑ k ∈ F, piecePot μ k z * Laplacian.laplacian χ z := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [smoothingPot_eq_sum hμ hF hz, Finset.sum_mul]
    · have : z ∉ tsupport χ := fun h ↦ hz (hR h)
      simp [laplacian_eq_zero_of_notMem_tsupport this]
  have e3 : ∀ k : ℤ, ∫ z, piecePot μ k z * Laplacian.laplacian χ z =
      (∫ z, χ z * pieceDens μ k z) - ∫ z in dyadicPiece μ k, χ z ∂μ := fun k ↦ by
    have ht : (0 : ℝ) < 2 ^ (k - 1) := zpow_pos two_pos _
    unfold piecePot
    rw [(isLocalPotData_piece hμ k).integral_localPotential_mul_laplacian hχ hc (subset_univ _)]
    congr 1
    have e : smoothedDensity (μ.restrict (dyadicPiece μ k)) (fun _ ↦ (2 : ℝ) ^ (k - 1)) =
        fun x ↦ ENNReal.ofReal (pieceDens μ k x) := by
      funext x
      unfold smoothedDensity pieceDens
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_bumpKernel_comp_sub hμ ht _ x)
        (Eventually.of_forall fun _ ↦ mollifierKernel_nonneg ht _)]
    rw [e]
    exact integral_densityMeasure (contDiff_pieceDens hμ k).continuous.measurable
      (pieceDens_nonneg k) χ
  rw [e1, integral_finsetSum F (f := fun k z ↦ piecePot μ k z * Laplacian.laplacian χ z)
    (fun k _ ↦ ((continuous_piecePot hμ k).mul hΔc).integrable_of_hasCompactSupport
      hΔs.mul_left)]
  simp_rw [e3]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [← integral_finsetSum F (f := fun k z ↦ χ z * pieceDens μ k z)
      (fun k _ ↦ (hχ.continuous.mul (contDiff_pieceDens hμ
      k).continuous).integrable_of_hasCompactSupport
        hc.mul_right)]
    congr 1
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [← Finset.mul_sum, smoothedDens_eq_sum hμ hF hz]
    · simp [hχ0 z hz]
  · rw [integral_eq_sum_dyadicPiece hμ (F := F)]
    · intro ζ hζ
      exact hF ζ (hR (subset_tsupport _ hζ)) ζ (by rw [dist_self]; exact (smoothingRadius_pos ζ).le)
    · exact fun k _ ↦ (hχ.continuous.integrable_of_hasCompactSupport hc).integrableOn

/-- `Δ(φ + V) = w dm`. -/
theorem isSubharmonicWeight_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) :
    IsSubharmonicWeight univ (fun z ↦ φ z + smoothingPot μ z) (densityMeasure (smoothedDens μ))
    where
  continuousOn := hφ.continuousOn.add (continuous_smoothingPot hμ).continuousOn
  measure_lt_top := fun K _ hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    exact (measure_mono hR).trans_lt (smoothed_ball_lt_top hμ 0 R)
  measure_compl := by simp
  integral_mul_laplacian := fun χ hχ hc _ ↦ by
    have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
    have hΔc := hχ2.continuous_laplacian
    have hΔs := hasCompactSupport_laplacian hc
    have hi1 : Integrable (fun z ↦ φ z * Laplacian.laplacian χ z) :=
      ((continuousOn_univ.mp hφ.continuousOn).mul hΔc).integrable_of_hasCompactSupport
        hΔs.mul_left
    have hi2 : Integrable (fun z ↦ smoothingPot μ z * Laplacian.laplacian χ z) :=
      ((continuous_smoothingPot hμ).mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    change ∫ z, (φ z + smoothingPot μ z) * Laplacian.laplacian χ z = _
    simp_rw [add_mul]
    rw [integral_add hi1 hi2, hφ.integral_mul_laplacian χ hχ hc (subset_univ _),
      integral_smoothingPot_mul_laplacian hμ hχ2 hc,
      integral_densityMeasure (contDiff_smoothedDens hμ).continuous.measurable smoothedDens_nonneg]
    ring

/-! ## Smoothness of `ψ = φ + V`

Locally `ψ` is the logarithmic potential of a smooth compactly supported cut-off of `w` plus a
harmonic function (Weyl's lemma). -/

/-- The logarithmic potential `(2π)⁻¹ ∫ g(ζ) log |z - ζ| dm(ζ)` of a function `g`.  For `g`
continuous with compact support, `Δ (densityLogPot g) = g`
(`integral_densityLogPot_mul_laplacian`). -/
def densityLogPot (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ζ, g ζ * Real.log ‖z - ζ‖

/-- The logarithmic potential of a smooth compactly supported function is smooth: it is
`(2π)⁻¹ (g ⋆ log |·|)`, the convolution of `g` with a locally integrable function. -/
theorem contDiff_densityLogPot {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : ContDiff ℝ (⊤ : ℕ∞) (densityLogPot g) := by
  have hL : LocallyIntegrable (fun x : ℂ ↦ Real.log ‖x‖) := by
    simpa using TauCeti.locallyIntegrable_log_norm_sub (μ := volume) (0 : ℂ)
  have e : densityLogPot g = fun z ↦ (2 * Real.pi)⁻¹ *
      convolution g (fun x : ℂ ↦ Real.log ‖x‖) (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
    funext z
    simp [densityLogPot, convolution_def]
  rw [e]
  exact contDiff_const.mul (hc.contDiff_convolution_left _ hg hL)

/-- `Δ (densityLogPot g) = g` in the sense of distributions, for `g ≥ 0` continuous with compact
support. -/
theorem integral_densityLogPot_mul_laplacian {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    ∫ z, densityLogPot g z * Laplacian.laplacian χ z = ∫ z, χ z * g z := by
  set ν := densityMeasure g with hνdef
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hc
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hgi.2
  have hνS : ν (tsupport g)ᶜ = 0 := by
    rw [hνdef, densityMeasure, withDensity_apply _ (isClosed_tsupport g).measurableSet.compl,
      ← lintegral_zero (μ := volume.restrict (tsupport g)ᶜ)]
    refine setLIntegral_congr_fun (isClosed_tsupport g).measurableSet.compl fun z hz ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hνae : ∀ᵐ w ∂ν, w ∈ tsupport g := by
    rw [ae_iff]
    exact hνS
  have h3 := integral_integral_log_norm_sub_mul_laplacian ν hc.isCompact.isBounded hνae
    (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hχc
  have h4 : ∀ z, ∫ ζ, Real.log ‖z - ζ‖ ∂ν = ∫ ζ, g ζ * Real.log ‖z - ζ‖ := fun z ↦ by
    rw [integral_densityMeasure hg.measurable hg0]
    simp_rw [mul_comm]
  have h5 : ∫ ζ, χ ζ ∂ν = ∫ ζ, χ ζ * g ζ := integral_densityMeasure hg.measurable hg0 χ
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  calc ∫ z, densityLogPot g z * Laplacian.laplacian χ z
      = ∫ z, (2 * Real.pi)⁻¹ * ((∫ ζ, Real.log ‖z - ζ‖ ∂ν) * Laplacian.laplacian χ z) := by
        congr 1
        funext z
        rw [densityLogPot, h4]
        ring
    _ = ∫ z, χ z * g z := by
        rw [integral_const_mul, h3, h5, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- **Elliptic regularity for weights**: a weight whose Laplacian has a nonnegative `C^∞` density
is `C^∞`.  (`0 ≤ w` is needed: `densityMeasure w` only sees `max w 0`.) -/
theorem contDiff_of_isSubharmonicWeight {ψ w : ℂ → ℝ}
    (hψ : IsSubharmonicWeight univ ψ (densityMeasure w)) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw0 : ∀ z, 0 ≤ w z) : ContDiff ℝ (⊤ : ℕ∞) ψ := by
  rw [contDiff_iff_contDiffAt]
  intro z₀
  set R := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let b : ContDiffBump (0 : ℂ) := ⟨R, 2 * R, hR, by linarith⟩
  set g : ℂ → ℝ := fun z ↦ b z * w z with hgdef
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff.mul hw
  have hgs : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg b.nonneg (hw0 z)
  have hgB : ∀ z ∈ ball (0 : ℂ) R, g z = w z := fun z hz ↦ by
    simp only [hgdef, b.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  set u := densityLogPot g
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_densityLogPot hgc hgs
  have hψc : Continuous ψ := continuousOn_univ.mp hψ.continuousOn
  have hweak : ∀ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball 0 R → ∫ z, (ψ z - u z) * Laplacian.laplacian χ z = 0 := by
    intro χ hχ hχc hχs
    have hΔc := (hχ.of_le (by simp) : ContDiff ℝ 2 χ).continuous_laplacian
    have hΔs := hasCompactSupport_laplacian hχc
    have h1 : ∫ z, ψ z * Laplacian.laplacian χ z = ∫ z, χ z * w z := by
      rw [hψ.integral_mul_laplacian χ hχ hχc (subset_univ _),
        integral_densityMeasure hw.continuous.measurable hw0]
    have h2 : ∫ z, u z * Laplacian.laplacian χ z = ∫ z, χ z * g z :=
      integral_densityLogPot_mul_laplacian hgc.continuous hgs hg0 hχ hχc
    have h3 : ∫ z, χ z * g z = ∫ z, χ z * w z := by
      congr 1
      funext z
      by_cases hz : z ∈ ball (0 : ℂ) R
      · rw [hgB z hz]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs h)), zero_mul, zero_mul]
    have hi1 : Integrable (fun z ↦ ψ z * Laplacian.laplacian χ z) :=
      (hψc.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    have hi2 : Integrable (fun z ↦ u z * Laplacian.laplacian χ z) :=
      (hu.continuous.mul hΔc).integrable_of_hasCompactSupport hΔs.mul_left
    simp_rw [sub_mul]
    rw [integral_sub hi1 hi2, h1, h2, h3, sub_self]
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ ψ z - u z) (ball 0 R) := by
    refine harmonicOnNhd_of_integral_laplacian_smul_eq_zero (μ := volume) isOpen_ball
      (hψc.sub hu.continuous).continuousOn fun χ hχ hχc hχs ↦ ?_
    simp_rw [smul_eq_mul, mul_comm (Laplacian.laplacian χ _)]
    exact hweak χ hχ hχc hχs
  have hz₀ : z₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ ψ z - u z) z₀ :=
    (HarmonicAt.analyticAt (hharm z₀ hz₀)).contDiffAt
  have h2 := h1.add hu.contDiffAt
  simpa using h2

/-- The regularised weight `ψ = φ + V` is `C^∞`. -/
theorem contDiff_add_smoothingPot {φ : ℂ → ℝ} (hφ : IsSubharmonicWeight univ φ μ)
    (hμ : IsDoublingMeasure μ Cd) : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ φ z + smoothingPot μ z) :=
  contDiff_of_isSubharmonicWeight (isSubharmonicWeight_add_smoothingPot hφ hμ)
    (contDiff_smoothedDens hμ) smoothedDens_nonneg

/-! ## Theorem 14 and Remark 5 -/

/-- The Lipschitz bound of the smoothed density at the scale `ρ_ν` (in `theorem14_regular`). -/
private theorem theorem14_regular_lipschitz {μ : Measure ℂ} {Cd Cd' : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hνd : IsDoublingMeasure (densityMeasure (smoothedDens μ)) Cd')
    {A η Cρ CD L K' : ℝ} (hA : 0 < A) (hη : 0 < η) (hCρ : 0 < Cρ) (hCD : 0 < CD)
    (hwc : ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ))
    (hD : ∀ y, ‖fderiv ℝ (smoothedDens μ) y‖ ≤ CD / massRadius μ y ^ 3)
    {z ζ : ℂ} (hcomp : ∀ y, massRadius μ z ≤ A * massRadius μ y * (1 + qdist μ z y) ^ η)
    (h1 : massRadius (densityMeasure (smoothedDens μ)) z ≤ Cρ * massRadius μ z)
    (hLdef : L = A * (1 + Cρ) ^ η) (hK'2 : CD * L ^ 3 * Cρ ^ 3 ≤ K')
    (hzζ : dist z ζ ≤ massRadius (densityMeasure (smoothedDens μ)) z) :
    |smoothedDens μ z - smoothedDens μ ζ| ≤
      K' * dist z ζ / massRadius (densityMeasure (smoothedDens μ)) z ^ 3 := by
  have hρμ := hμ.massRadius_pos z
  have hρν := hνd.massRadius_pos z
  have hL : 0 < L := by rw [hLdef]; positivity
  set r := Cρ * massRadius μ z
  have hζs : ζ ∈ closedBall z r := by
    rw [mem_closedBall, dist_comm]
    exact hzζ.trans h1
  have hbound : ∀ y ∈ closedBall z r,
      ‖fderiv ℝ (smoothedDens μ) y‖ ≤ CD * L ^ 3 / massRadius μ z ^ 3 := by
    intro y hy
    rw [mem_closedBall, dist_comm] at hy
    have hρy := hμ.massRadius_pos y
    have hq : qdist μ z y ≤ Cρ := by
      unfold qdist
      rw [div_le_iff₀ hρμ]
      exact hy
    have hq0 : 0 ≤ qdist μ z y := div_nonneg dist_nonneg hρμ.le
    have h2 : (1 + qdist μ z y) ^ η ≤ (1 + Cρ) ^ η :=
      Real.rpow_le_rpow (by linarith) (by linarith) hη.le
    have h3 : massRadius μ z ≤ L * massRadius μ y := by
      calc massRadius μ z ≤ A * massRadius μ y * (1 + qdist μ z y) ^ η := hcomp y
        _ ≤ A * massRadius μ y * (1 + Cρ) ^ η := by gcongr
        _ = L * massRadius μ y := by rw [hLdef]; ring
    refine (hD y).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : massRadius μ z ^ 3 ≤ (L * massRadius μ y) ^ 3 := pow_le_pow_left₀ hρμ.le h3 3
    rw [mul_pow] at h4
    nlinarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hwc.differentiable (by simp) y) hbound (convex_closedBall z r)
    (mem_closedBall_self (by positivity)) hζs
  rw [← Real.norm_eq_abs, norm_sub_rev]
  rw [← dist_eq_norm ζ z, dist_comm] at hmv
  refine hmv.trans ?_
  have h5 : massRadius (densityMeasure (smoothedDens μ)) z ^ 3 ≤ (Cρ * massRadius μ z) ^ 3 :=
    pow_le_pow_left₀ hρν.le h1 3
  rw [mul_pow] at h5
  have h6 : CD * L ^ 3 / massRadius μ z ^ 3 ≤
      K' / massRadius (densityMeasure (smoothedDens μ)) z ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc CD * L ^ 3 * massRadius (densityMeasure (smoothedDens μ)) z ^ 3
        ≤ CD * L ^ 3 * (Cρ ^ 3 * massRadius μ z ^ 3) := by
          have : 0 ≤ CD * L ^ 3 := by positivity
          gcongr
      _ = CD * L ^ 3 * Cρ ^ 3 * massRadius μ z ^ 3 := by ring
      _ ≤ K' * massRadius μ z ^ 3 := by gcongr
  calc CD * L ^ 3 / massRadius μ z ^ 3 * dist z ζ
      ≤ K' / massRadius (densityMeasure (smoothedDens μ)) z ^ 3 * dist z ζ := by
        gcongr
    _ = K' * dist z ζ / massRadius (densityMeasure (smoothedDens μ)) z ^ 3 := by ring

/-- **Theorem 14, uniform regular-class form**: `ψ = φ + V` is a regular weight whose constants
`Cd', K` depend only on `Cd`; `(φ, μ)` and `(ψ, w dm)` are comparable with a constant `C(Cd)`;
`w, ψ ∈ C^∞` and `|∇w| ≲ ρ_μ⁻³`. -/
theorem theorem14_regular (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (K C : ℝ),
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        IsRegularWeight (fun z ↦ φ z + smoothingPot μ z) (smoothedDens μ) Cd' K ∧
        IsComparableWeight φ μ (fun z ↦ φ z + smoothingPot μ z)
          (densityMeasure (smoothedDens μ)) C ∧
        ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ φ z + smoothingPot μ z) ∧
        (∀ z, ‖fderiv ℝ (smoothedDens μ) z‖ ≤ C / massRadius μ z ^ 3) := by
  obtain ⟨K, hK1, hK⟩ := smoothedDens_bounds Cd
  obtain ⟨CD, hCD, hD⟩ := smoothedDens_deriv_bounds Cd
  obtain ⟨CV, -, hV⟩ := smoothingPot_le Cd
  obtain ⟨Cρ, hCρ, hρ⟩ := massRadius_smoothed Cd
  obtain ⟨Cd', hd'⟩ := isDoublingMeasure_smoothed Cd
  obtain ⟨A, δ, η, hA, hδ, hδ1, hη, hcomp⟩ := massRadius_comparison Cd
  set L := A * (1 + Cρ) ^ η with hLdef
  set K' := max 1 (max (K * Cρ ^ 2) (CD * L ^ 3 * Cρ ^ 3))
  have hK'1 : K * Cρ ^ 2 ≤ K' := le_max_of_le_right (le_max_left _ _)
  have hK'2 : CD * L ^ 3 * Cρ ^ 3 ≤ K' := le_max_of_le_right (le_max_right _ _)
  set C := max 1 (max CV (max Cρ CD))
  have hCV' : CV ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCρ' : Cρ ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hCD' : CD ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨Cd', K', C, fun φ μ hφ hd ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hwc := contDiff_smoothedDens hμ
  have hνd := hd' μ hμ
  refine ⟨⟨⟨isSubharmonicWeight_add_smoothingPot hφ.weight hμ, ⟨Cd', hνd.doublingWith⟩,
    hνd.ne_zero⟩, hνd.doublingWith, hwc.continuous, le_max_left _ _, fun z ↦ ?_, fun z ↦ ?_,
    fun z ζ hzζ ↦ ?_⟩, ⟨le_max_left _ _, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩, hwc,
    contDiff_add_smoothingPot hφ.weight hμ, fun z ↦ (hD μ hμ z).1.trans ?_⟩
  · -- lower bound of the density in terms of `ρ_ν`
    have hρμ := hμ.massRadius_pos z
    have hρν := hνd.massRadius_pos z
    have h2 := (hρ μ hμ z).2
    calc K'⁻¹ / massRadius (densityMeasure (smoothedDens μ)) z ^ 2
        ≤ (K * Cρ ^ 2)⁻¹ / massRadius (densityMeasure (smoothedDens μ)) z ^ 2 := by
          gcongr
      _ = K⁻¹ / (Cρ * massRadius (densityMeasure (smoothedDens μ)) z) ^ 2 := by
          field_simp
      _ ≤ K⁻¹ / massRadius μ z ^ 2 := by gcongr
      _ ≤ smoothedDens μ z := (hK μ hμ z).1
  · -- upper bound of the density in terms of `ρ_ν`
    have hρμ := hμ.massRadius_pos z
    have hρν := hνd.massRadius_pos z
    have h1 := (hρ μ hμ z).1
    calc smoothedDens μ z ≤ K / massRadius μ z ^ 2 := (hK μ hμ z).2
      _ = K * Cρ ^ 2 / (Cρ * massRadius μ z) ^ 2 := by field_simp
      _ ≤ K * Cρ ^ 2 / massRadius (densityMeasure (smoothedDens μ)) z ^ 2 := by gcongr
      _ ≤ K' / massRadius (densityMeasure (smoothedDens μ)) z ^ 2 := by gcongr
  · -- Lipschitz bound at scale `ρ_ν`
    exact theorem14_regular_lipschitz hμ hνd (by linarith) hη (by linarith) hCD hwc
      (fun y ↦ (hD μ hμ y).1)
      (fun y ↦ (hcomp μ hμ z y).2) (hρ μ hμ z).1 hLdef hK'2 hzζ
  · -- `|φ - ψ| = V ≤ C`
    have h0 := smoothingPot_nonneg hμ z
    rw [show φ z - (φ z + smoothingPot μ z) = -smoothingPot μ z by ring, abs_neg, abs_of_nonneg h0]
    exact (hV μ hμ z).trans hCV'
  · exact (hρ μ hμ z).1.trans (by gcongr; exact massRadius_nonneg μ z)
  · exact (hρ μ hμ z).2.trans
      (by gcongr; exact massRadius_nonneg (densityMeasure (smoothedDens μ)) z)
  · have hρμ := hμ.massRadius_pos z
    gcongr

end MMO
