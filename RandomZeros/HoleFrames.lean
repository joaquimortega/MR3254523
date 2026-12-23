/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.HoleFrames.Auxiliary
public import RandomZeros.HoleFrames.Nonvanishing
public import RandomZeros.HoleFrames.Events
public import RandomZeros.HoleFrames.CoefficientTail
public import RandomZeros.HoleFrames.KernelTail

/-!
# Lower bounds for the hole probability

Section 7 of the paper: Lemma 7.1 and the lower bounds of Theorem 1.9.  Let `h` be the function
without zeros of Lemma 7.1, `h = ∑ bₙ uₙ`.  If the coefficients `aₙ` are close enough to `bₙ`, then
`∑ aₙ uₙ` has no zeros on `U`.  The indices are split according to the distance from the origin of
the point `pₙ` of the frame: the finitely many `aₙ` with `|pₙ| < T` are very close to `bₙ`, which
costs probability `e^{-C L}` each, and the others satisfy `|aₙ - bₙ| ≤ L |pₙ| / ρ_L(0)` with
probability at least `1/2`.

* `HoleFrames/Nonvanishing`: Lemma 7.1.
* `HoleFrames/Events`: the event on the coefficients and its probability.
* `HoleFrames/CoefficientTail`: the coefficients far from the disc.
* `HoleFrames/KernelTail`: the elements of the frame far from the disc, with `T = C L ^ β`, or with
  `T` constant if the kernels have fast decay.
* `HoleFrames/Auxiliary`: elementary estimates.

## Implementation notes

* The paper takes a disc contained in `U`; for a lower bound of the hole probability the disc must
  contain `U`, so the results are for bounded `U` and use `U ⊆ closedBall 0 R`.
* SIMPLIFICATION, `tsum_far_le_of_hasFastDecay`: no Cauchy–Schwarz inequality and no bounded
  overlap.  Each of the polynomially many terms with `C₁ ≤ |pₙ| < C₁' L ^ β` is estimated by
  itself.
* In Lemma 7.1 the radii of `L μ` and of `δ μ`, `δ = L / N`, are compared through
  `σ_{Nδμ} ≤ e^{NA} σ_{δμ}`.
* The exponent of Theorem 1.9 (a) is `τ = 2 + q β`, where `q` and `β` depend only on the doubling
  constant.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-! ### The lower bounds of Theorem 1.9 -/

/-- The assembly of the proof of Theorem 1.9: a threshold `T` for the points of the frame beyond
which the two estimates hold gives a lower bound for the hole probability, with exponent the number
`n` of points within distance `T` of the origin. -/
private theorem exists_le_measure_hole (Cd : ℝ≥0) (Cs : ℝ) : ∃ N : ℕ, ∃ B : ℝ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (R : ℝ) (U : Set ℂ), U ⊆ closedBall 0 R →
    ∃ c C₀ C₂ M L₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < C₂ ∧ 1 ≤ M ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∃ (K : ℂ → ℂ → ℂ) (p : ℕ → ℂ), IsFockKernel (fun z ↦ L * φ z) (scaled L μ) K ∧
      HasBoundedCount (scaled L μ) p N ∧
      ∀ T : ℝ, massRadius (scaled L μ) 0 ≤ T →
      (∀ z ∈ closedBall (0 : ℂ) R, ∑' n, (if ‖p n‖ < T then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 * ‖normalizedKernel K (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤ ENNReal.ofReal (Real.exp (-((C₀ + 1) * L)))) →
      (∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ B) → ∑' n, (if ‖p n‖ < T then 0 else
        P {ω | L * ‖p n‖ / massRadius (scaled L μ) 0 < ‖a n ω - b n‖}) ≤ 1 / 2) →
      ∃ n : ℕ, (n : ℝ) ≤ C₂ * (scaled L μ).real (ball 0 T) ∧
        ENNReal.ofReal (1 / 2 * (c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1)) ^ n) ≤
          P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨B, hB, hexp⟩ := IsFockFrame.isFockExpansion Cd Cs
  obtain ⟨C, c, ε, hest⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  obtain ⟨N, hN⟩ := IsSamplingWith.hasBoundedCount Cd Cs
  refine ⟨N, √B, fun φ μ hφ hd R U hR ↦ ?_⟩
  obtain ⟨C₀, La, hC₀, hLa, hh⟩ := exists_nonvanishing hφ R
  obtain ⟨c₀, hc₀, -, hmain⟩ := le_measure_forall_ne_zero.{v} (√B)
  obtain ⟨C₂, hC₂, hcount⟩ := encard_mem_ball_le Cd N
  refine ⟨c₀, C₀, C₂, max 1 (√C), La, hc₀, hC₀, hC₂, le_max_left _ _, hLa,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have h5 : 1 ≤ L := hLa.trans hL
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hK := hest _ _ hφL hdL u (Or.inr hu)
  obtain ⟨h, hh1, hh2, hh3⟩ := hh L hL
  obtain ⟨b, hb1, hb2, hb3⟩ := (hexp _ _ hφL hdL u hu).exists_expansion h hh1
  obtain ⟨K, p, hKer, hp, hup⟩ := hu
  have hbc := hN _ _ hφL hdL p hp
  refine ⟨K, p, hKer, hbc, fun T hT hf hprob ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hcount _ (hφL.isDoublingMeasure hdL) ℕ p hbc 0 T hT
  have hS : ∀ n, n ∈ hfin.toFinset ↔ ‖p n‖ < T := by
    intro n; simp
  refine ⟨hfin.toFinset.card, by rwa [← ncard_eq_toFinset_card _ hfin], ?_⟩
  have hB' : ∀ n, ‖b n‖ ≤ √B := fun n ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    refine (hb1.le_tsum n fun _ _ ↦ by positivity).trans (hb2.trans ?_)
    exact mul_le_of_le_one_right (by linarith) hh2
  have hsys := hK.isGAFSystem hφL
  refine (hmain u hsys Ω P a ha U (fun z ↦ Real.exp (-(L * φ z))) b
    (fun n ↦ L * ‖p n‖ / massRadius (scaled L μ) 0) hfin.toFinset (Real.exp (-(C₀ * L)))
    (max 1 (√C)) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith)) (le_max_left _ _)
    (fun _ _ ↦ Real.exp_pos _) hB' (fun n ↦ ?_) (fun z _ ↦ ⟨hK.summable z, ?_⟩)
    (fun z hz ↦ ⟨(hb3 z).summable, ?_⟩) (fun z hz ↦ ?_) ?_).trans ?_
  · have := (hφL.isDoublingMeasure hdL).massRadius_pos 0
    positivity
  · have e1 := hK.diag_le z
    rw [covKernel_self, ofReal_re] at e1
    have hC0 : (0 : ℝ) ≤ C := by linarith [hK.one_le]
    calc _ ≤ C * Real.exp (2 * (L * φ z)) * Real.exp (-(L * φ z)) ^ 2 := by gcongr
      _ = C := by
        rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        rw [show 2 * (L * φ z) + ((2 : ℕ) : ℝ) * -(L * φ z) = 0 by push_cast; ring,
          Real.exp_zero, mul_one]
      _ = √C ^ 2 := (Real.sq_sqrt hC0).symm
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rw [(hb3 z).tsum_eq]
    calc Real.exp (-(C₀ * L)) = Real.exp (L * φ z - C₀ * L) * Real.exp (-(L * φ z)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr; exact hh3 z (hR hz)
  · simp only [hS, hup]
    refine (hf z (hR hz)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : Real.exp (-L) ≤ 1 / 2 :=
      (Real.exp_le_exp.2 (neg_le_neg h5)).trans Real.exp_neg_one_lt_half.le
    rw [show -((C₀ + 1) * L) = -(C₀ * L) + -L by ring, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left e2 (Real.exp_nonneg _)).trans_eq (by ring)
  · simp only [hS]
    exact hprob b hB'
  · refine measure_mono_ae ?_
    have hpos : 0 < (covKernel u 0 0).re :=
      lt_of_lt_of_le (mul_pos (inv_pos.2 (by linarith [hK.one_le])) (Real.exp_pos _))
        (hK.le_diag 0)
    filter_upwards [ae_differentiable_gaf hsys ha, ae_gaf_ne_zero hsys ha hpos] with ω o1 o2 o3
    have hne : gaf u a ω ≠ 0 := fun h0 ↦ o2 (by simp [h0])
    have h0 : zeroMeasure (gaf u a ω) (toMeasurable volume U ∩ closedBall 0 R ∩
        {z | gaf u a ω z ≠ 0}) = 0 :=
      (zeroMeasure_eq_zero_iff o1 hne (((measurableSet_toMeasurable _ _).inter
        measurableSet_closedBall).inter
        (o1.continuous.measurable (measurableSet_singleton 0).compl))).2 fun z hz ↦ hz.2
    refine measure_mono_null (fun z hz ↦ ?_) h0
    exact ⟨⟨subset_toMeasurable _ _ hz, hR hz⟩, o3 z hz⟩

/-- The final numerical estimate of the proof of Theorem 1.9. -/
private theorem exists_exp_le_half_mul_pow {c C₀ M K e : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (he : 0 ≤ e) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ,
      (n : ℝ) ≤ K * L ^ e →
        Real.exp (-(C * L ^ (e + 1))) ≤
          1 / 2 * (c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1)) ^ n := by
  have h4M : 0 ≤ Real.log (4 * M) := Real.log_nonneg (by linarith)
  have hK1 : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set E : ℝ := |Real.log c| + 2 * C₀ + 2 * Real.log (4 * M) + Real.log (K + 1) + e with hE
  have : 0 ≤ E := by positivity
  refine ⟨Real.log 2 + K * E + 1, by positivity, fun L hL n hn ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set X : ℝ := Real.log c - 2 * (C₀ * L) - 2 * Real.log (4 * M) - Real.log (n + 1) with hX
  have hbase : c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1) = Real.exp X := by
    have h4 : (0 : ℝ) < 4 * M := by linarith
    rw [hX, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hc, Real.exp_log hn1,
      show 2 * Real.log (4 * M) = ((2 : ℕ) : ℝ) * Real.log (4 * M) by norm_num,
      Real.exp_natCast_mul, Real.exp_log h4,
      show 2 * (C₀ * L) = ((2 : ℕ) : ℝ) * (C₀ * L) by norm_num, Real.exp_natCast_mul,
      Real.exp_neg, div_pow, inv_pow]
    have : Real.exp (C₀ * L) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hbase, hhalf, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log (n + 1) ≤ Real.log (K + 1) + e * L := by
    have h3 : (n : ℝ) + 1 ≤ (K + 1) * L ^ e := by linarith
    refine (Real.log_le_log hn1 h3).trans ?_
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hL0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) he)
  have hXle : -(E * L) ≤ X := by
    have h3 := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ |Real.log c| + 2 * Real.log (4 * M) + Real.log (K + 1) by positivity)
    have h6 := neg_abs_le (Real.log c)
    rw [hX, hE]
    linear_combination h3 + h6 + hlog
  have hnX : -(K * E * L ^ (e + 1)) ≤ n * X := by
    have h3 : (n : ℝ) * (E * L) ≤ K * L ^ e * (E * L) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg (α := ℝ) n)
    rw [Real.rpow_add hL0, Real.rpow_one]
    linear_combination h3 + h6
  have h1 : 1 ≤ L ^ (e + 1) := Real.one_le_rpow hL (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h1 h2
  linear_combination h7 + hnX + h1

/-- **Theorem 1.9 (a)**, lower bound: the exponent `τ` depends only on the doubling constant. -/
theorem exists_exp_neg_rpow_le_measure_hole (Cd : ℝ≥0) : ∃ τ : ℝ, 2 ≤ τ ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (Cs : ℝ) (U : Set ℂ), Bornology.IsBounded U →
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ τ))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨β, hβ, hfar⟩ := tsum_far_le Cd
  obtain ⟨q, hq, hball⟩ := measure_ball_rpow_le Cd
  have hqβ : 0 ≤ q * β := by positivity
  refine ⟨1 + q * β + 1, by linarith, fun φ μ hφ hd Cs U hU ↦ ?_⟩
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  obtain ⟨N, B, hasm⟩ := exists_le_measure_hole.{v} Cd Cs
  obtain ⟨c, C₀, C₂, M, La, hc, hC₀, hC₂, hM, hLa, hasm⟩ := hasm φ μ hφ hd R U hR
  obtain ⟨C₁, Lb, hC₁, -, hf⟩ := hfar φ μ hφ hd N R (C₀ + 1)
  obtain ⟨Lc, -, hm⟩ := tsum_measure_far_le.{v} hφ N B hC₁
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, -, hrad⟩ := hrad μ hμ 0
  -- a threshold after which `ρ_L(0) ≤ C₁`
  obtain ⟨Ld, hLd⟩ := eventually_atTop.1 (eventually_mul_rpow_neg_le C₃ hγ hC₁)
  obtain ⟨A, hA, hmass⟩ := hball μ hμ β hβ C₁
  obtain ⟨C, hC, hnum⟩ := exists_exp_le_half_mul_pow (K := C₂ * A) (e := 1 + q * β) hc hC₀.le hM
    (by positivity) (by positivity)
  refine ⟨C, max (max La Lb) (max Lc (max Ld 1)), hC,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))), fun L hL u hu Ω _ P a ha ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hL
  have hL0 : 0 < L := by linarith
  obtain ⟨K, p, hK, hp, hfin⟩ := hasm L h1 u hu Ω P a ha
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow h5 hβ
  have hC₁L : C₁ ≤ C₁ * L ^ β := le_mul_of_one_le_right hC₁.le hLβ
  have hr : massRadius (scaled L μ) 0 ≤ C₁ * L ^ β :=
    ((hrad L h5 0 (by simp)).2.trans (hLd L h4)).trans hC₁L
  obtain ⟨n, hn, hP⟩ := hfin (C₁ * L ^ β) hr (hf L h2 p K hp hK) fun b hb ↦ by
    refine (tsum_le_tsum fun n ↦ ?_).trans (hm L h3 p hp Ω P a ha b hb)
    split_ifs with g1 g2 g2
    · exact le_rfl
    · exact zero_le
    · exact absurd (g2.trans_le hC₁L) g1
    · exact le_rfl
  refine le_trans (ENNReal.ofReal_le_ofReal (hnum L h5 n ?_)) hP
  refine hn.trans ?_
  rw [scaled, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hL0.le, Real.rpow_add hL0,
    Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass L h5) hL0.le) hC₂.le).trans_eq
    (by ring)

/-- **Theorem 1.9 (b)**, lower bound: if the reproducing kernels have fast `L²` off-diagonal decay,
then the exponent is `2`. -/
theorem exists_exp_neg_sq_le_measure_hole {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (Cs : ℝ) {U : Set ℂ} (hUb : Bornology.IsBounded U) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ 2))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  obtain ⟨N, B, hasm⟩ := exists_le_measure_hole.{v} Cd Cs
  obtain ⟨c, C₀, C₂, M, La, hc, hC₀, hC₂, hM, hLa, hasm⟩ := hasm φ μ hφ hd R U hR
  obtain ⟨C₁, Lb, hC₁, -, hf⟩ := tsum_far_le_of_hasFastDecay hφ hK hfast N R (C₀ + 1)
  obtain ⟨Lc, -, hm⟩ := tsum_measure_far_le.{v} hφ N B hC₁
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, -, hrad⟩ := hrad μ hμ 0
  obtain ⟨Ld, hLd⟩ := eventually_atTop.1 (eventually_mul_rpow_neg_le C₃ hγ hC₁)
  obtain ⟨C, hC, hnum⟩ := exists_exp_le_half_mul_pow (K := C₂ * μ.real (ball 0 C₁)) (e := 1) hc
    hC₀.le hM (mul_nonneg hC₂.le measureReal_nonneg) zero_le_one
  refine ⟨C, max (max La Lb) (max Lc (max Ld 1)), hC,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))), fun L hL u hu Ω _ P a ha ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hL
  have hL0 : 0 < L := by linarith
  obtain ⟨K', p, hK', hp, hfin⟩ := hasm L h1 u hu Ω P a ha
  have hKK : K' = K L :=
    (existsUnique_isFockKernel' (hφ.scaled hL0)).unique hK' (hK L hL0)
  have hr : massRadius (scaled L μ) 0 ≤ C₁ := (hrad L h5 0 (by simp)).2.trans (hLd L h4)
  obtain ⟨n, hn, hP⟩ := hfin C₁ hr (hKK ▸ hf L h2 p hp) (hm L h3 p hp Ω P a ha)
  have h6 : L ^ 2 = L ^ ((1 : ℝ) + 1) := by rw [one_add_one_eq_two, Real.rpow_two]
  rw [h6]
  refine le_trans (ENNReal.ofReal_le_ofReal (hnum L h5 n ?_)) hP
  refine hn.trans_eq ?_
  rw [scaled, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hL0.le, Real.rpow_one]
  ring

end RandomZeros
