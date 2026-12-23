/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import RandomZeros.HoleFrames.Auxiliary

/-!
# Hole probability: the frame elements far from the disc

The sum of the normalized kernels at the points of the frame far from the disc is very small: far
means beyond `C L ^ β` in general, and beyond a fixed radius if the kernels have fast decay.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- The pointwise bound for a point `x` far from the disc: if the normalized kernel at `x` decays
like `e^{-d^ε}` and `d` grows like a power of `|x|/ρ`, then the term of `x` is
exponentially small in `L`. -/
private theorem far_term_le {ν : Measure ℂ} {x z : ℂ}
    {C₁ C₂ C₃ C₆ R cc L MM β γ δ ε ρ₀ wz kz : ℝ} (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₆ : 0 < C₆)
    (hcc : cc = (C₆⁻¹ * ((2 * C₃)⁻¹) ^ δ) ^ ε) (hδ : 0 < δ) (hε : 0 < ε) (hL : 1 ≤ L)
    (hβ : 0 ≤ β) (hβγ : 1 / (δ * ε) - γ ≤ β) (hC₁R : 2 * R ≤ C₁) (hC₁C : 2 * C₃ + 1 ≤ C₁)
    (hC₁M : MM ≤ cc * C₁ ^ (δ * ε)) (hρ₀ : 0 < ρ₀) (hρz : 0 < massRadius ν z) (hzR : ‖z‖ ≤ R)
    (hρzle : massRadius ν z ≤ C₃ * L ^ (-γ)) (hρzC : massRadius ν z ≤ C₃)
    (hfar : 1 * massRadius ν z < dist z x →
      C₆⁻¹ * (dist z x / massRadius ν z) ^ δ ≤ phiDist ν z x) (hkz : 0 ≤ kz) (hwz : 0 ≤ wz)
    (hk : kz * wz ≤ C₂ * Real.exp (-phiDist ν x z ^ ε)) (hx : C₁ * L ^ β ≤ ‖x‖) :
    L * ‖x‖ / ρ₀ * kz * wz ≤ C₂ * L / ρ₀ * Real.exp (-(MM * L / 2)) * 2 *
      (dist x z ^ (1 : ℝ) * Real.exp (-(1 / 2 * phiDist ν x z ^ ε))) := by
  have hL0 : 0 < L := by linarith
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hC₁ : 0 < C₁ := by linarith
  have hcc0 : 0 < cc := by rw [hcc]; positivity
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hpC : C₁ ≤ ‖x‖ := (le_mul_of_one_le_right (by linarith) hLβ).trans hx
  have hdist : ‖x‖ / 2 ≤ dist z x := by
    rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le x z]
  have hd1 : 1 * massRadius ν z < dist z x := by linarith
  have h1 := hfar hd1
  set D := phiDist ν z x with hD
  have : 0 ≤ D := phiDist_nonneg ..
  have hbase : (2 * C₃)⁻¹ * (‖x‖ * L ^ γ) ≤ dist z x / massRadius ν z := by
    rw [le_div_iff₀ hρz]
    refine le_trans ?_ hdist
    have h2 : L ^ γ * massRadius ν z ≤ C₃ := by
      have h3 := mul_le_mul_of_nonneg_left hρzle (Real.rpow_nonneg hL0.le γ)
      rw [mul_left_comm, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero,
        mul_one] at h3
      exact h3
    calc (2 * C₃)⁻¹ * (‖x‖ * L ^ γ) * massRadius ν z
        = (2 * C₃)⁻¹ * ‖x‖ * (L ^ γ * massRadius ν z) := by ring
      _ ≤ (2 * C₃)⁻¹ * ‖x‖ * C₃ := by gcongr
      _ = _ := by field_simp
  have hbig : C₁ ^ (δ * ε) * L ≤ (‖x‖ * L ^ γ) ^ (δ * ε) := by
    have h2 : C₁ * L ^ (β + γ) ≤ ‖x‖ * L ^ γ := by
      rw [Real.rpow_add hL0, ← mul_assoc]
      gcongr
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h2 hδε.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0.le]
    gcongr
    refine (Real.rpow_one L).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL ?_)
    have h3 : 1 / (δ * ε) ≤ β + γ := by linarith
    rwa [div_le_iff₀ hδε] at h3
  have hDM : MM * L ≤ D ^ ε := by
    have h2 : C₆⁻¹ * ((2 * C₃)⁻¹ * (‖x‖ * L ^ γ)) ^ δ ≤ D := by
      refine le_trans ?_ h1
      gcongr
    have h3 := Real.rpow_le_rpow (by positivity) h2 hε.le
    have e : C₆⁻¹ * ((2 * C₃)⁻¹ * (‖x‖ * L ^ γ)) ^ δ =
        C₆⁻¹ * ((2 * C₃)⁻¹) ^ δ * (‖x‖ * L ^ γ) ^ δ := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    rw [e, Real.mul_rpow (by positivity) (by positivity), ← hcc,
      ← Real.rpow_mul (by positivity)] at h3
    refine le_trans ?_ h3
    calc MM * L ≤ cc * C₁ ^ (δ * ε) * L := by gcongr
      _ = cc * (C₁ ^ (δ * ε) * L) := by ring
      _ ≤ _ := by gcongr
  rw [phiDist_comm, ← hD] at hk
  have hexp : Real.exp (-D ^ ε) ≤ Real.exp (-(MM * L / 2)) * Real.exp (-(1 / 2 * D ^ ε)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hpd : ‖x‖ ≤ 2 * dist x z := by rw [dist_comm]; linarith
  rw [Real.rpow_one, phiDist_comm, ← hD]
  calc L * ‖x‖ / ρ₀ * kz * wz
      = L / ρ₀ * ‖x‖ * (kz * wz) := by ring
    _ ≤ L / ρ₀ * (2 * dist x z) *
          (C₂ * (Real.exp (-(MM * L / 2)) * Real.exp (-(1 / 2 * D ^ ε)))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpd (by positivity))
          (hk.trans (mul_le_mul_of_nonneg_left hexp hC₂.le)) (by positivity) (by positivity)
    _ = _ := by ring

/-- A polynomial factor in `L` is absorbed by an exponential one. -/
private theorem mul_rpow_mul_exp_le {K γ C M L : ℝ} (hK : 0 < K) (hγ : 0 ≤ γ) (hL : 1 ≤ L)
    (hM : M = 2 * (K + 1 + γ + |C|)) :
    K * (L * L ^ γ) * Real.exp (-(M * L / 2)) ≤ Real.exp (-(C * L)) := by
  have hL0 : 0 < L := by linarith
  have h3 : K ≤ Real.exp (K * L) :=
    (le_mul_of_one_le_right hK.le hL).trans (by linarith [Real.add_one_le_exp (K * L)])
  have h4 : L * L ^ γ ≤ Real.exp ((1 + γ) * L) := by
    have h5 : L * L ^ γ = L ^ (1 + γ) := by rw [Real.rpow_add hL0, Real.rpow_one]
    rw [h5, Real.rpow_def_of_pos hL0, Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (by positivity) (Real.exp_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hM]
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le
  linear_combination h6

/-- The sum of the elements of the frame far from the disc is very small. -/
theorem tsum_far_le (Cd : ℝ≥0) : ∃ β : ℝ, 0 ≤ β ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (N : ℕ) (R C₀ : ℝ), ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (p : ℕ → ℂ) (K : ℂ → ℂ → ℂ), HasBoundedCount (scaled L μ) p N →
      IsFockKernel (fun z ↦ L * φ z) (scaled L μ) K → ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ * L ^ β then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 * ‖normalizedKernel K (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤ ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  obtain ⟨C₂, ε, hC₂, hε, -, hup⟩ := norm_normalizedKernel_le Cd
  obtain ⟨δ, hδ, -, hfar⟩ := lemma2_6_far Cd
  obtain ⟨C₆, hC₆, hfar⟩ := hfar 1 one_pos
  obtain ⟨γ, γ', hγ, hγ', hrad⟩ := massRadius_scaled_bounds Cd
  have hδε : 0 < δ * ε := mul_pos hδ hε
  refine ⟨max 0 (1 / (δ * ε) - γ), le_max_left _ _, fun φ μ hφ hd N R C₀ ↦ ?_⟩
  set β : ℝ := max 0 (1 / (δ * ε) - γ)
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ |R|
  obtain ⟨C₇, hC₇, hsum⟩ := tsum_exp_phiDist_le Cd (ε := ε) (c := 1 / 2) (k := 1) hε
    (by norm_num) zero_le_one N
  set cc : ℝ := (C₆⁻¹ * ((2 * C₃)⁻¹) ^ δ) ^ ε with hcc
  have hcc0 : 0 < cc := by positivity
  set KK : ℝ := 2 * C₂ * C₇ * C₃ ^ 2 with hKK
  have hKK0 : 0 < KK := by positivity
  set MM : ℝ := 2 * (KK + 1 + γ' + |C₀|) with hMM
  have : 0 < MM := by positivity
  set C₁ : ℝ := max (max 1 (2 * |R|)) (max (2 * C₃ + 1) ((MM / cc) ^ (1 / (δ * ε))))
  have : 1 ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁R : 2 * |R| ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁C : 2 * C₃ + 1 ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁M : MM ≤ cc * C₁ ^ (δ * ε) := by
    have h1 : (MM / cc) ^ (1 / (δ * ε)) ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδε.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδε.ne', Real.rpow_one,
      div_le_iff₀' hcc0] at h2
    exact h2
  refine ⟨C₁, 1, by linarith, le_rfl, fun L hL p K hp hK z hz ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hμL := hφL.isDoublingMeasure hdL
  have hzR : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
  set ρ₀ := massRadius (scaled L μ) 0
  set ρz := massRadius (scaled L μ) z
  have hρ₀ : 0 < ρ₀ := hμL.massRadius_pos 0
  have hρz : 0 < ρz := hμL.massRadius_pos z
  have hz' := hrad L hL z (mem_closedBall_zero_iff.2 hzR)
  have h0' := hrad L hL 0 (by simp)
  have hρzle : ρz ≤ C₃ * L ^ (-γ) := hz'.2
  have hρzC : ρz ≤ C₃ := hρzle.trans (mul_le_of_le_one_right hC₃.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)))
  have hratio : ρz / ρ₀ ≤ C₃ ^ 2 * L ^ γ' := by
    have h1 : C₃⁻¹ * L ^ (-γ') ≤ ρ₀ := h0'.1
    have h2 : ρz ≤ C₃ := hρzC
    rw [div_le_iff₀ hρ₀]
    have h3 : 1 ≤ C₃ * L ^ γ' * ρ₀ := by
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₃ * L ^ γ' by positivity)
      rw [Real.rpow_neg hL0.le] at h4
      have h5 : C₃ * L ^ γ' * (C₃⁻¹ * (L ^ γ')⁻¹) = 1 := by
        have : L ^ γ' ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
        field_simp
      rwa [h5] at h4
    calc ρz ≤ C₃ * 1 := by rwa [mul_one]
      _ ≤ C₃ * (C₃ * L ^ γ' * ρ₀) := by gcongr
      _ = _ := by ring
  -- one term
  set E : ℝ := C₂ * L / ρ₀ * Real.exp (-(MM * L / 2)) * 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ n, C₁ * L ^ β ≤ ‖p n‖ →
      L * ‖p n‖ / ρ₀ * ‖normalizedKernel K (p n) z‖ * Real.exp (-(L * φ z)) ≤
        E * (dist (p n) z ^ (1 : ℝ) *
          Real.exp (-(1 / 2 * phiDist (scaled L μ) (p n) z ^ ε))) := by
    intro n hn
    refine far_term_le (R := |R|) hC₂ hC₃ hC₆ hcc hδ hε hL (le_max_left _ _) (le_max_right _ _)
      hC₁R hC₁C hC₁M hρ₀ hρz hzR hρzle hρzC (fun h ↦ (hfar _ hμL z (p n) h).1) (norm_nonneg _)
      (Real.exp_nonneg _) ?_ hn
    refine (mul_le_mul_of_nonneg_right (hup _ _ hφL hdL K hK (p n) z) (Real.exp_nonneg _)).trans_eq
      ?_
    rw [Real.exp_neg (L * φ z), phiDist_comm]
    field_simp
  have hsum' := hsum _ hμL ℕ p hp z
  rw [Real.rpow_one] at hsum'
  refine (tsum_le_tsum (g := fun n ↦ ENNReal.ofReal E *
    ENNReal.ofReal (dist (p n) z ^ (1 : ℝ) *
      Real.exp (-(1 / 2 * phiDist (scaled L μ) (p n) z ^ ε)))) fun n ↦ ?_).trans ?_
  · split_ifs with h
    · exact zero_le
    · dsimp only
      rw [← ENNReal.ofReal_mul hE0]
      exact ENNReal.ofReal_le_ofReal (hterm n (not_lt.1 h))
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hsum' _).trans ?_
  rw [← ENNReal.ofReal_mul hE0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : E * (C₇ * ρz) ≤ KK * (L * L ^ γ') * Real.exp (-(MM * L / 2)) := by
    have h2 : E * (C₇ * ρz) = 2 * C₂ * C₇ * L * (ρz / ρ₀) * Real.exp (-(MM * L / 2)) := by
      rw [hE]; ring
    rw [h2, hKK]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
  exact h1.trans (mul_rpow_mul_exp_le hKK0 hγ'.le hL hMM)

/-- If the kernel of `F²_φ` is small outside `D^{R'}(0)` (for the measure `ν`), then the normalized
kernels at the points far from the origin are small at `z`. -/
private theorem norm_normalizedKernel_le_of_tail {φ : ℂ → ℝ} {μ ν : Measure ℂ} {C₄ C₅ D₀ L R' : ℝ}
    {K : ℂ → ℂ → ℂ} {z w : ℂ} (hC₄ : 1 ≤ C₄) (hC₅ : 0 < C₅)
    (hdiag : ∀ u : ℕ → ℂ → ℂ, IsFockExpansion (fun z ↦ L * φ z) μ u 1 → ∀ x,
      (Summable fun n ↦ ‖u n x‖ ^ 2) ∧
        C₄⁻¹ * Real.exp (2 * (L * φ x)) ≤ (covKernel u x x).re ∧
          (covKernel u x x).re ≤ C₄ * Real.exp (2 * (L * φ x)))
    (hsub : ∀ (f : ℂ → ℂ) (x : ℂ), DifferentiableOn ℂ f (rhoBall μ x (1 / 4)) →
      ENNReal.ofReal (‖f x‖ * Real.exp (-(L * φ x))) ^ (2 : ℝ) ≤
        ENNReal.ofReal C₅ * ∫⁻ ζ in rhoBall μ x (1 / 4),
          ENNReal.ofReal (‖f ζ‖ * Real.exp (-(L * φ ζ))) ^ (2 : ℝ) ∂sigmaMeasure μ)
    (hφL : IsDoublingWeight (fun z ↦ L * φ z) μ) (hKL : IsFockKernel (fun z ↦ L * φ z) μ K)
    (hρL1 : massRadius μ 0 ≤ 1) (hw1 : 1 ≤ ‖w‖) (hwR : 2 * (R' * massRadius ν 0) ≤ ‖w‖)
    (htail : ENNReal.ofReal (Real.exp (-2 * (L * φ z))) *
      ∫⁻ ζ in (rhoBall ν 0 R')ᶜ, ENNReal.ofReal (‖K z ζ‖ ^ 2 * Real.exp (-2 * (L * φ ζ)))
        ∂sigmaMeasure μ ≤ ENNReal.ofReal (Real.exp (-((2 * D₀ + 4) * L)))) :
    ‖normalizedKernel K w z‖ * Real.exp (-(L * φ z)) ≤
      √(C₄ * C₅) * Real.exp (-((D₀ + 2) * L)) := by
  obtain ⟨e, he⟩ := exists_isFockBasis' hφL
  have hcov := he.covKernel_eq hφL hKL
  obtain ⟨-, hlow, -⟩ := hdiag e (he.isFockExpansion hφL) w
  rw [hcov] at hlow
  have h00 : ‖K w w‖ = (K w w).re := by
    rw [hKL.self_eq w, ofReal_re, Complex.norm_real, Real.norm_of_nonneg (fockNormSq_nonneg ..)]
  have hdisc : rhoBall μ w (1 / 4) ⊆ (rhoBall ν 0 R')ᶜ := by
    intro ζ hζ hζ'
    rw [rhoBall, mem_ball] at hζ
    rw [rhoBall, mem_ball, dist_zero_right] at hζ'
    have h6 : massRadius μ w ≤ massRadius μ 0 + dist w 0 :=
      massRadius_le_add_dist _ _ _
    rw [dist_zero_right] at h6
    have h7 := norm_sub_norm_le w ζ
    rw [← dist_eq_norm, dist_comm] at h7
    linarith
  have hmv := hsub (fun ζ ↦ K ζ z) w
    (hKL.memFockSpace z).1.differentiableOn
  have hsym : ∀ x y, ‖K x y‖ = ‖K y x‖ := fun x y ↦ by
    rw [← hKL.conj_symm x y, RCLike.norm_conj]
  have hsq : ∀ x y : ℝ, 0 ≤ x →
      ENNReal.ofReal (x * Real.exp y) ^ (2 : ℝ) =
        ENNReal.ofReal (x ^ 2 * Real.exp (2 * y)) := by
    intro x y hx
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two, mul_pow,
      ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hint : ∫⁻ ζ in rhoBall μ w (1 / 4),
      ENNReal.ofReal (‖K ζ z‖ * Real.exp (-(L * φ ζ))) ^ (2 : ℝ) ∂sigmaMeasure μ ≤
      ∫⁻ ζ in (rhoBall ν 0 R')ᶜ, ENNReal.ofReal (‖K z ζ‖ ^ 2 * Real.exp (-2 * (L * φ ζ)))
        ∂sigmaMeasure μ := by
    refine (lintegral_mono_set hdisc).trans (lintegral_mono fun ζ ↦ ?_)
    rw [hsq _ _ (norm_nonneg _), hsym, mul_neg, neg_mul]
  have htot : ENNReal.ofReal ((‖K w z‖ * Real.exp (-(L * φ w))) ^ 2 *
      Real.exp (-2 * (L * φ z))) ≤
      ENNReal.ofReal (C₅ * Real.exp (-((2 * D₀ + 4) * L))) := by
    have h6 := htail
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
      ← ENNReal.rpow_two, ENNReal.ofReal_mul (hC₅.le), mul_comm]
    refine (mul_le_mul_right (hmv.trans (mul_le_mul_right hint _)) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right h6 _
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), hsym] at htot
  have h8 : 0 < (K w w).re := lt_of_lt_of_le (mul_pos (inv_pos.2 (by linarith))
    (Real.exp_pos _)) hlow
  have hinv : (K w w).re⁻¹ ≤ C₄ * Real.exp (-(2 * (L * φ w))) := by
    have := inv_anti₀ (mul_pos (inv_pos.2 (by linarith)) (Real.exp_pos _)) hlow
    rwa [mul_inv, inv_inv, ← Real.exp_neg] at this
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have hlhs : (‖normalizedKernel K w z‖ * Real.exp (-(L * φ z))) ^ 2 =
      ‖K z w‖ ^ 2 * (K w w).re⁻¹ * Real.exp (-2 * (L * φ z)) := by
    rw [normalizedKernel, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), h00, mul_pow, div_pow, Real.sq_sqrt h8.le,
      ← Real.exp_natCast_mul, div_eq_mul_inv, Nat.cast_ofNat, mul_neg, neg_mul]
  rw [hlhs, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  have h9 : Real.exp (-(2 * (L * φ w))) = Real.exp (-(L * φ w)) ^ 2 := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_neg]
  have h10 : ((2 : ℕ) : ℝ) * -((D₀ + 2) * L) = -((2 * D₀ + 4) * L) := by push_cast; ring
  rw [h9, h10]
  calc ‖K z w‖ ^ 2 * (C₄ * Real.exp (-(L * φ w)) ^ 2) * Real.exp (-2 * (L * φ z))
      = C₄ * ((‖K z w‖ * Real.exp (-(L * φ w))) ^ 2 * Real.exp (-2 * (L * φ z))) := by ring
    _ ≤ C₄ * (C₅ * Real.exp (-((2 * D₀ + 4) * L))) := by
        exact mul_le_mul_of_nonneg_left htot (by linarith)
    _ = _ := by ring

/-- If the terms with `r₁ ≤ |pₙ| < r₂` are at most `V` and the finite set `F` contains the indices
with `|pₙ| < r₂`, then the sum beyond `r₁` is at most the sum beyond `r₂` plus `|F| V`. -/
private theorem tsum_ite_norm_lt_le {p : ℕ → ℂ} {f : ℕ → ℝ≥0∞} {r₁ r₂ : ℝ} {V : ℝ≥0∞}
    {F : Finset ℕ} (hF : ∀ n, n ∈ F ↔ ‖p n‖ < r₂) (hf : ∀ n, r₁ ≤ ‖p n‖ → ‖p n‖ < r₂ → f n ≤ V) :
    ∑' n, (if ‖p n‖ < r₁ then 0 else f n) ≤
      (∑' n, (if ‖p n‖ < r₂ then 0 else f n)) + F.card * V := by
  have hsplit : ∀ n, (if ‖p n‖ < r₁ then 0 else f n) ≤
      (if ‖p n‖ < r₂ then 0 else f n) + (F : Set ℕ).indicator (fun _ ↦ V) n := by
    intro n
    split_ifs with g1 g2 g2
    · exact zero_le
    · exact zero_le
    · rw [zero_add, indicator_of_mem (Finset.mem_coe.2 ((hF n).2 g2))]
      exact hf n (not_lt.1 g1) g2
    · exact le_self_add
  refine (tsum_le_tsum hsplit).trans_eq ?_
  rw [tsum_add, tsum_eq_sum (s := F) (f := (F : Set ℕ).indicator fun _ ↦ V)
      fun n hn ↦ indicator_of_notMem (by simpa using hn) _,
    Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (Finset.mem_coe.2 hn) _,
    Finset.sum_const, nsmul_eq_mul]

/-- `2 e^{-(D + 1) L} ≤ e^{-C L}` for `L ≥ 1` and `C ≤ D`. -/
private theorem exp_neg_add_exp_neg_le {C D L : ℝ} (hL : 1 ≤ L) (hC : C ≤ D) :
    Real.exp (-((D + 1) * L)) + Real.exp (-((D + 1) * L)) ≤ Real.exp (-(C * L)) := by
  have h10 : Real.exp (-L) ≤ 1 / 2 :=
    (Real.exp_le_exp.2 (neg_le_neg hL)).trans Real.exp_neg_one_lt_half.le
  have h12 : Real.exp (-((D + 1) * L)) = Real.exp (-(D * L)) * Real.exp (-L) := by
    rw [← Real.exp_add]; ring_nf
  have h13 : Real.exp (-(D * L)) ≤ Real.exp (-(C * L)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hC (by linarith)))
  refine le_trans ?_ h13
  have h14 := mul_le_mul_of_nonneg_left h10 (Real.exp_nonneg (-(D * L)))
  linarith

/-- The thresholds on `L` in the proof of `tsum_far_le_of_hasFastDecay`. -/
private theorem eventually_thresholds (C W ex L₁ L₂ : ℝ) {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, L₁ ≤ L ∧ L₂ ≤ L ∧ C * L ^ (-γ) ≤ r ∧
      W * (L ^ ex * Real.exp (-(1 * L))) ≤ 1 ∧ 1 ≤ L := by
  refine (eventually_ge_atTop _).and (.and (eventually_ge_atTop _) (.and
    (eventually_mul_rpow_neg_le C hγ hr) (.and ?_ (eventually_ge_atTop _))))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ex 1 one_pos).const_mul W
  simp only [neg_mul, mul_zero] at h
  exact (h.eventually_lt_const one_pos).mono fun _ h ↦ h.le

/-- The disc `closedBall 0 R` is contained in `D^{|R| / ρ(0) + 1}(0)`. -/
private theorem closedBall_subset_rhoBall_zero {μ : Measure ℂ} {R : ℝ} {z : ℂ}
    (hρ : 0 < massRadius μ 0) (hz : z ∈ closedBall (0 : ℂ) R) :
    z ∈ rhoBall μ 0 (|R| / massRadius μ 0 + 1) := by
  rw [rhoBall, mem_ball]
  have h6 : (|R| / massRadius μ 0 + 1) * massRadius μ 0 = |R| + massRadius μ 0 := by field_simp
  have h7 := (mem_closedBall.1 hz).trans (le_abs_self R)
  linarith

/-- The same with fast decay: a disc of fixed radius is enough. -/
theorem tsum_far_le_of_hasFastDecay {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (N : ℕ) (R C₀ : ℝ) : ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ, HasBoundedCount (scaled L μ) p N →
      ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 *
          ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)))) ≤
        ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨β, hβ, hfar⟩ := tsum_far_le Cd
  obtain ⟨C₄, hC₄, hdiag⟩ := covKernel_self_bounds Cd 1
  obtain ⟨C₅, hC₅, hsub⟩ := lemma19a_pow Cd (1 / 4) (by norm_num) 2 one_le_two
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨Cc, hCc, hcount⟩ := encard_mem_ball_le Cd N
  obtain ⟨q, -, hball⟩ := measure_ball_rpow_le Cd
  have hμ := hφ.isDoublingMeasure hd
  set D₀ : ℝ := max C₀ 0
  have hD₀0 : 0 ≤ D₀ := le_max_right _ _
  obtain ⟨C₁', L₁, hC₁', hL₁, hbig⟩ := hfar φ μ hφ hd N R (D₀ + 1)
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ 0
  have hρ := hμ.massRadius_pos 0
  set r : ℝ := |R| / massRadius μ 0 + 1
  have hr0 : 0 < r := by positivity
  obtain ⟨R', L₂, -, -, hfast'⟩ := hfast (2 * D₀ + 4) r (by linarith) hr0 0
  set C₁ : ℝ := max 1 (2 * (R' * massRadius μ 0))
  obtain ⟨A, hA, hmass⟩ := hball μ hμ β hβ C₁'
  set W : ℝ := Cc * A * C₁' * C₃ * √(C₄ * C₅) with hW
  have : 0 ≤ W := by positivity
  set ex : ℝ := 2 + q * β + β + γ' with hex
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (eventually_thresholds C₃ W ex L₁ L₂ hγ (lt_min one_pos hC₁'))
  refine ⟨C₁, max L₀ 1, lt_of_lt_of_le one_pos (le_max_left _ _), le_max_right _ _,
    fun L hL p hp z hz ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hμL := hφL.isDoublingMeasure hdL
  have hKL := hK L hL0
  set ρL := massRadius (scaled L μ) 0
  have hρL : 0 < ρL := hμL.massRadius_pos 0
  have h0' := hrad L h5 0 (by simp)
  have hρLle : ρL ≤ min 1 C₁' := h0'.2.trans h3
  have hρL1 : ρL ≤ 1 := hρLle.trans (min_le_left _ _)
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow h5 hβ
  have hzr : z ∈ rhoBall μ 0 r := closedBall_subset_rhoBall_zero hρ hz
  -- the terms at moderate distance
  set τ : ℝ := √(C₄ * C₅) * Real.exp (-((D₀ + 2) * L)) with hτ
  have hmid : ∀ n, C₁ ≤ ‖p n‖ →
      ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)) ≤ τ := fun n hn ↦
    norm_normalizedKernel_le_of_tail hC₄ hC₅ (hdiag _ _ hφL hdL) (hsub _ _ hφL hdL) hφL hKL
      hρL1 ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) (hfast' L h2 z hzr)
  -- the sum over them
  have hR₁ : ρL ≤ C₁' * L ^ β :=
    (hρLle.trans (min_le_right _ _)).trans (le_mul_of_one_le_right hC₁'.le hLβ)
  obtain ⟨hfin, hcard⟩ := hcount _ hμL ℕ p hp 0 _ hR₁
  set V : ℝ := L * (C₁' * L ^ β) * (C₃ * L ^ γ') * τ with hV
  have hV0 : 0 ≤ V := by positivity
  set F := hfin.toFinset with hF
  have hFcard : (F.card : ℝ) ≤ Cc * (L * (A * L ^ (q * β))) := by
    rw [hF, ← ncard_eq_toFinset_card _ hfin]
    refine hcard.trans (mul_le_mul_of_nonneg_left ?_ hCc.le)
    rw [scaled, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hL0.le]
    exact mul_le_mul_of_nonneg_left (hmass L h5) hL0.le
  have hterm : ∀ n, C₁ ≤ ‖p n‖ → ‖p n‖ < C₁' * L ^ β →
      L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)) ≤ V := by
    intro n hn hn'
    have h6 : ρL⁻¹ ≤ C₃ * L ^ γ' := by
      have h7 : C₃⁻¹ * L ^ (-γ') ≤ ρL := h0'.1
      have h8 := inv_anti₀ (mul_pos (inv_pos.2 hC₃) (Real.rpow_pos_of_pos hL0 _)) h7
      rwa [mul_inv, inv_inv, Real.rpow_neg hL0.le, inv_inv] at h8
    calc L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z))
        = L * ‖p n‖ * ρL⁻¹ *
            (‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z))) := by ring
      _ ≤ L * (C₁' * L ^ β) * (C₃ * L ^ γ') * τ := by
          gcongr
          exact hmid n hn
  have hmemF : ∀ n, n ∈ F ↔ ‖p n‖ < C₁' * L ^ β := fun n ↦ by simp [hF]
  refine (tsum_ite_norm_lt_le (V := ENNReal.ofReal V) hmemF
    fun n hn hn' ↦ ENNReal.ofReal_le_ofReal (hterm n hn hn')).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add_left (hbig L h1 p (K L) hp hKL z hz) _).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmidsum : (F.card : ℝ) * V ≤ Real.exp (-((D₀ + 1) * L)) := by
    have h6 : (F.card : ℝ) * V ≤ Cc * (L * (A * L ^ (q * β))) * V :=
      mul_le_mul_of_nonneg_right hFcard hV0
    have h7 : L ^ ex = L * L * L ^ (q * β) * L ^ β * L ^ γ' := by
      rw [hex, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two, sq]
    have h8 : Cc * (L * (A * L ^ (q * β))) * V =
        W * (L ^ ex * Real.exp (-(1 * L))) * Real.exp (-((D₀ + 1) * L)) := by
      have h9 : Real.exp (-((D₀ + 2) * L)) =
          Real.exp (-(1 * L)) * Real.exp (-((D₀ + 1) * L)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hV, hτ, hW, h7, h9]
      ring
    exact h6.trans (h8.trans_le (mul_le_of_le_one_left (Real.exp_nonneg _) h4))
  exact (add_le_add le_rfl hmidsum).trans (exp_neg_add_exp_neg_le h5 (le_max_left _ _))

end RandomZeros
