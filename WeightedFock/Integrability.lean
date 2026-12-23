/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Metric
public import MarcoMassanedaOrtega.Integrals
public import TauCeti.MeasureTheory.Integral.SchurTest
import AnalysisToolkit.Complex.Polar

/-!
# Integrals of `exp(-d_φ^ε)` (Lemma 2.7) and of the solution kernels

This file proves Lemma 2.7 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman
kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910, and the properties of
the operators whose kernels satisfy the estimate of Theorem 1.2 (`HasKernelBound`).

* `exp_neg_phiDist_le`: `exp(-c d_φ^ε)` decays faster than any power of `1 + |z - ζ|/ρ(z)`,
  by the global lower estimate of `d_φ`; with the comparison of `ρ` at two points,
  `massRadius_rpow_mul_exp_le` moves a power of `ρ` from one point to the other.
* `lemma2_7`, `lemma2_7_tail`: the decay reduces the integrals for `dμ` and for `ρ⁻² dm` to those of
  negative powers of `1 + |z - ζ|/ρ(ζ)`.
* `lintegral_kernel_le`: the integrals of `|G(z, ζ)| / min (ρ z) (ρ ζ)` in each variable are
  bounded: near the diagonal by `lintegral_ball_inv_dist_le`, away from it by Lemma 2.7.
* `eLpNorm_kernelOp_le`: the `L^p` estimate, `1 ≤ p ≤ ∞`, by Schur's test (the paper interpolates
  between `L¹` and `L^∞`).
* `integrable_kernelOp`: `kernelOp φ G f` is defined almost everywhere and locally integrable for
  every admissible `f`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `(1 + x)^s exp(-c x^ε)` is bounded on `x ≥ 0`. -/
private theorem exists_one_add_rpow_mul_exp_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ s * Real.exp (-(c * x ^ ε)) ≤ K := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s / ε)
  refine ⟨2 ^ s * (1 + n.factorial / c ^ n), by positivity, fun x hx ↦ ?_⟩
  set y := x ^ ε with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx _
  have h1 : (1 + x) ^ s ≤ 2 ^ s * (1 + y ^ n) := by
    rcases le_or_gt x 1 with h | h
    · calc (1 + x) ^ s ≤ 2 ^ s := by gcongr; linarith
        _ ≤ 2 ^ s * (1 + y ^ n) :=
            le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have h2 : x ^ s ≤ y ^ n := by
        rw [hy, ← Real.rpow_mul_natCast hx]
        refine Real.rpow_le_rpow_of_exponent_le h.le ?_
        rw [div_le_iff₀ hε] at hn
        linarith
      calc (1 + x) ^ s ≤ (2 * x) ^ s := by gcongr; linarith
        _ = 2 ^ s * x ^ s := Real.mul_rpow (by norm_num) hx
        _ ≤ 2 ^ s * (1 + y ^ n) := by gcongr; linarith
  have h3 : y ^ n * Real.exp (-(c * y)) ≤ n.factorial / c ^ n := by
    have := Real.pow_div_factorial_le_exp (c * y) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have h4 : Real.exp (-(c * y)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc (1 + x) ^ s * Real.exp (-(c * y))
      ≤ 2 ^ s * (1 + y ^ n) * Real.exp (-(c * y)) := by gcongr
    _ = 2 ^ s * (Real.exp (-(c * y)) + y ^ n * Real.exp (-(c * y))) := by ring
    _ ≤ 2 ^ s * (1 + n.factorial / c ^ n) := by gcongr

/-- `exp(-c d_φ^ε)` decays faster than any power of `1 + |z - ζ|/ρ(z)`, and also of
`1 + |z - ζ|/ρ(ζ)`. -/
theorem exp_neg_phiDist_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (m : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤ C * (1 + qdist μ z ζ) ^ (-m) ∧
        Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤ C * (1 + qdist μ ζ z) ^ (-m) := by
  obtain ⟨A, δ, hA, hδ, -, hg⟩ := phiDist_global Cd
  set t : ℝ := max m 0 / δ with ht
  have ht0 : 0 ≤ t := div_nonneg (le_max_right _ _) hδ.le
  obtain ⟨K, hK, hKb⟩ := exists_one_add_rpow_mul_exp_le hε hc ht0
  refine ⟨A ^ t * K, by positivity, fun μ hμ z ζ ↦ ?_⟩
  have key : ∀ a b : ℂ,
      Real.exp (-(c * phiDist μ a b ^ ε)) ≤ A ^ t * K * (1 + qdist μ a b) ^ (-m) := by
    intro a b
    have hq : 0 ≤ qdist μ a b := qdist_nonneg μ a b
    have hd := phiDist_nonneg μ a b
    have h1 : (1 + qdist μ a b) ^ m ≤ A ^ t * (1 + phiDist μ a b) ^ t := by
      calc (1 + qdist μ a b) ^ m ≤ (1 + qdist μ a b) ^ max m 0 :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
        _ = ((1 + qdist μ a b) ^ δ) ^ t := by
            rw [← Real.rpow_mul (by linarith), ht, mul_div_cancel₀ _ hδ.ne']
        _ ≤ (A * (1 + phiDist μ a b)) ^ t := by
            gcongr
            exact (hg μ hμ a b).1
        _ = A ^ t * (1 + phiDist μ a b) ^ t := Real.mul_rpow (by linarith) (by linarith)
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc Real.exp (-(c * phiDist μ a b ^ ε)) * (1 + qdist μ a b) ^ m
        ≤ Real.exp (-(c * phiDist μ a b ^ ε)) * (A ^ t * (1 + phiDist μ a b) ^ t) := by gcongr
      _ = A ^ t * ((1 + phiDist μ a b) ^ t * Real.exp (-(c * phiDist μ a b ^ ε))) := by ring
      _ ≤ A ^ t * K := by
          gcongr
          exact hKb _ hd
  refine ⟨key z ζ, ?_⟩
  rw [phiDist_comm]
  exact key ζ z

/-- A power of `ρ` can be moved from one point to the other at the cost of half of the exponent of
the exponential. -/
theorem massRadius_rpow_mul_exp_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      massRadius μ ζ ^ s * Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤
        C * massRadius μ z ^ s * Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) := by
  obtain ⟨A, δ, η, hA, -, -, -, hcomp⟩ := massRadius_comparison Cd
  set a : ℝ := max (1 - δ) η
  obtain ⟨K, hK, hKb⟩ := exp_neg_phiDist_le Cd hε (half_pos hc) (a * |s|)
  refine ⟨A ^ |s| * K, by positivity, fun μ hμ z ζ ↦ ?_⟩
  have hz := hμ.massRadius_pos z
  have hζ := hμ.massRadius_pos ζ
  have hq : 0 ≤ qdist μ z ζ := qdist_nonneg μ z ζ
  have h1 : 1 ≤ 1 + qdist μ z ζ := by linarith
  have hρ : massRadius μ ζ ^ s ≤
      A ^ |s| * massRadius μ z ^ s * (1 + qdist μ z ζ) ^ (a * |s|) := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      calc massRadius μ ζ ^ s
          ≤ (A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ)) ^ s :=
            Real.rpow_le_rpow hζ.le (hcomp μ hμ z ζ).1 hs
        _ = A ^ s * massRadius μ z ^ s * (1 + qdist μ z ζ) ^ ((1 - δ) * s) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hz.le, ← Real.rpow_mul (by positivity)]
        _ ≤ _ := by
            gcongr
            exact le_max_left _ _
    · rw [abs_of_neg hs]
      have h2 : massRadius μ z / (A * (1 + qdist μ z ζ) ^ η) ≤ massRadius μ ζ := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(hcomp μ hμ z ζ).2]
      calc massRadius μ ζ ^ s
          ≤ (massRadius μ z / (A * (1 + qdist μ z ζ) ^ η)) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le
        _ = A ^ (-s) * massRadius μ z ^ s * (1 + qdist μ z ζ) ^ (η * -s) := by
            rw [Real.div_rpow hz.le (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              Real.rpow_neg (by positivity), mul_neg, Real.rpow_neg (by positivity),
              div_eq_mul_inv, mul_inv]
            ring
        _ ≤ _ := by
            gcongr
            · linarith
            · exact le_max_right _ _
  have he : Real.exp (-(c * phiDist μ z ζ ^ ε)) =
      Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) * Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) := by
    rw [← Real.exp_add]
    ring_nf
  have hcancel : (1 + qdist μ z ζ) ^ (a * |s|) * (1 + qdist μ z ζ) ^ (-(a * |s|)) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  rw [he]
  calc massRadius μ ζ ^ s * (Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) *
        Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)))
      ≤ A ^ |s| * massRadius μ z ^ s * (1 + qdist μ z ζ) ^ (a * |s|) *
          (K * (1 + qdist μ z ζ) ^ (-(a * |s|)) *
            Real.exp (-(c / 2 * phiDist μ z ζ ^ ε))) := by
        gcongr
        exact (hKb μ hμ z ζ).1
    _ = A ^ |s| * K * massRadius μ z ^ s * Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) *
          ((1 + qdist μ z ζ) ^ (a * |s|) * (1 + qdist μ z ζ) ^ (-(a * |s|))) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- The pointwise bound of the integrand of Lemma 2.7. -/
private theorem dist_rpow_mul_exp_le {μ : Measure ℂ} {z ζ : ℂ} {k m K E : ℝ} (hk : 0 ≤ k)
    (hρ : 0 < massRadius μ ζ) (hE : E ≤ K * (1 + qdist μ ζ z) ^ (-(m + k)))
    (hE0 : 0 ≤ E := by positivity) :
    dist z ζ ^ k * E ≤ K * massRadius μ ζ ^ k * (1 + qdist μ ζ z) ^ (-m) := by
  have hq : 0 ≤ qdist μ ζ z := qdist_nonneg μ ζ z
  have hd : dist z ζ = massRadius μ ζ * qdist μ ζ z := by
    rw [qdist, mul_div_cancel₀ _ hρ.ne', dist_comm]
  have h1 : dist z ζ ^ k ≤ massRadius μ ζ ^ k * (1 + qdist μ ζ z) ^ k := by
    rw [hd, Real.mul_rpow hρ.le hq]
    gcongr
    linarith
  have h2 : (1 + qdist μ ζ z) ^ k * (1 + qdist μ ζ z) ^ (-(m + k)) =
      (1 + qdist μ ζ z) ^ (-m) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  calc dist z ζ ^ k * E
      ≤ massRadius μ ζ ^ k * (1 + qdist μ ζ z) ^ k *
          (K * (1 + qdist μ ζ z) ^ (-(m + k))) := by gcongr
    _ = K * massRadius μ ζ ^ k *
          ((1 + qdist μ ζ z) ^ k * (1 + qdist μ ζ z) ^ (-(m + k))) := by ring
    _ = _ := by rw [h2]

/-- **Lemma 2.7**, for `dμ` and for `dσ = ρ⁻² dm`. -/
theorem lemma2_7 (Cd : ℝ≥0) {ε c k : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) ∧
        ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂sigmaMeasure μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  obtain ⟨m₁, -, h₁⟩ := lemma5b Cd
  obtain ⟨m₂, -, h₂⟩ := lemma5b_sigma Cd
  obtain ⟨C₁, hC₁, H₁⟩ := h₁ (max m₁ m₂) (le_max_left _ _)
  obtain ⟨C₂, hC₂, H₂⟩ := h₂ (max m₁ m₂) (le_max_right _ _)
  obtain ⟨K, hK, hKb⟩ := exp_neg_phiDist_le Cd hε hc (max m₁ m₂ + k)
  refine ⟨K * (C₁ + C₂), by positivity, fun μ hμ ζ ↦ ?_⟩
  have hρ := hμ.massRadius_pos ζ
  have main : ∀ (ν : Measure ℂ) (B : ℝ), B ≤ C₁ + C₂ →
      ∫⁻ z, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-max m₁ m₂)) ∂ν ≤ ENNReal.ofReal B →
      ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂ν ≤
        ENNReal.ofReal (K * (C₁ + C₂) * massRadius μ ζ ^ k) := by
    intro ν B hBle hint
    calc ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal (K * massRadius μ ζ ^ k) *
            ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-max m₁ m₂)) ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (dist_rpow_mul_exp_le hk hρ (hKb μ hμ z ζ).2)
      _ ≤ ENNReal.ofReal (K * massRadius μ ζ ^ k) * ENNReal.ofReal B := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm]
          gcongr
  exact ⟨main μ C₁ (by linarith) (H₁ μ hμ ζ), main _ C₂ (by linarith) (H₂ μ hμ ζ).1⟩

/-- The tail of the integral of Lemma 2.7 for `σ` is small, uniformly. -/
theorem lemma2_7_tail (Cd : ℝ≥0) {ε c k η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z in (rhoBall μ ζ R)ᶜ,
          ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂sigmaMeasure μ ≤
        ENNReal.ofReal (η * massRadius μ ζ ^ k) := by
  obtain ⟨m, -, h₂⟩ := lemma5b_sigma Cd
  obtain ⟨C₂, -, H₂⟩ := h₂ m le_rfl
  obtain ⟨K, hK, hKb⟩ := exp_neg_phiDist_le Cd hε hc (m + 1 + k)
  refine ⟨max 1 (K * C₂ / η), le_max_left _ _, fun μ hμ ζ ↦ ?_⟩
  set R := max 1 (K * C₂ / η)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hρ := hμ.massRadius_pos ζ
  calc ∫⁻ z in (rhoBall μ ζ R)ᶜ,
          ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂sigmaMeasure μ
      ≤ ∫⁻ z in (rhoBall μ ζ R)ᶜ, ENNReal.ofReal (K * massRadius μ ζ ^ k * R⁻¹) *
          ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂sigmaMeasure μ := by
        refine setLIntegral_mono' measurableSet_ball.compl fun z hz ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hq : R ≤ qdist μ ζ z := by
          rw [rhoBall, mem_compl_iff, mem_ball, not_lt, dist_comm] at hz
          rwa [qdist, le_div_iff₀ hρ]
        refine (dist_rpow_mul_exp_le (m := m + 1) hk hρ (hKb μ hμ z ζ).2).trans ?_
        have h1 : (1 + qdist μ ζ z) ^ (-(m + 1)) ≤ R⁻¹ * (1 + qdist μ ζ z) ^ (-m) := by
          rw [neg_add, Real.rpow_add (by linarith), Real.rpow_neg_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hR0 (by linarith))
            (Real.rpow_nonneg (by linarith) _)
        calc K * massRadius μ ζ ^ k * (1 + qdist μ ζ z) ^ (-(m + 1))
            ≤ K * massRadius μ ζ ^ k * (R⁻¹ * (1 + qdist μ ζ z) ^ (-m)) := by gcongr
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (K * massRadius μ ζ ^ k * R⁻¹) * ENNReal.ofReal C₂ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans (H₂ μ hμ ζ).1
    _ ≤ ENNReal.ofReal (η * massRadius μ ζ ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : K * C₂ / R ≤ η := by
          rw [div_le_iff₀ hR0, mul_comm η, ← div_le_iff₀ hη]
          exact le_max_right _ _
        calc K * massRadius μ ζ ^ k * R⁻¹ * C₂ = K * C₂ / R * massRadius μ ζ ^ k := by ring
          _ ≤ η * massRadius μ ζ ^ k := by gcongr

/-- `∫_{D(a, r)} dm(ζ) / |z - ζ| ≤ 2πr` for every `z`; equality for `z = a`. -/
theorem lintegral_ball_inv_dist_le (z a : ℂ) (r : ℝ) :
    ∫⁻ ζ in ball a r, ENNReal.ofReal (dist z ζ)⁻¹ ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set f : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (dist z ζ)⁻¹ with hf
  have hD' : ∫⁻ ζ in ball z r, f ζ = ENNReal.ofReal (2 * Real.pi * r) := by
    have hfn : f = fun ζ ↦ (fun s : ℝ ↦ ENNReal.ofReal s⁻¹) ‖ζ - z‖ := by
      funext ζ
      simp only [hf, dist_eq_norm']
    rw [hfn, setLIntegral_ball_comp_norm_sub z r (by fun_prop),
      setLIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_Ioo fun s hs ↦ by
        rw [← ENNReal.ofReal_mul hs.1.le, mul_inv_cancel₀ hs.1.ne', ENNReal.ofReal_one],
      setLIntegral_one, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hdiff : volume (ball a r \ ball z r) = volume (ball z r \ ball a r) := by
    have h1 : volume (ball a r) = volume (ball z r) := by simp [Complex.volume_ball]
    refine MeasureTheory.measure_sdiff_symm measurableSet_ball.nullMeasurableSet
      measurableSet_ball.nullMeasurableSet h1 ?_
    exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have h2 : ∫⁻ ζ in ball a r \ ball z r, f ζ ≤
      ENNReal.ofReal r⁻¹ * volume (ball a r \ ball z r) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun ζ hζ ↦ ?_
    have : r ≤ dist z ζ := by
      rw [dist_comm]
      exact not_lt.1 hζ.2
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hr this)
  have h3 : ENNReal.ofReal r⁻¹ * volume (ball z r \ ball a r) ≤
      ∫⁻ ζ in ball z r \ ball a r, f ζ := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
    filter_upwards [Measure.ae_ne volume z] with ζ hne hζ
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (dist_pos.2 hne.symm) ?_)
    rw [dist_comm]
    exact (mem_ball.1 hζ.1).le
  rw [← hD', ← lintegral_inter_add_sdiff f (ball a r) measurableSet_ball,
    ← lintegral_inter_add_sdiff f (ball z r) measurableSet_ball, inter_comm (ball z r)]
  refine add_le_add le_rfl (h2.trans ?_)
  rw [hdiff]
  exact h3

/-- The estimate of Theorem 1.2 in one line: `|G(z, ζ)| ≤ C |z - ζ|⁻¹ exp(-d_φ(z, ζ)^ε)` off the
diagonal implies `HasKernelBound` with the same constants. -/
theorem hasKernelBound_of_le {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {C ε : ℝ}
    (hC : 0 ≤ C) {G : ℂ → ℂ → ℂ} (hG : Measurable (Function.uncurry G))
    (hle : ∀ z ζ, z ≠ ζ → ‖G z ζ‖ ≤ C * (dist z ζ)⁻¹ * Real.exp (-phiDist μ z ζ ^ ε)) :
    HasKernelBound μ C ε G := by
  refine ⟨hG, fun z ζ hz _ ↦ (hle z ζ hz).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (phiDist_nonneg μ z ζ) _)))),
    fun z ζ hd ↦ ?_⟩
  have hρ := h.massRadius_pos z
  have hz : z ≠ ζ := by
    rintro rfl
    rw [dist_self] at hd
    linarith
  refine (hle z ζ hz).trans ?_
  gcongr

/-- Conversely, `HasKernelBound` implies the estimate in one line, which is symmetric in `z`, `ζ`,
with half of the exponential. -/
theorem HasKernelBound.exists_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G → ∀ z ζ, z ≠ ζ →
        ‖G z ζ‖ ≤ C' * (dist z ζ)⁻¹ * Real.exp (-(1 / 2 * phiDist μ z ζ ^ ε)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := lemma2_6_near Cd 1
  obtain ⟨K, hK, hKb⟩ := exp_neg_phiDist_le Cd hε (by norm_num : (0 : ℝ) < 1 / 2) 1
  refine ⟨C * (Real.exp (1 / 2 * C₁ ^ ε) + K), by positivity, fun μ hμ G hG z ζ hne ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hd := phiDist_nonneg μ z ζ
  have hdist : 0 < dist z ζ := dist_pos.2 hne
  set E := Real.exp (-(1 / 2 * phiDist μ z ζ ^ ε)) with hE
  rcases le_or_gt (dist z ζ) (massRadius μ z) with h | h
  · have h1 : phiDist μ z ζ ≤ C₁ := by
      refine (H₁ μ hμ z ζ (by rwa [one_mul])).2.trans ?_
      exact mul_le_of_le_one_right hC₁.le ((div_le_one hρ).2 h)
    have h2 : 1 ≤ Real.exp (1 / 2 * C₁ ^ ε) * E := by
      rw [hE, ← Real.exp_add, Real.one_le_exp_iff]
      have : phiDist μ z ζ ^ ε ≤ C₁ ^ ε := by gcongr
      linarith
    calc ‖G z ζ‖ ≤ C * (dist z ζ)⁻¹ * 1 := by
          rw [mul_one]
          exact hG.near z ζ hne h
      _ ≤ C * (dist z ζ)⁻¹ * ((Real.exp (1 / 2 * C₁ ^ ε) + K) * E) := by
          gcongr
          exact h2.trans (by gcongr; linarith)
      _ = _ := by ring
  · have h1 : (massRadius μ z)⁻¹ * E ≤ K * (dist z ζ)⁻¹ := by
      have h2 : E ≤ K * (1 + qdist μ z ζ) ^ (-1 : ℝ) := (hKb μ hμ z ζ).1
      have h3 : massRadius μ z * (1 + qdist μ z ζ) = massRadius μ z + dist z ζ := by
        rw [qdist, mul_add, mul_one, mul_div_cancel₀ _ hρ.ne']
      rw [Real.rpow_neg_one] at h2
      calc (massRadius μ z)⁻¹ * E ≤ (massRadius μ z)⁻¹ * (K * (1 + qdist μ z ζ)⁻¹) := by gcongr
        _ = K * (massRadius μ z * (1 + qdist μ z ζ))⁻¹ := by rw [mul_inv]; ring
        _ ≤ K * (dist z ζ)⁻¹ := by
            rw [h3]
            gcongr
            linarith
    have h4 : Real.exp (-phiDist μ z ζ ^ ε) = E * E := by
      rw [hE, ← Real.exp_add]
      ring_nf
    calc ‖G z ζ‖ ≤ C * (massRadius μ z)⁻¹ * Real.exp (-phiDist μ z ζ ^ ε) := hG.far z ζ h.le
      _ = C * ((massRadius μ z)⁻¹ * E) * E := by rw [h4]; ring
      _ ≤ C * (K * (dist z ζ)⁻¹) * E := by gcongr
      _ = C * (dist z ζ)⁻¹ * K * E := by ring
      _ ≤ C * (dist z ζ)⁻¹ * (Real.exp (1 / 2 * C₁ ^ ε) + K) * E := by
          gcongr
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ = _ := by ring

/-- `exp(-c d^ε) ≤ C exp(-d^ε')` for `ε' < ε`. -/
theorem exists_exp_neg_mul_rpow_le {ε ε' c : ℝ} (hε' : 0 < ε') (h : ε' < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → Real.exp (-(c * d ^ ε)) ≤ C * Real.exp (-d ^ ε') := by
  refine ⟨Real.exp (c⁻¹ ^ (ε' / (ε - ε'))), Real.exp_pos _, fun d hd ↦ ?_⟩
  have hεε : 0 < ε - ε' := sub_pos.2 h
  have hsplit : d ^ ε = d ^ (ε - ε') * d ^ ε' := by
    rw [← Real.rpow_add' hd (by linarith), sub_add_cancel]
  have hM : 0 ≤ c⁻¹ ^ (ε' / (ε - ε')) := by positivity
  rw [← Real.exp_add, Real.exp_le_exp]
  rcases le_or_gt 1 (c * d ^ (ε - ε')) with h1 | h1
  · have : d ^ ε' ≤ c * d ^ ε := by
      rw [hsplit, ← mul_assoc]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hd _) h1
    linarith
  · have h2 : d ^ (ε - ε') ≤ c⁻¹ := by
      rw [← one_div, le_div_iff₀ hc]
      linarith
    have h3 : d ^ ε' ≤ c⁻¹ ^ (ε' / (ε - ε')) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hd _) h2 (div_nonneg hε'.le hεε.le)
      rwa [← Real.rpow_mul hd, mul_div_cancel₀ _ hεε.ne'] at this
    have h4 : 0 ≤ c * d ^ ε := mul_nonneg hc.le (Real.rpow_nonneg hd _)
    linarith

/-- The estimate of Theorem 1.2 holds also with a smaller exponent. -/
theorem HasKernelBound.mono {μ : Measure ℂ} {C C' ε ε' : ℝ} {G : ℂ → ℂ → ℂ} (hC : 0 ≤ C)
    (h : HasKernelBound μ C ε G) (hε' : 0 < ε') (hε : ε' ≤ ε) (hC' : Real.exp 1 * C ≤ C') :
    HasKernelBound μ C' ε' G := by
  refine ⟨h.measurable, fun z ζ hz hd ↦ (h.near z ζ hz hd).trans ?_, fun z ζ hd ↦ ?_⟩
  · gcongr
    exact (le_mul_of_one_le_left hC (Real.one_le_exp zero_le_one)).trans hC'
  · refine (h.far z ζ hd).trans ?_
    have hρ := massRadius_nonneg μ z
    have hd0 := phiDist_nonneg μ z ζ
    have key : Real.exp (-phiDist μ z ζ ^ ε) ≤ Real.exp 1 * Real.exp (-phiDist μ z ζ ^ ε') := by
      rw [← Real.exp_add, Real.exp_le_exp]
      rcases le_or_gt 1 (phiDist μ z ζ) with h1 | h1
      · linarith [Real.rpow_le_rpow_of_exponent_le h1 hε]
      · linarith [Real.rpow_le_one hd0 h1.le hε'.le, Real.rpow_nonneg hd0 ε]
    calc _ ≤ C * (massRadius μ z)⁻¹ * (Real.exp 1 * Real.exp (-phiDist μ z ζ ^ ε')) := by gcongr
      _ = (Real.exp 1 * C) * (massRadius μ z)⁻¹ * Real.exp (-phiDist μ z ζ ^ ε') := by ring
      _ ≤ _ := by gcongr

/-- The integral of `|a - w|⁻¹ ρ(a)⁻¹ exp(-c d_φ(a, w)^ε)` in `w` is bounded. -/
private theorem exists_lintegral_inv_dist_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ a : ℂ,
      ∫⁻ w, ENNReal.ofReal ((dist a w)⁻¹ * (massRadius μ a)⁻¹ *
        Real.exp (-(c * phiDist μ a w ^ ε))) ≤ ENNReal.ofReal A := by
  obtain ⟨K, hK, Hρ⟩ := massRadius_rpow_mul_exp_le Cd hε hc 2
  obtain ⟨C, hC, H27⟩ := lemma2_7 Cd (k := 0) hε (half_pos hc) le_rfl
  refine ⟨2 * Real.pi + K * C, by positivity, fun μ hμ a ↦ ?_⟩
  have ha := hμ.massRadius_pos a
  set g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((dist a w)⁻¹ * (massRadius μ a)⁻¹ *
    Real.exp (-(c * phiDist μ a w ^ ε))) with hg
  rw [← lintegral_add_compl g (measurableSet_ball (x := a) (ε := massRadius μ a)),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  · calc ∫⁻ w in ball a (massRadius μ a), g w
        ≤ ∫⁻ w in ball a (massRadius μ a),
            ENNReal.ofReal (massRadius μ a)⁻¹ * ENNReal.ofReal (dist a w)⁻¹ := by
          refine lintegral_mono fun w ↦ ?_
          rw [hg, ← ENNReal.ofReal_mul (by positivity), mul_comm (massRadius μ a)⁻¹]
          refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) ?_)
          exact Real.exp_le_one_iff.2 (neg_nonpos.2
            (mul_nonneg hc.le (Real.rpow_nonneg (phiDist_nonneg μ a w) _)))
      _ ≤ ENNReal.ofReal (massRadius μ a)⁻¹ *
            ENNReal.ofReal (2 * Real.pi * massRadius μ a) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_ball_inv_dist_le _ _ _
      _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  · set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((massRadius μ a ^ 2)⁻¹ *
      Real.exp (-(c * phiDist μ a w ^ ε))) with hf
    set ρ2 : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (massRadius μ w ^ 2) with hρ2
    have hρm : Measurable fun w ↦ massRadius μ w := (continuous_massRadius μ).measurable
    have hdm : Measurable fun w ↦ phiDist μ a w :=
      ((continuous_phiDist hμ).comp (Continuous.prodMk_right a)).measurable
    have hfm : Measurable f := by
      rw [hf]
      fun_prop
    have hwd : ∫⁻ w, ρ2 w * f w ∂sigmaMeasure μ = ∫⁻ w, f w := by
      rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (by rw [hρ2]; fun_prop)]
      refine lintegral_congr fun w ↦ ?_
      have hw := hμ.massRadius_pos w
      rw [Pi.mul_apply, hρ2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    calc ∫⁻ w in (ball a (massRadius μ a))ᶜ, g w
        ≤ ∫⁻ w in (ball a (massRadius μ a))ᶜ, f w := by
          refine setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ ?_
          have h1 : massRadius μ a ≤ dist a w := by
            rw [dist_comm]
            exact not_lt.1 hw
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          rw [sq, mul_inv]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ ha h1) (by positivity)
      _ ≤ ∫⁻ w, ρ2 w * f w ∂sigmaMeasure μ := by
          rw [hwd]
          exact setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ w, ENNReal.ofReal K * ENNReal.ofReal (dist w a ^ (0 : ℝ) *
            Real.exp (-(c / 2 * phiDist μ w a ^ ε))) ∂sigmaMeasure μ := by
          refine lintegral_mono fun w ↦ ?_
          rw [hρ2, hf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le,
            Real.rpow_zero, one_mul, phiDist_comm μ w a]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := Hρ μ hμ a w
          rw [Real.rpow_two, Real.rpow_two] at h1
          rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
          exact h1.trans_eq (by ring)
      _ ≤ ENNReal.ofReal (K * C) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK.le]
          gcongr
          refine (H27 μ hμ a).2.trans_eq ?_
          rw [Real.rpow_zero, mul_one]

/-- The integrals in each variable of a solution kernel, divided by `ρ(z)` or by `ρ(ζ)`: the
hypotheses of Schur's test. -/
theorem lintegral_kernel_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G →
        (∀ z, ∫⁻ ζ, ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) ≤
          ENNReal.ofReal A) ∧
          ∀ ζ, ∫⁻ z, ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) ≤
            ENNReal.ofReal A := by
  obtain ⟨C', hC', Hle⟩ := HasKernelBound.exists_le Cd hC hε
  obtain ⟨K, hK, Hρ⟩ := massRadius_rpow_mul_exp_le Cd hε (by norm_num : (0 : ℝ) < 1 / 2) (-1)
  obtain ⟨A, hA, HA⟩ := exists_lintegral_inv_dist_le Cd hε (by norm_num : (0 : ℝ) < 1 / 2 / 2)
  set M := C' * (1 + K) with hM
  refine ⟨M * A, by positivity, fun μ hμ G hG ↦ ?_⟩
  have pt : ∀ z ζ a b : ℂ, z ≠ ζ → (a = z ∧ b = ζ) ∨ (a = ζ ∧ b = z) →
      ‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ) ≤
        M * ((dist a b)⁻¹ * (massRadius μ a)⁻¹ *
          Real.exp (-(1 / 2 / 2 * phiDist μ a b ^ ε))) := by
    intro z ζ a b hne hab
    have hG1 : ‖G z ζ‖ ≤ C' * (dist a b)⁻¹ * Real.exp (-(1 / 2 * phiDist μ a b ^ ε)) := by
      have h1 := Hle μ hμ G hG z ζ hne
      rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rwa [e1, e2]
      · rwa [e1, e2, dist_comm, phiDist_comm]
    have hmin : (min (massRadius μ z) (massRadius μ ζ))⁻¹ ≤
        (massRadius μ a)⁻¹ + (massRadius μ b)⁻¹ := by
      have hz := inv_nonneg.2 (massRadius_nonneg μ z)
      have hζ := inv_nonneg.2 (massRadius_nonneg μ ζ)
      rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rw [e1, e2] <;>
        rcases min_choice (massRadius μ z) (massRadius μ ζ) with h | h <;>
        rw [h] <;> linarith
    have hb := Hρ μ hμ a b
    rw [Real.rpow_neg_one, Real.rpow_neg_one] at hb
    have ha0 := hμ.massRadius_pos a
    have hmin0 : 0 < min (massRadius μ z) (massRadius μ ζ) :=
      lt_min (hμ.massRadius_pos z) (hμ.massRadius_pos ζ)
    set E := Real.exp (-(1 / 2 * phiDist μ a b ^ ε)) with hE
    set F := Real.exp (-(1 / 2 / 2 * phiDist μ a b ^ ε)) with hF
    have hEF : E ≤ F := by
      rw [hE, hF, Real.exp_le_exp]
      have := Real.rpow_nonneg (phiDist_nonneg μ a b) ε
      linarith
    have key : E * (min (massRadius μ z) (massRadius μ ζ))⁻¹ ≤
        (1 + K) * ((massRadius μ a)⁻¹ * F) := by
      calc E * (min (massRadius μ z) (massRadius μ ζ))⁻¹
          ≤ E * ((massRadius μ a)⁻¹ + (massRadius μ b)⁻¹) := by gcongr
        _ = (massRadius μ a)⁻¹ * E + (massRadius μ b)⁻¹ * E := by ring
        _ ≤ (massRadius μ a)⁻¹ * F + K * (massRadius μ a)⁻¹ * F := by gcongr
        _ = _ := by ring
    calc ‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)
        ≤ C' * (dist a b)⁻¹ * E * (min (massRadius μ z) (massRadius μ ζ))⁻¹ := by
          rw [div_eq_mul_inv]
          gcongr
      _ = C' * (dist a b)⁻¹ * (E * (min (massRadius μ z) (massRadius μ ζ))⁻¹) := by ring
      _ ≤ C' * (dist a b)⁻¹ * ((1 + K) * ((massRadius μ a)⁻¹ * F)) := by gcongr
      _ = _ := by rw [hM]; ring
  have main : ∀ (a : ℂ) (g : ℂ → ℝ), (∀ w, w ≠ a → g w ≤
        M * ((dist a w)⁻¹ * (massRadius μ a)⁻¹ *
          Real.exp (-(1 / 2 / 2 * phiDist μ a w ^ ε)))) →
      ∫⁻ w, ENNReal.ofReal (g w) ≤ ENNReal.ofReal (M * A) := by
    intro a g hg
    rw [ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ w, ENNReal.ofReal (g w)
        ≤ ∫⁻ w, ENNReal.ofReal M * ENNReal.ofReal ((dist a w)⁻¹ * (massRadius μ a)⁻¹ *
            Real.exp (-(1 / 2 / 2 * phiDist μ a w ^ ε))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.ae_ne volume a] with w hw
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hg w hw)
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact HA μ hμ a
  exact ⟨fun z ↦ main z _ fun w hw ↦ pt z w z w hw.symm (Or.inl ⟨rfl, rfl⟩),
    fun ζ ↦ main ζ _ fun w hw ↦ pt w ζ ζ w hw (Or.inr ⟨rfl, rfl⟩)⟩

/-- **The `L^p` estimate for the solution kernels**, `1 ≤ p ≤ ∞`:
`‖e^{-φ} ∫ e^{φ - φ(ζ)} G f‖_p ≤ A ‖f e^{-φ} ρ‖_p`. -/
theorem eLpNorm_kernelOp_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ G : ℂ → ℂ → ℂ, HasKernelBound μ C ε G → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ,
        MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume →
          MemLp (fun z ↦ kernelOp φ G f z * (Real.exp (-φ z) : ℂ)) p volume ∧
            eLpNorm (fun z ↦ kernelOp φ G f z * (Real.exp (-φ z) : ℂ)) p volume ≤
              ENNReal.ofReal A *
                eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume := by
  obtain ⟨A, hA, HA⟩ := lintegral_kernel_le Cd hC hε
  refine ⟨A, hA, fun φ μ hφ hd G hG p hp f hF ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set F : ℂ → ℂ := fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ) with hFdef
  set H : ℂ × ℂ → ℂ := fun q ↦ G q.1 q.2 / (massRadius μ q.2 : ℂ) * F q.2 with hH
  have hrepr : (fun z ↦ kernelOp φ G f z * (Real.exp (-φ z) : ℂ)) =
      fun z ↦ ∫ ζ, H (z, ζ) := by
    funext z
    rw [kernelOp, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have hρ : (massRadius μ ζ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hμ.massRadius_pos ζ).ne'
    have he : (Real.exp (φ z - φ ζ) : ℂ) * (Real.exp (-φ z) : ℂ) = (Real.exp (-φ ζ) : ℂ) := by
      rw [← ofReal_mul, ← Real.exp_add]
      ring_nf
    simp only [hH, hFdef, ofReal_mul]
    rw [← he]
    field_simp
  have hρm : Measurable fun w ↦ massRadius μ w := (continuous_massRadius μ).measurable
  have hGm : Measurable fun q : ℂ × ℂ ↦ G q.1 q.2 / (massRadius μ q.2 : ℂ) :=
    hG.measurable.div (measurable_ofReal.comp (hρm.comp measurable_snd))
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    hGm.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_snd
  have hmeas : AEStronglyMeasurable (fun z ↦ ∫ ζ, H (z, ζ)) volume := hHm.integral_prod_right'
  set k : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ ENNReal.ofReal (‖G z ζ‖ / massRadius μ ζ) with hk
  have hkm : Measurable (Function.uncurry k) :=
    (hG.measurable.norm.div (hρm.comp measurable_snd)).ennreal_ofReal
  have hkle : ∀ z ζ, k z ζ ≤
      ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) := fun z ζ ↦
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (norm_nonneg _)
      (lt_min (hμ.massRadius_pos z) (hμ.massRadius_pos ζ)) (min_le_right _ _))
  have hle : ∀ z, ‖∫ ζ, H (z, ζ)‖ₑ ≤ ‖∫⁻ ζ, k z ζ * ‖F ζ‖ₑ‖ₑ := by
    intro z
    rw [eNorm_eq_self]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ζ ↦ ?_)
    have hρ := hμ.massRadius_pos ζ
    simp only [hH, hk, eNorm_mul]
    rw [← ofReal_norm, norm_div, Complex.norm_of_nonneg hρ.le]
  have hbound : eLpNorm (fun z ↦ ∫ ζ, H (z, ζ)) p volume ≤
      ENNReal.ofReal A * eLpNorm F p volume := by
    refine (eLpNorm_mono_eNorm hmeas hle).trans ?_
    refine (TauCeti.eLpNorm_lintegral_mul_le hkm.aemeasurable hF.aestronglyMeasurable.eNorm hp
      (A := ENNReal.ofReal A) (B := ENNReal.ofReal A)
      (Eventually.of_forall fun z ↦ (lintegral_mono (hkle z)).trans ((HA μ hμ G hG).1 z))
      (Eventually.of_forall fun ζ ↦
        (lintegral_mono fun z ↦ hkle z ζ).trans ((HA μ hμ G hG).2 ζ))).trans_eq ?_
    rw [eLpNorm_eNorm F hF.aestronglyMeasurable, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.2 hA).ne'
      ENNReal.ofReal_ne_top, sub_add_cancel, ENNReal.rpow_one]
  rw [hrepr]
  refine ⟨?_, hbound⟩
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
  exact hF.eLpNorm_lt_top

/-- Hölder's inequality against `(1 + |ζ|)^(-3)`. -/
private theorem integrable_mul_one_add_norm_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → ℂ}
    (hF : MemLp F p volume) :
    Integrable (F * fun ζ : ℂ ↦ (((1 + ‖ζ‖) ^ (-3 : ℝ) : ℝ) : ℂ)) volume := by
  have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp
  have hq : 1 ≤ ENNReal.conjExponent p :=
    ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p
  refine hF.integrable_mul (q := ENNReal.conjExponent p) ?_
  have hm : Measurable fun ζ : ℂ ↦ (((1 + ‖ζ‖) ^ (-3 : ℝ) : ℝ) : ℂ) := by fun_prop
  have hn : ∀ ζ : ℂ, ‖(((1 + ‖ζ‖) ^ (-3 : ℝ) : ℝ) : ℂ)‖ = (1 + ‖ζ‖) ^ (-3 : ℝ) :=
    fun ζ ↦ Complex.norm_of_nonneg (by positivity)
  by_cases htop : ENNReal.conjExponent p = ∞
  · rw [htop]
    refine memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ζ ↦ ?_)
    rw [hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
  have hq0 : ENNReal.conjExponent p ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hq0 htop]
  set t := (ENNReal.conjExponent p).toReal with ht
  have ht1 : 1 ≤ t := by
    rw [ht, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono htop hq
  have hfin : (Module.finrank ℝ ℂ : ℝ) < 3 * t := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  refine (integrable_one_add_norm (μ := volume) hfin).congr (Eventually.of_forall fun ζ ↦ ?_)
  simp only [hn]
  rw [← Real.rpow_mul (by positivity), neg_mul]

/-- If `f e^{-φ} ∈ L^p` for some `1 ≤ p ≤ ∞` then `f` is admissible. -/
theorem isAdmissible_of_memLp {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume) : IsAdmissible φ f := by
  refine ⟨3, (integrable_mul_one_add_norm_rpow hp hf).congr (Eventually.of_forall fun ζ ↦ ?_)⟩
  simp only [Pi.mul_apply, ofReal_mul, mul_assoc]

/-- If `f e^{-φ} ρ ∈ L^p` for some `1 ≤ p ≤ ∞` then `f` is admissible. -/
theorem isAdmissible_of_memLp_mul_massRadius {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume) :
    IsAdmissible φ f := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨C₀, η, β, hC₀, hη, -, -, h15⟩ := remark1_five hμ
  have hρm : Measurable fun w ↦ massRadius μ w := (continuous_massRadius μ).measurable
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun ζ ↦ (massRadius μ ζ)⁻¹)
    ((continuous_massRadius μ).continuousOn.inv₀ fun ζ _ ↦ (hμ.massRadius_pos ζ).ne')
  have hb : ∀ ζ : ℂ, (massRadius μ ζ)⁻¹ * (1 + ‖ζ‖) ^ (-η) ≤ max B C₀ := by
    intro ζ
    have hρ := hμ.massRadius_pos ζ
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ := by simp
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rcases le_or_gt ‖ζ‖ 1 with h | h
    · have h2 := (le_abs_self _).trans (hB ζ (by simpa using h))
      exact (h2.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right ((inv_nonneg.2 hρ.le).trans (h2.trans (le_max_left _ _)))
          (Real.one_le_rpow h1 hη.le))
    · have h2 := (h15 ζ h).1
      have h0 : 0 < ‖ζ‖ := one_pos.trans h
      have h3 : (massRadius μ ζ)⁻¹ ≤ C₀ * ‖ζ‖ ^ η := by
        refine (inv_anti₀ (by positivity) h2).trans_eq ?_
        rw [mul_inv, inv_inv, Real.rpow_neg h0.le, inv_inv]
      refine h3.trans ?_
      gcongr
      · exact le_max_right _ _
      · linarith
  refine ⟨3 + η, ?_⟩
  refine ((integrable_mul_one_add_norm_rpow hp hf).mul_bdd (c := max B C₀)
    (g := fun ζ : ℂ ↦ (((massRadius μ ζ)⁻¹ * (1 + ‖ζ‖) ^ (-η) : ℝ) : ℂ))
    (by fun_prop) (Eventually.of_forall fun ζ ↦ ?_)).congr (Eventually.of_forall fun ζ ↦ ?_)
  · have := hμ.massRadius_pos ζ
    rw [Complex.norm_of_nonneg (by positivity)]
    exact hb ζ
  · have hρ : (massRadius μ ζ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hμ.massRadius_pos ζ).ne'
    simp only [Pi.mul_apply]
    rw [neg_add, Real.rpow_add (by positivity)]
    push_cast
    field_simp

/-- The exponent in `IsAdmissible` can be taken nonnegative. -/
private theorem exists_nonneg_exponent {φ : ℂ → ℝ} (hφc : Continuous φ) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) :
    ∃ M : ℝ, 0 ≤ M ∧
      Integrable fun ζ ↦ f ζ * ((Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) : ℝ) : ℂ) := by
  obtain ⟨M₀, hM₀⟩ := hf
  have : Measurable φ := hφc.measurable
  refine ⟨max M₀ 0, le_max_right _ _, ?_⟩
  refine (hM₀.mul_bdd (c := 1) (g := fun ζ : ℂ ↦ (((1 + ‖ζ‖) ^ (M₀ - max M₀ 0) : ℝ) : ℂ))
    (by fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun ζ ↦ ?_)).congr (Eventually.of_forall fun ζ ↦ ?_)
  · rw [Complex.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (sub_nonpos.2 (le_max_left _ _))
  · simp only
    rw [mul_assoc, ← ofReal_mul, mul_assoc, ← Real.rpow_add (by positivity)]
    ring_nf

/-- `f` is measurable if `f e^{-φ} (1 + |ζ|)^{-M}` is. -/
private theorem aestronglyMeasurable_of_weighted {φ : ℂ → ℝ} (hφc : Continuous φ) {f : ℂ → ℂ}
    {M : ℝ}
    (hF : AEStronglyMeasurable
      (fun ζ ↦ f ζ * ((Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) : ℝ) : ℂ)) volume) :
    AEStronglyMeasurable f volume := by
  have hφm : Measurable φ := hφc.measurable
  have hm : Measurable fun ζ : ℂ ↦ ((Real.exp (φ ζ) * (1 + ‖ζ‖) ^ M : ℝ) : ℂ) := by fun_prop
  refine (hF.mul hm.aestronglyMeasurable).congr (Eventually.of_forall fun ζ ↦ ?_)
  have h1 : Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) * (Real.exp (φ ζ) * (1 + ‖ζ‖) ^ M) = 1 := by
    rw [Real.exp_neg, Real.rpow_neg (by positivity)]
    have : (1 + ‖ζ‖) ^ M ≠ 0 := (by positivity : (0 : ℝ) < (1 + ‖ζ‖) ^ M).ne'
    field_simp
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← ofReal_mul, h1, ofReal_one, mul_one]

/-- The estimate of Theorem 1.2 holds also with a larger constant. -/
private theorem HasKernelBound.mono_const {μ : Measure ℂ} {C C' ε : ℝ} {G : ℂ → ℂ → ℂ}
    (h : HasKernelBound μ C ε G) (hC : C ≤ C') : HasKernelBound μ C' ε G := by
  refine ⟨h.measurable, fun z ζ h1 h2 ↦ (h.near z ζ h1 h2).trans ?_,
    fun z ζ h1 ↦ (h.far z ζ h1).trans ?_⟩
  · gcongr
  · have := massRadius_nonneg μ z
    gcongr

/-- For `z` in a bounded disc, a solution kernel times a power of `1 + |ζ|` is `O(|z - ζ|⁻¹)`,
uniformly in `ζ`. -/
private theorem exists_norm_mul_one_add_rpow_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) {C ε : ℝ} (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) {M : ℝ} (hM : 0 ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ ball (0 : ℂ) R, ∀ ζ, z ≠ ζ →
      ‖G z ζ‖ * (1 + ‖ζ‖) ^ M ≤ B * (dist ζ z)⁻¹ := by
  obtain ⟨C₁, hC₁, Hle⟩ := HasKernelBound.exists_le Cd
    (lt_of_lt_of_le one_pos (le_max_right C 1)) hε
  obtain ⟨K, hK, Hexp⟩ := exp_neg_phiDist_le Cd hε (by norm_num : (0 : ℝ) < 1 / 2) M
  set P := massRadius μ 0 + R
  have hP0 : 0 ≤ P := add_nonneg (massRadius_nonneg _ _) hR
  refine ⟨C₁ * K * (1 + R + P) ^ M, by positivity, fun z hz ζ hne ↦ ?_⟩
  have hρ := hμ.massRadius_pos z
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hρP : massRadius μ z ≤ P := by
    refine (massRadius_le_add_dist μ z 0).trans ?_
    rw [dist_zero_right]
    linarith
  have hq : 0 ≤ qdist μ z ζ := qdist_nonneg μ z ζ
  have h1 : 1 + ‖ζ‖ ≤ (1 + R + P) * (1 + qdist μ z ζ) := by
    have h2 : ‖ζ‖ ≤ ‖z‖ + dist z ζ := by
      rw [dist_eq_norm']
      exact norm_le_norm_add_norm_sub' ζ z
    have h3 : dist z ζ ≤ qdist μ z ζ * P := by
      have h4 : dist z ζ = qdist μ z ζ * massRadius μ z := by
        rw [qdist, div_mul_cancel₀ _ hρ.ne']
      rw [h4]
      gcongr
    nlinarith [mul_nonneg hR hq]
  have h5 := Hle μ hμ G (hG.mono_const (le_max_left C 1)) z ζ hne
  have h6 := (Hexp μ hμ z ζ).1
  have h7 : (1 + ‖ζ‖) ^ M ≤ (1 + R + P) ^ M * (1 + qdist μ z ζ) ^ M := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  have h8 : (1 + qdist μ z ζ) ^ (-M) * (1 + qdist μ z ζ) ^ M = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  rw [dist_comm ζ]
  calc ‖G z ζ‖ * (1 + ‖ζ‖) ^ M
      ≤ C₁ * (dist z ζ)⁻¹ * (K * (1 + qdist μ z ζ) ^ (-M)) *
          ((1 + R + P) ^ M * (1 + qdist μ z ζ) ^ M) := by
        gcongr
        exact h5.trans (by gcongr)
    _ = C₁ * K * (1 + R + P) ^ M * (dist z ζ)⁻¹ *
          ((1 + qdist μ z ζ) ^ (-M) * (1 + qdist μ z ζ) ^ M) := by ring
    _ = _ := by rw [h8, mul_one]

/-- A kernel bounded by `A |ζ - z|⁻¹ ‖F ζ‖`, with `F` integrable, is integrable on
`D(a, R) × ℂ`. -/
private theorem integrable_prod_of_norm_le_inv_dist {h : ℂ × ℂ → ℂ} {F : ℂ → ℂ} {a : ℂ}
    {R A : ℝ} (hA : 0 ≤ A)
    (hh : AEStronglyMeasurable h ((volume.restrict (ball a R)).prod volume)) (hF : Integrable F)
    (hle : ∀ z ∈ ball a R, ∀ ζ, z ≠ ζ → ‖h (z, ζ)‖ ≤ A * (dist ζ z)⁻¹ * ‖F ζ‖) :
    Integrable h ((volume.restrict (ball a R)).prod volume) := by
  refine ⟨hh, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hh.eNorm]
  have hin : ∀ ζ, ∫⁻ z in ball a R, ‖h (z, ζ)‖ₑ ≤
      ENNReal.ofReal A * ENNReal.ofReal (2 * Real.pi * R) * ‖F ζ‖ₑ := by
    intro ζ
    calc ∫⁻ z in ball a R, ‖h (z, ζ)‖ₑ
        ≤ ∫⁻ z in ball a R, ENNReal.ofReal A * ‖F ζ‖ₑ * ENNReal.ofReal (dist ζ z)⁻¹ := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_ball]
          filter_upwards [Measure.ae_ne volume ζ] with z hne hz
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal ((hle z hz ζ hne).trans_eq (by ring))
      _ ≤ ENNReal.ofReal A * ‖F ζ‖ₑ * ENNReal.ofReal (2 * Real.pi * R) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)]
          gcongr
          exact lintegral_ball_inv_dist_le _ _ _
      _ = _ := by ring
  refine (lintegral_mono hin).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    hF.hasFiniteIntegral

/-- For admissible data the integral that defines `kernelOp` converges for almost every `z`, and
`kernelOp φ G f` is locally integrable, with absolute convergence of the double integral on
bounded sets. -/
theorem integrable_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {C ε : ℝ}
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) :
    (∀ R : ℝ, Integrable (fun p : ℂ × ℂ ↦ (Real.exp (φ p.1 - φ p.2) : ℂ) * G p.1 p.2 * f p.2)
        ((volume.restrict (ball 0 R)).prod volume)) ∧
      (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ) ∧
        LocallyIntegrable (kernelOp φ G f) volume := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hφc : Continuous φ := hφ.continuous
  have hφm : Measurable φ := hφc.measurable
  obtain ⟨M, hM, hFi⟩ := exists_nonneg_exponent hφc hf
  set F : ℂ → ℂ := fun ζ ↦ f ζ * ((Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) : ℝ) : ℂ) with hF
  have hfm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_weighted hφc hFi.aestronglyMeasurable
  set h : ℂ × ℂ → ℂ := fun p ↦ (Real.exp (φ p.1 - φ p.2) : ℂ) * G p.1 p.2 * f p.2 with hh
  have hint : ∀ R : ℝ, Integrable h ((volume.restrict (ball 0 R)).prod volume) := by
    intro R
    rcases le_or_gt R 0 with hR | hR
    · simp [ball_eq_empty.2 hR]
    have hhm : AEStronglyMeasurable h ((volume.restrict (ball 0 R)).prod volume) := by
      have hm : Measurable fun p : ℂ × ℂ ↦ (Real.exp (φ p.1 - φ p.2) : ℂ) * G p.1 p.2 :=
        (measurable_ofReal.comp (by fun_prop)).mul hG.measurable
      exact hm.aestronglyMeasurable.mul hfm.comp_snd
    obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (f := fun z ↦ Real.exp (φ z)) (Real.continuous_exp.comp hφc).continuousOn
    have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (mem_closedBall_self hR.le))
    obtain ⟨B, hB0, hB⟩ := exists_norm_mul_one_add_rpow_le hμ hε hG hM hR.le
    refine integrable_prod_of_norm_le_inv_dist (mul_nonneg hE0 hB0) hhm hFi fun z hz ζ hne ↦ ?_
    have h1 : ‖h (z, ζ)‖ = Real.exp (φ z) * (‖G z ζ‖ * (1 + ‖ζ‖) ^ M) * ‖F ζ‖ := by
      have h2 : (1 + ‖ζ‖) ^ M ≠ 0 := (by positivity : (0 : ℝ) < (1 + ‖ζ‖) ^ M).ne'
      simp only [hh, hF, norm_mul]
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.exp_add,
        Real.rpow_neg (by positivity)]
      field_simp
    have h3 : Real.exp (φ z) ≤ E :=
      (le_abs_self _).trans (hE z (ball_subset_closedBall hz))
    rw [h1, mul_assoc E]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3 (hB z hz ζ hne) (by positivity) hE0)
      (norm_nonneg _)
  refine ⟨hint, ?_, ?_⟩
  · have hn : ∀ n : ℕ, ∀ᵐ z, z ∈ ball (0 : ℂ) n → Integrable fun ζ ↦ h (z, ζ) := fun n ↦
      (ae_restrict_iff' measurableSet_ball).1 (hint n).prod_right_ae
    filter_upwards [ae_all_iff.2 hn] with z hz
    obtain ⟨n, hn'⟩ := exists_nat_gt ‖z‖
    exact hz n (mem_ball_zero_iff.2 hn')
  · rw [locallyIntegrable_iff]
    intro S hS
    obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
    exact IntegrableOn.mono_set (hint R).integral_prod_left hR

end WeightedFock
