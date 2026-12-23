/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Inequalities for the Gamma function

Elementary bounds for the integrand `u^s e^{-u}` of the Gamma function, used in Appendix A of the
paper (the weights `|z|^α / 2`): tails of the Gamma integral, `x^s / Γ(s + 1) ≤ e^x`, and a bound
for the Mittag-Leffler function `∑ x^{βn} / Γ(βn + 1)`.
-/

open MeasureTheory Set Filter

public section

namespace RandomZeros

/-- The incomplete Gamma function: `∫_X^∞ u^s e^{-u} du ≤ 2^{s+1} e^{-X/2} Γ(s + 1)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_le {s X : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X) :
    ∫ u in Ioi X, u ^ s * Real.exp (-u) ≤
      2 ^ (s + 1) * Real.exp (-X / 2) * Real.Gamma (s + 1) := by
  have h2 : ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-(1 / 2 * u)) =
      2 ^ (s + 1) * Real.Gamma (s + 1) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := 1 / 2) (by linarith)
      (by norm_num)
    rw [add_sub_cancel_right] at this
    rw [this, one_div_one_div]
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-(1 / 2 * u))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h2]
    have := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
    positivity
  have hint' := (hint.mono_set (Ioi_subset_Ioi hX)).const_mul (Real.exp (-X / 2))
  have h0 : ∀ u ∈ Ioi X, 0 ≤ u ^ s * Real.exp (-u) := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (hX.trans (le_of_lt hu)) _) (Real.exp_pos _).le
  calc ∫ u in Ioi X, u ^ s * Real.exp (-u)
      ≤ ∫ u in Ioi X, Real.exp (-X / 2) * (u ^ s * Real.exp (-(1 / 2 * u))) := by
        refine integral_mono_of_nonneg
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h0 u hu)
          hint' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Real.rpow_nonneg (hX.trans (le_of_lt hu)) _)
        have : X < u := hu
        linarith
    _ = Real.exp (-X / 2) * ∫ u in Ioi X, u ^ s * Real.exp (-(1 / 2 * u)) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-X / 2) * ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-(1 / 2 * u)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
          (Eventually.of_forall (Ioi_subset_Ioi hX))) (Real.exp_pos _).le
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
    _ = 2 ^ (s + 1) * Real.exp (-X / 2) * Real.Gamma (s + 1) := by rw [h2]; ring

/-- `u ↦ u^s e^{-u}` is integrable on `(0, ∞)` for `s > -1`. -/
theorem integrableOn_rpow_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
  simpa only [add_sub_cancel_right, mul_comm] using this

/-- `∫_0^∞ u^s e^{-u} du = Γ(s + 1)` for `s > -1`. -/
theorem integral_rpow_mul_exp_neg {s : ℝ} (hs : -1 < s) :
    ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) = Real.Gamma (s + 1) := by
  rw [Real.Gamma_eq_integral (show 0 < s + 1 by linarith)]
  simp only [add_sub_cancel_right, mul_comm]

/-- `x^s / Γ(s + 1) ≤ e^x`. -/
theorem rpow_div_Gamma_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    x ^ s / Real.Gamma (s + 1) ≤ Real.exp x := by
  have hΓ := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
  have hs1 : -1 < s := by linarith
  have hint := integrableOn_rpow_mul_exp_neg hs1
  have h1 : x ^ s * Real.exp (-x) ≤ Real.Gamma (s + 1) := by
    calc x ^ s * Real.exp (-x) = ∫ u in Ioi x, x ^ s * Real.exp (-u) := by
          rw [integral_const_mul, integral_exp_neg_Ioi]
      _ ≤ ∫ u in Ioi x, u ^ s * Real.exp (-u) := by
          refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
            (hint.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (le_of_lt hu) hs)
            (Real.exp_pos _).le
      _ ≤ ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) := by
          refine setIntegral_mono_set hint ?_ (Eventually.of_forall (Ioi_subset_Ioi hx))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
      _ = Real.Gamma (s + 1) := integral_rpow_mul_exp_neg hs1
  rw [div_le_iff₀ hΓ]
  calc x ^ s = x ^ s * Real.exp (-x) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.Gamma (s + 1) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- A bound for the Mittag-Leffler function: `∑ x^{βn} / Γ(βn + 1) ≤ C e^{2x}`. -/
theorem tsum_rpow_div_Gamma_le {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    (Summable fun n : ℕ ↦ x ^ (β * n) / Real.Gamma (β * n + 1)) ∧
      ∑' n : ℕ, x ^ (β * n) / Real.Gamma (β * n + 1) ≤ C * Real.exp (2 * x) := by
  set q : ℝ := (2 : ℝ) ^ (-β) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hβ)
  refine ⟨(1 - q)⁻¹, inv_pos.2 (by linarith), fun x hx ↦ ?_⟩
  have hb : ∀ n : ℕ, x ^ (β * n) / Real.Gamma (β * n + 1) ≤ Real.exp (2 * x) * q ^ n := by
    intro n
    have h := rpow_div_Gamma_le (s := β * n) (x := 2 * x) (by positivity) (by positivity)
    have h2 : q ^ n * (2 : ℝ) ^ (β * n) = 1 := by
      rw [hq, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos, neg_mul,
        neg_add_cancel, Real.rpow_zero]
    have h3 : x ^ (β * n) / Real.Gamma (β * n + 1) =
        q ^ n * ((2 * x) ^ (β * n) / Real.Gamma (β * n + 1)) := by
      rw [Real.mul_rpow two_pos.le hx, ← mul_div_assoc, ← mul_assoc, h2, one_mul]
    rw [h3, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hq0.le _)
  have h0 : ∀ n : ℕ, 0 ≤ x ^ (β * n) / Real.Gamma (β * n + 1) := fun n ↦
    div_nonneg (Real.rpow_nonneg hx _) (Real.Gamma_pos_of_pos (by positivity)).le
  have hg := (summable_geometric_of_lt_one hq0.le hq1).mul_left (Real.exp (2 * x))
  have hs := Summable.of_nonneg_of_le h0 hb hg
  refine ⟨hs, (hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, mul_comm]

/-- `e^{-2} ≤ ∫_1^∞ u^s e^{-u} du` for `s ≥ 0`. -/
theorem exp_neg_two_le_integral {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-2) ≤ ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 1) :=
    (integrableOn_rpow_mul_exp_neg (by linarith)).mono_set (Ioi_subset_Ioi zero_le_one)
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 1 := Ioc_subset_Ioi_self
  have h0 : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ u ^ s * Real.exp (-u) := fun u (hu : 1 < u) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  calc Real.exp (-2) = ∫ _ in Ioc (1 : ℝ) 2, Real.exp (-2) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le one_le_two]
        norm_num
    _ ≤ ∫ u in Ioc (1 : ℝ) 2, u ^ s * Real.exp (-u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
          measurableSet_Ioc fun u hu ↦ ?_
        calc Real.exp (-2) = 1 * Real.exp (-2) := (one_mul _).symm
          _ ≤ u ^ s * Real.exp (-u) := mul_le_mul (Real.one_le_rpow hu.1.le hs)
              (Real.exp_le_exp.2 (neg_le_neg hu.2)) (Real.exp_pos _).le
              (Real.rpow_nonneg (by linarith [hu.1]) _)
    _ ≤ ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) :=
        setIntegral_mono_set hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h0 u hu)
          (Eventually.of_forall hsub)

/-- The part of the Gamma integral on `(1, ∞)` is comparable to the whole: `Γ(s + 1) ≤
(1 + e²) ∫_1^∞ u^s e^{-u} du` for `s ≥ 0`. -/
theorem Gamma_le_integral_Ioi_one {s : ℝ} (hs : 0 ≤ s) :
    Real.Gamma (s + 1) ≤ (1 + Real.exp 2) * ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
  have hs1 : -1 < s := by linarith
  have hint := integrableOn_rpow_mul_exp_neg hs1
  have hsplit : ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) =
      (∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u)) +
        ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h01 : ∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u) ≤ 1 := by
    calc ∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u) ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
          calc u ^ s * Real.exp (-u) ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hu.1.le hu.2 hs)
                (Real.exp_le_one_iff.2 (by linarith [hu.1])) (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul _
      _ = 1 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_two_le_integral hs) (Real.exp_pos 2).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  rw [← integral_rpow_mul_exp_neg hs1, hsplit]
  linarith

/-- `1 ≤ e² Γ(s + 1)` for `s ≥ 0`. -/
theorem one_le_exp_two_mul_Gamma {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ Real.exp 2 * Real.Gamma (s + 1) := by
  have hs1 : -1 < s := by linarith
  have h1 : Real.exp (-2) ≤ Real.Gamma (s + 1) := by
    refine (exp_neg_two_le_integral hs).trans ?_
    rw [← integral_rpow_mul_exp_neg hs1]
    refine setIntegral_mono_set (integrableOn_rpow_mul_exp_neg hs1) ?_
      (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 2).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2

end RandomZeros
