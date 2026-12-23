/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Doubling.Basic
public import AnalysisToolkit.Measures.DoublingIntegrals

/-!
# Integrability of doubling measures (§2.1 of Marco, Massaneda and Ortega-Cerdà, pp. 870–871)

The paper's `1/(1 + d_φ(z, ζ)^m)` is replaced by `(1 + |z - ζ|/ρ(z))^{-m}`.  All constants depend
only on the doubling constant `Cd` and the explicit parameters.  Adapted from MR2006561; only the
results on single integrals are kept (see `VENDORED_A.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Auxiliary estimates

Dyadic decompositions for an arbitrary measure with polynomial growth (they serve `μ` and
`σ = ρ⁻² dm` alike), the elementary power comparison, and the area of discs. -/

/-- If `u ≤ L v` with `u, v > 0`, `L > 0` and `m ≥ 0`, then `v^{-m} ≤ L^m u^{-m}`. -/
theorem rpow_neg_le_mul_rpow_neg {u v L m : ℝ} (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (h : u ≤ L * v) (hm : 0 ≤ m) : v ^ (-m) ≤ L ^ m * u ^ (-m) := by
  have h1 : (L * v) ^ (-m) ≤ u ^ (-m) := Real.rpow_le_rpow_of_nonpos hu h (by linarith)
  rw [Real.mul_rpow hL.le hv.le, Real.rpow_neg hL.le] at h1
  have : 0 < L ^ m := Real.rpow_pos_of_pos hL m
  calc v ^ (-m) = L ^ m * ((L ^ m)⁻¹ * v ^ (-m)) := by field_simp
    _ ≤ L ^ m * u ^ (-m) := by gcongr

/-- **Dyadic tail bound** for an arbitrary measure `ν` with polynomial growth on the discs
`D(z, 2^k ρ₀)`: `∫_{|ζ - z| ≥ 2^K ρ₀} (1 + |z-ζ|/ρ₀)^{-m} dν ≤ 2 B 2^s 2^{-K}` for `m ≥ s + 1`. -/
theorem lintegral_compl_ball_rpow_le (ν : Measure ℂ) (z : ℂ) {ρ₀ B s m : ℝ} (hρ₀ : 0 < ρ₀)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hm : s + 1 ≤ m)
    (hν : ∀ k : ℕ, ν (ball z (2 ^ k * ρ₀)) ≤ ENNReal.ofReal (B * ((2 : ℝ) ^ k) ^ s)) (K : ℕ) :
    ∫⁻ ζ in (ball z (2 ^ K * ρ₀))ᶜ, ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m)) ∂ν ≤
      ENNReal.ofReal (2 * B * 2 ^ s * (1 / 2) ^ K) := by
  set f : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m))
  set c : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ (j + K)) ^ (-m)) with hc
  have hpt : ∀ ζ, (ball z (2 ^ K * ρ₀))ᶜ.indicator f ζ ≤
      ∑' j : ℕ, (ball z (2 ^ (j + K + 1) * ρ₀)).indicator (fun _ ↦ c j) ζ := by
    intro ζ
    by_cases hζ : ζ ∈ ball z (2 ^ K * ρ₀)
    · rw [indicator_of_notMem (not_not.2 hζ)]
      exact zero_le
    rw [indicator_of_mem hζ]
    rw [mem_ball, not_lt, dist_comm] at hζ
    have htK : (2 : ℝ) ^ K ≤ dist z ζ / ρ₀ := (le_div_iff₀ hρ₀).2 hζ
    have ht1 : 1 ≤ dist z ζ / ρ₀ := (one_le_pow₀ one_le_two).trans htK
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht1 one_lt_two
    have hKn : K ≤ n := by
      have h2 : (2 : ℝ) ^ K < 2 ^ (n + 1) := htK.trans_lt hn2
      have := (pow_lt_pow_iff_right₀ one_lt_two).1 h2
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hKn
    refine le_trans ?_ (le_tsum _ j)
    have hmem : ζ ∈ ball z (2 ^ (j + K + 1) * ρ₀) := by
      rw [mem_ball, dist_comm]
      exact (div_lt_iff₀ hρ₀).1 hn2
    rw [indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ dist z ζ / ρ₀ := div_nonneg dist_nonneg hρ₀.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hn1.trans (by linarith)) (by linarith)
  have hterm : ∀ j : ℕ, c j * ν (ball z (2 ^ (j + K + 1) * ρ₀)) ≤
      ENNReal.ofReal (B * 2 ^ s * (1 / 2) ^ K * (1 / 2) ^ j) := by
    intro j
    refine (mul_le_mul' le_rfl (hν (j + K + 1))).trans ?_
    rw [hc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : (1 : ℝ) ≤ 2 ^ (j + K) := one_le_pow₀ one_le_two
    have hx0 : (0 : ℝ) < 2 ^ (j + K) := by positivity
    calc ((2 : ℝ) ^ (j + K)) ^ (-m) * (B * ((2 : ℝ) ^ (j + K + 1)) ^ s)
        = B * 2 ^ s * (((2 : ℝ) ^ (j + K)) ^ (-m) * ((2 : ℝ) ^ (j + K)) ^ s) := by
          rw [pow_succ, Real.mul_rpow hx0.le zero_le_two]
          ring
      _ = B * 2 ^ s * ((2 : ℝ) ^ (j + K)) ^ (s - m) := by
          rw [← Real.rpow_add hx0]
          ring_nf
      _ ≤ B * 2 ^ s * ((2 : ℝ) ^ (j + K)) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
            (by positivity)
      _ = B * 2 ^ s * (1 / 2) ^ K * (1 / 2) ^ j := by
          rw [Real.rpow_neg_one, pow_add, mul_inv, one_div, inv_pow, inv_pow]
          ring
  have hsum : Summable fun j : ℕ ↦ B * 2 ^ s * (1 / 2) ^ K * ((1 : ℝ) / 2) ^ j :=
    summable_geometric_two.mul_left _
  calc ∫⁻ ζ in (ball z (2 ^ K * ρ₀))ᶜ, f ζ ∂ν
      = ∫⁻ ζ, (ball z (2 ^ K * ρ₀))ᶜ.indicator f ζ ∂ν :=
        (lintegral_indicator measurableSet_ball.compl f).symm
    _ ≤ ∫⁻ ζ, ∑' j : ℕ, (ball z (2 ^ (j + K + 1) * ρ₀)).indicator (fun _ ↦ c j) ζ ∂ν :=
        lintegral_mono hpt
    _ = ∑' j : ℕ, ∫⁻ ζ, (ball z (2 ^ (j + K + 1) * ρ₀)).indicator (fun _ ↦ c j) ζ ∂ν :=
        lintegral_tsum fun j ↦ (measurable_const.indicator measurableSet_ball).aemeasurable
    _ = ∑' j : ℕ, c j * ν (ball z (2 ^ (j + K + 1) * ρ₀)) := by
        congr 1
        ext j
        rw [lintegral_indicator_const measurableSet_ball]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (B * 2 ^ s * (1 / 2) ^ K * (1 / 2) ^ j) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, B * 2 ^ s * (1 / 2) ^ K * (1 / 2) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum).symm
    _ = ENNReal.ofReal (2 * B * 2 ^ s * (1 / 2) ^ K) := by
        rw [tsum_mul_left, tsum_geometric_two]
        ring_nf

/-- **Dyadic bound for the whole integral**: `∫ (1 + |z-ζ|/ρ₀)^{-m} dν ≤ B + 2 B 2^s` for
`m ≥ s + 1`, when `ν(D(z, 2^k ρ₀)) ≤ B 2^{ks}`. -/
theorem lintegral_rpow_le (ν : Measure ℂ) (z : ℂ) {ρ₀ B s m : ℝ} (hρ₀ : 0 < ρ₀)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hm : s + 1 ≤ m)
    (hν : ∀ k : ℕ, ν (ball z (2 ^ k * ρ₀)) ≤ ENNReal.ofReal (B * ((2 : ℝ) ^ k) ^ s)) :
    ∫⁻ ζ, ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m)) ∂ν ≤ ENNReal.ofReal (B + 2 * B * 2 ^ s) := by
  have htail := lintegral_compl_ball_rpow_le ν z hρ₀ hB hs hm hν 0
  have hball := hν 0
  simp only [pow_zero, one_mul, Real.one_rpow, mul_one] at htail hball
  rw [← lintegral_add_compl _ (measurableSet_ball (x := z) (ε := ρ₀)),
    ENNReal.ofReal_add hB (by positivity)]
  gcongr
  calc ∫⁻ ζ in ball z ρ₀, ENNReal.ofReal ((1 + dist z ζ / ρ₀) ^ (-m)) ∂ν
      ≤ ∫⁻ _ in ball z ρ₀, 1 ∂ν := by
        refine lintegral_mono fun ζ ↦ ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
        have : 0 ≤ dist z ζ / ρ₀ := div_nonneg dist_nonneg hρ₀.le
        linarith
    _ = ν (ball z ρ₀) := setLIntegral_one _
    _ ≤ ENNReal.ofReal B := hball

/-- Growth of `μ(D^R(z))` for `R ≥ 1` with a single exponent `s ≥ 1` (from
`measure_rhoBall_bounds`). -/
theorem exists_measure_rhoBall_le (Cd : ℝ≥0) :
    ∃ B s : ℝ, 0 < B ∧ 1 ≤ s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (R : ℝ),
      1 ≤ R → μ (rhoBall μ z R) ≤ ENNReal.ofReal (B * R ^ s) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hb⟩ := measure_rhoBall_bounds Cd
  have hγs : γ ≤ 1 / γ := by rw [le_div_iff₀ hγ]; nlinarith
  refine ⟨A, 1 / γ, hA, by rw [le_div_iff₀ hγ]; linarith, fun μ hμ z R hR ↦ ?_⟩
  refine (hb μ hμ z R (by linarith)).2.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  exact max_le (Real.rpow_le_rpow_of_exponent_le hR hγs) le_rfl

/-- A uniform lower bound for `μ(D^r(z))` at a fixed radius `r > 0`. -/
theorem exists_measure_rhoBall_ge (Cd : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      ENNReal.ofReal c ≤ μ (rhoBall μ z r) := by
  obtain ⟨γ, A, -, -, hA, hb⟩ := measure_rhoBall_bounds Cd
  exact ⟨A⁻¹ * min (r ^ γ) (r ^ (1 / γ)), by positivity, fun μ hμ z ↦ (hb μ hμ z r hr).1⟩

theorem qdist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ qdist μ z ζ :=
  div_nonneg dist_nonneg (massRadius_nonneg μ z)

/-- The area of a disc: `vol(D(a, r)) = π r²`. -/
theorem volume_ball_eq_ofReal (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- `σ` of a disc centred at `z` whose density is bounded by `c (ρ(z)^2)⁻¹` on it. -/
theorem sigmaMeasure_ball_le {μ : Measure ℂ} {z : ℂ} {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hρz : 0 < massRadius μ z)
    (h : ∀ ζ ∈ ball z (R * massRadius μ z), (massRadius μ ζ ^ 2)⁻¹ ≤ c * (massRadius μ z ^ 2)⁻¹) :
    sigmaMeasure μ (ball z (R * massRadius μ z)) ≤ ENNReal.ofReal (c * Real.pi * R ^ 2) := by
  rw [sigmaMeasure, withDensity_apply _ measurableSet_ball]
  calc ∫⁻ ζ in ball z (R * massRadius μ z), ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹)
      ≤ ∫⁻ _ in ball z (R * massRadius μ z), ENNReal.ofReal (c * (massRadius μ z ^ 2)⁻¹) :=
        setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (h ζ hζ)
    _ = ENNReal.ofReal (c * Real.pi * R ^ 2) := by
        rw [setLIntegral_const, volume_ball_eq_ofReal _ (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- Lower bound version of `sigmaMeasure_ball_le`. -/
theorem le_sigmaMeasure_ball {μ : Measure ℂ} {z : ℂ} {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hρz : 0 < massRadius μ z)
    (h : ∀ ζ ∈ ball z (R * massRadius μ z), c * (massRadius μ z ^ 2)⁻¹ ≤ (massRadius μ ζ ^ 2)⁻¹) :
    ENNReal.ofReal (c * Real.pi * R ^ 2) ≤ sigmaMeasure μ (ball z (R * massRadius μ z)) := by
  rw [sigmaMeasure, withDensity_apply _ measurableSet_ball]
  calc ENNReal.ofReal (c * Real.pi * R ^ 2)
      = ∫⁻ _ in ball z (R * massRadius μ z), ENNReal.ofReal (c * (massRadius μ z ^ 2)⁻¹) := by
        rw [setLIntegral_const, volume_ball_eq_ofReal _ (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ∫⁻ ζ in ball z (R * massRadius μ z), ENNReal.ofReal ((massRadius μ ζ ^ 2)⁻¹) :=
        setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (h ζ hζ)

/-! ## Lemma 5 (a): the logarithmic integral -/

/-- Pointwise dyadic bound behind [Chr91, Lemma 2.3].  Copied from
`OrtegaCerdaMultipliers/Doubling/Abstract.lean` of MR2006561
(`OC.ofReal_log_le_tsum_indicator`). -/
private theorem ofReal_log_le_tsum_indicator (x y : ℂ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.log (R / dist x y)) ≤
      ∑' k : ℕ, (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y := by
  by_cases hd0 : dist x y = 0
  · rw [hd0, div_zero, Real.log_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
  by_cases hdR : R ≤ dist x y
  · rw [ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hdpos).2 hdR))]
    exact zero_le
  rw [not_le] at hdR
  set L := Real.logb 2 (R / dist x y) with hLdef
  set n := ⌈L⌉₊
  have hmem : ∀ k < n, y ∈ ball x (R / 2 ^ k) := by
    intro k hk
    rw [mem_ball, dist_comm]
    have hkL : (k : ℝ) < L := Nat.lt_ceil.1 hk
    have h2 : (2 : ℝ) ^ k < R / dist x y := by
      calc (2 : ℝ) ^ k = 2 ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ < 2 ^ L := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hkL
        _ = R / dist x y := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [lt_div_iff₀ hdpos] at h2
    rw [lt_div_iff₀ (by positivity)]
    linarith
  calc ENNReal.ofReal (Real.log (R / dist x y)) = ENNReal.ofReal (L * Real.log 2) := by
        rw [hLdef, Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    _ ≤ ENNReal.ofReal (n * Real.log 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.le_ceil L)
          (Real.log_nonneg one_le_two))
    _ = ∑ k ∈ Finset.range n,
          (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y := by
        rw [Finset.sum_congr rfl (fun k hk ↦ indicator_of_mem (hmem k (Finset.mem_range.1 hk)) _),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑' k : ℕ, (ball x (R / 2 ^ k)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) y :=
        sum_le_tsum _

/-- **Lemma 5(a)** (p. 870; [Chr91, Lemma 2.3]), at every scale:
`∫_{D(z,r)} log(2r/|z - ζ|) dμ(ζ) ≤ C μ(D(z, r))`. -/
theorem lemma5a (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist z ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := by
  refine ⟨Real.log 2 * max (Cd : ℝ) 1 * (1 + max (Cd : ℝ) 1 ^ 3), by positivity,
    fun μ hμ z r hr ↦ ?_⟩
  have hCd : (1 : ℝ) ≤ Cd := by exact_mod_cast hμ.one_le_const
  rw [max_eq_left hCd]
  set η : ℝ := ((Cd : ℝ) ^ 3)⁻¹ with hη
  have hη0 : 0 < η := by positivity
  set q : ℝ := (1 + η)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hstep : ∀ k : ℕ, μ (ball z (2 * r / 2 ^ k)) ≤
      ENNReal.ofReal (q ^ k) * μ (ball z (2 * r)) := by
    intro k
    have h := hμ.reverse_doubling_pow z (2 * r / 2 ^ k) k
    rw [show (2 : ℝ) ^ k * (2 * r / 2 ^ k) = 2 * r by field_simp] at h
    have he : (1 + ((Cd : ℝ≥0∞) ^ 3)⁻¹) = ENNReal.ofReal (1 + η) := by
      rw [ENNReal.ofReal_add zero_le_one hη0.le, ENNReal.ofReal_one, hη,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_coe_nnreal]
    rw [he, ← ENNReal.ofReal_pow (by positivity)] at h
    have hone : ENNReal.ofReal (q ^ k) * ENNReal.ofReal ((1 + η) ^ k) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hq,
        inv_mul_cancel₀ (by positivity), one_pow, ENNReal.ofReal_one]
    calc μ (ball z (2 * r / 2 ^ k))
        = ENNReal.ofReal (q ^ k) * (ENNReal.ofReal ((1 + η) ^ k) * μ (ball z (2 * r / 2 ^ k))) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ ENNReal.ofReal (q ^ k) * μ (ball z (2 * r)) := by gcongr
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (q ^ k) = ENNReal.ofReal (1 + (Cd : ℝ) ^ 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq0 k)
      (summable_geometric_of_lt_one hq0 hq1), tsum_geometric_of_lt_one hq0 hq1]
    congr 1
    rw [hq, hη]
    field_simp
    ring
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.log 2) with hc
  calc ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist z ζ)) ∂μ
      ≤ ∫⁻ ζ in ball z r, ∑' k : ℕ, (ball z (2 * r / 2 ^ k)).indicator (fun _ ↦ c) ζ ∂μ :=
        lintegral_mono fun ζ ↦ ofReal_log_le_tsum_indicator z ζ (by positivity)
    _ ≤ ∫⁻ ζ, ∑' k : ℕ, (ball z (2 * r / 2 ^ k)).indicator (fun _ ↦ c) ζ ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ∑' k : ℕ, ∫⁻ ζ, (ball z (2 * r / 2 ^ k)).indicator (fun _ ↦ c) ζ ∂μ :=
        lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_ball).aemeasurable
    _ = ∑' k : ℕ, c * μ (ball z (2 * r / 2 ^ k)) := by
        congr 1
        ext k
        rw [lintegral_indicator_const measurableSet_ball]
    _ ≤ ∑' k : ℕ, c * (ENNReal.ofReal (q ^ k) * μ (ball z (2 * r))) :=
        tsum_le_tsum fun k ↦ by gcongr; exact hstep k
    _ = c * ENNReal.ofReal (1 + (Cd : ℝ) ^ 3) * μ (ball z (2 * r)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hgeom, mul_assoc]
    _ ≤ c * ENNReal.ofReal (1 + (Cd : ℝ) ^ 3) * ((Cd : ℝ≥0∞) * μ (ball z r)) := by
        gcongr
        exact hμ.doublingWith z r hr
    _ = ENNReal.ofReal (Real.log 2 * (Cd : ℝ) * (1 + (Cd : ℝ) ^ 3)) * μ (ball z r) := by
        rw [hc, ← ENNReal.ofReal_coe_nnreal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- **Lemma 5(a), off-centre**: for every `w ∈ ℂ`,
`∫_{D(z,r)} log(2r/|w - ζ|) dμ(ζ) ≤ C μ(D(z, r))` (used for Green functions and log-potentials
of pieces of `μ`; the integrand vanishes off `D(w, 2r)`). -/
theorem lemma5a_offCenter (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z w : ℂ) (r : ℝ),
      ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ∂μ ≤
        ENNReal.ofReal C * μ (ball z r) := by
  obtain ⟨C₀, hC₀, h5a⟩ := lemma5a Cd
  refine ⟨C₀ * max (Cd : ℝ) 1 ^ 3, by positivity, fun μ hμ z w r ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hCd : (1 : ℝ) ≤ Cd := by exact_mod_cast hμ.one_le_const
  rw [max_eq_left hCd]
  set g : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (Real.log (2 * (2 * r) / dist w ζ))
  have hpt : ∀ ζ, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ≤
      (ball w (2 * r)).indicator g ζ := by
    intro ζ
    by_cases hζ : ζ ∈ ball w (2 * r)
    · rw [indicator_of_mem hζ]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist w ζ) with h0 | hpos
      · rw [← h0]
        simp
      · exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by linarith) hpos.le)
    · rw [indicator_of_notMem hζ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      rw [mem_ball, not_lt, dist_comm] at hζ
      have hpos : 0 < dist w ζ := by linarith
      exact Real.log_nonpos (by positivity) ((div_le_one hpos).2 hζ)
  have h1 : ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ∂μ ≤
      ∫⁻ ζ in ball z r, (ball w (2 * r)).indicator g ζ ∂μ := lintegral_mono hpt
  by_cases hfar : 3 * r ≤ dist z w
  · have h0 : ∫⁻ ζ in ball z r, (ball w (2 * r)).indicator g ζ ∂μ = 0 := by
      rw [setLIntegral_congr_fun measurableSet_ball (g := fun _ ↦ 0) ?_, lintegral_zero]
      intro ζ hζ
      refine indicator_of_notMem ?_ _
      rw [mem_ball] at hζ ⊢
      rw [not_lt]
      have := dist_triangle z ζ w
      rw [dist_comm z ζ] at this
      linarith
    rw [h0] at h1
    exact h1.trans zero_le
  rw [not_le] at hfar
  calc ∫⁻ ζ in ball z r, ENNReal.ofReal (Real.log (2 * r / dist w ζ)) ∂μ
      ≤ ∫⁻ ζ in ball z r, (ball w (2 * r)).indicator g ζ ∂μ := h1
    _ ≤ ∫⁻ ζ, (ball w (2 * r)).indicator g ζ ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ ζ in ball w (2 * r), g ζ ∂μ := lintegral_indicator measurableSet_ball _
    _ ≤ ENNReal.ofReal C₀ * μ (ball w (2 * r)) := h5a μ hμ w (2 * r) (by positivity)
    _ ≤ ENNReal.ofReal C₀ * μ (ball z (2 ^ 3 * r)) := by
        gcongr
        refine ball_subset_ball' ?_
        rw [dist_comm]
        linarith
    _ ≤ ENNReal.ofReal C₀ * ((Cd : ℝ≥0∞) ^ 3 * μ (ball z r)) := by
        gcongr
        exact hμ.measure_ball_two_pow_le z r 3
    _ = ENNReal.ofReal (C₀ * (Cd : ℝ) ^ 3) * μ (ball z r) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul hC₀.le]

/-- `ζ ↦ log |w - ζ|` is locally integrable for a doubling measure (log-potentials of compactly
supported pieces of `μ` are well defined). -/
theorem IsDoublingMeasure.locallyIntegrable_log_norm_sub {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (w : ℂ) :
    LocallyIntegrable (fun ζ ↦ Real.log ‖w - ζ‖) μ := by
  have := h.isUnifLocDoublingMeasure
  have := h.isLocallyFiniteMeasure
  intro x
  refine ⟨ball w (dist x w + 1), isOpen_ball.mem_nhds (by rw [mem_ball]; linarith), ?_⟩
  simpa [dist_eq_norm] using integrableOn_log_dist (μ := μ) w (dist x w + 1)

/-! ## Lemma 5 (b) and Remark 2 -/

/-- **Comparison of the two orientations of `qdist`**:
`(1 + |z-ζ|/ρ(z))^δ ≤ A (1 + |z-ζ|/ρ(ζ))`, with `A, δ` depending only on `Cd`.  (Applied to
`(ζ, z)` it gives the reverse comparison; it converts every decay estimate `(1 + qdist μ z ζ)^{-m}`
into one for `(1 + qdist μ ζ z)^{-m/δ}` and back.) -/
theorem one_add_qdist_rpow_le (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ z ζ : ℂ, (1 + qdist μ z ζ) ^ δ ≤ A * (1 + qdist μ ζ z) := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, -, hcmp⟩ := massRadius_comparison Cd
  refine ⟨A, δ, hA, hδ, hδ1.le, fun μ hμ z ζ ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  have h1 := (hcmp μ hμ z ζ).1
  have ht := qdist_nonneg μ z ζ
  have := qdist_nonneg μ ζ z
  set t := qdist μ z ζ with htdef
  set S := (1 + t) ^ (1 - δ) with hSdef
  have hS1 : 1 ≤ S := Real.one_le_rpow (by linarith) (by linarith)
  have hsplit : (1 + t) ^ δ * S = 1 + t := by
    rw [hSdef, ← Real.rpow_add (by linarith)]
    simp
  have hkey : t ≤ A * S * qdist μ ζ z := by
    rw [htdef, qdist, qdist, dist_comm ζ z]
    calc dist z ζ / massRadius μ z = dist z ζ * (A * S) / (A * massRadius μ z * S) := by
          field_simp
      _ ≤ dist z ζ * (A * S) / massRadius μ ζ :=
          div_le_div_of_nonneg_left (by positivity) hρζ h1
      _ = A * S * (dist z ζ / massRadius μ ζ) := by ring
  have hAS : 1 ≤ A * S := one_le_mul_of_one_le_of_one_le hA hS1
  have : (1 + t) ^ δ * S ≤ A * (1 + qdist μ ζ z) * S := by
    rw [hsplit]
    nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- **(C′) pointwise**: `(1 + qdist μ ζ z)^{-m} ≤ A^m (1 + qdist μ z ζ)^{-mδ}`, with `A, δ` from
`one_add_qdist_rpow_le`. -/
theorem ofReal_one_add_qdist_rpow_neg_le {μ : Measure ℂ} {A δ m : ℝ} (hA : 1 ≤ A) (hm : 0 ≤ m)
    (hC : ∀ z ζ : ℂ, (1 + qdist μ z ζ) ^ δ ≤ A * (1 + qdist μ ζ z)) (z ζ : ℂ) :
    ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ≤
      ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) := by
  have h0 := qdist_nonneg μ z ζ
  have h0' := qdist_nonneg μ ζ z
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := rpow_neg_le_mul_rpow_neg (u := (1 + qdist μ z ζ) ^ δ) (v := 1 + qdist μ ζ z)
    (by positivity) (by linarith) (by linarith) (hC z ζ) hm
  rwa [← Real.rpow_mul (by linarith), show δ * -m = -(m * δ) by ring] at h

/-- **Lemma 5(b)** (p. 870): for `m` large, `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨B, s, hB, hs, hμb⟩ := exists_measure_rhoBall_le Cd
  exact ⟨s + 1, by positivity, fun m hm ↦ ⟨B + 2 * B * 2 ^ s, by positivity, fun μ hμ z ↦
    lintegral_rpow_le μ z (hμ.massRadius_pos z) hB.le (by linarith) hm
      fun k ↦ hμb μ hμ z _ (one_le_pow₀ one_le_two)⟩⟩

/-- **Lemma 5(b)** with the decay measured from the variable of integration:
`sup_z ∫ (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ) < ∞`. -/
theorem lemma5b' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨m₀, hm₀, h5b⟩ := lemma5b Cd
  obtain ⟨A, δ, hA, hδ, -, hC⟩ := one_add_qdist_rpow_le Cd
  refine ⟨m₀ / δ, by positivity, fun m hm ↦ ?_⟩
  have hmδ : m₀ ≤ m * δ := by rwa [div_le_iff₀ hδ] at hm
  have hm0 : 0 ≤ m := (div_pos hm₀ hδ).le.trans hm
  obtain ⟨C, hC0, hCb⟩ := h5b (m * δ) hmδ
  refine ⟨A ^ m * C, by positivity, fun μ hμ z ↦ ?_⟩
  calc ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ
      ≤ ∫⁻ ζ, ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂μ :=
        lintegral_mono fun ζ ↦ ofReal_one_add_qdist_rpow_neg_le hA hm0 (hC μ hμ) z ζ
    _ = ENNReal.ofReal (A ^ m) * ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (A ^ m) * ENNReal.ofReal C := by gcongr; exact hCb μ hμ z
    _ = ENNReal.ofReal (A ^ m * C) := (ENNReal.ofReal_mul (by positivity)).symm

/-- Polynomial growth of `σ` on the discs `D^R(z)`, `R ≥ 1`. -/
theorem exists_sigmaMeasure_rhoBall_le (Cd : ℝ≥0) :
    ∃ B s : ℝ, 0 < B ∧ 1 ≤ s ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (R : ℝ),
      1 ≤ R → sigmaMeasure μ (rhoBall μ z R) ≤ ENNReal.ofReal (B * R ^ s) := by
  obtain ⟨A, δ, η, hA, hδ, hδ1, hη, hcmp⟩ := massRadius_comparison Cd
  refine ⟨(A * 2 ^ η) ^ 2 * Real.pi, 2 + 2 * η, by positivity, by linarith,
    fun μ hμ z R hR ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hR0 : 0 < R := by linarith
  refine (sigmaMeasure_ball_le hR0.le (by positivity) hρz (c := (A * (2 * R) ^ η) ^ 2)
    fun ζ hζ ↦ ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · have hρζ := hμ.massRadius_pos ζ
    have h2 := (hcmp μ hμ z ζ).2
    have hq : qdist μ z ζ ≤ R := by
      rw [mem_ball, dist_comm] at hζ
      rw [qdist, div_le_iff₀ hρz]
      exact hζ.le
    have h3 : (1 + qdist μ z ζ) ^ η ≤ (2 * R) ^ η :=
      Real.rpow_le_rpow (by linarith [qdist_nonneg μ z ζ]) (by linarith) hη.le
    have h4 : massRadius μ z ≤ A * (2 * R) ^ η * massRadius μ ζ := by
      calc massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η := h2
        _ ≤ A * massRadius μ ζ * (2 * R) ^ η := by gcongr
        _ = A * (2 * R) ^ η * massRadius μ ζ := by ring
    have h5 : massRadius μ z ^ 2 ≤ (A * (2 * R) ^ η) ^ 2 * massRadius μ ζ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hρz.le h4 2
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = massRadius μ z ^ 2 * (massRadius μ z ^ 2)⁻¹ := by field_simp
      _ ≤ (A * (2 * R) ^ η) ^ 2 * massRadius μ ζ ^ 2 * (massRadius μ z ^ 2)⁻¹ := by gcongr
      _ = (A * (2 * R) ^ η) ^ 2 * (massRadius μ z ^ 2)⁻¹ * massRadius μ ζ ^ 2 := by ring
  · rw [show (2 : ℝ) + 2 * η = 2 + η * 2 by ring, Real.mul_rpow zero_le_two hR0.le,
      Real.rpow_add hR0, Real.rpow_mul hR0.le, Real.rpow_two, Real.rpow_two]
    ring

/-- **Lemma 5(b) for `dσ = ρ⁻² dm`**: `sup_z ∫ (1 + |z-ζ|/ρ(z))^{-m} dσ(ζ) < ∞`, and the same with
`ρ(ζ)`.  (The paper uses `σ ≃ Δφ` for regularised weights; this form holds for every doubling
weight.) -/
theorem lemma5b_sigma (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂(sigmaMeasure μ) ≤ ENNReal.ofReal C ∧
          ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂(sigmaMeasure μ) ≤
            ENNReal.ofReal C := by
  obtain ⟨B, s, hB, hs, hσb⟩ := exists_sigmaMeasure_rhoBall_le Cd
  obtain ⟨A, δ, hA, hδ, hδ1, hC⟩ := one_add_qdist_rpow_le Cd
  refine ⟨(s + 1) / δ, by positivity, fun m hm ↦ ?_⟩
  have hmδ : s + 1 ≤ m * δ := by rwa [div_le_iff₀ hδ] at hm
  have hm0 : 0 ≤ m := (div_pos (by linarith) hδ).le.trans hm
  have hmm : s + 1 ≤ m := hmδ.trans (mul_le_of_le_one_right hm0 hδ1)
  have hint : ∀ m' : ℝ, s + 1 ≤ m' → ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
      ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m')) ∂(sigmaMeasure μ) ≤
        ENNReal.ofReal (B + 2 * B * 2 ^ s) := fun m' hm' μ hμ z ↦
    lintegral_rpow_le _ z (hμ.massRadius_pos z) hB.le (by linarith) hm'
      fun k ↦ hσb μ hμ z _ (one_le_pow₀ one_le_two)
  have hAm : 1 ≤ A ^ m := Real.one_le_rpow hA hm0
  refine ⟨A ^ m * (B + 2 * B * 2 ^ s), by positivity, fun μ hμ z ↦ ⟨?_, ?_⟩⟩
  · exact (hint m hmm μ hμ z).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hAm))
  · calc ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂(sigmaMeasure μ)
        ≤ ∫⁻ ζ, ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ)))
            ∂(sigmaMeasure μ) :=
          lintegral_mono fun ζ ↦ ofReal_one_add_qdist_rpow_neg_le hA hm0 (hC μ hμ) z ζ
      _ = ENNReal.ofReal (A ^ m) *
            ∫⁻ ζ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂(sigmaMeasure μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ m) * ENNReal.ofReal (B + 2 * B * 2 ^ s) := by
          gcongr
          exact hint _ hmδ μ hμ z
      _ = ENNReal.ofReal (A ^ m * (B + 2 * B * 2 ^ s)) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- `σ(D^r(z)) ≃ r²` for `r ≤ R₀` (bounded scales): `ρ` is comparable to `ρ(z)` on `D^r(z)`. -/
theorem sigma_rhoBall_bounds (Cd : ℝ≥0) (R₀ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (z : ℂ) (r : ℝ), 0 < r →
      r ≤ R₀ → ENNReal.ofReal (A⁻¹ * r ^ 2) ≤ sigmaMeasure μ (rhoBall μ z r) ∧
        sigmaMeasure μ (rhoBall μ z r) ≤ ENNReal.ofReal (A * r ^ 2) := by
  obtain ⟨A₃, γ, hA₃, hγ, hc3⟩ := corollary3 Cd
  set R' := max R₀ 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set K := A₃ * R' ^ γ with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hA₃ (Real.one_le_rpow hR'1 hγ.le)
  have : 0 < K := by linarith
  refine ⟨max (Real.pi * K ^ 2) (K ^ 2 / Real.pi), by positivity, fun μ hμ z r hr hrR ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hratio : ∀ ζ ∈ ball z (r * massRadius μ z),
      K⁻¹ ≤ massRadius μ z / massRadius μ ζ ∧ massRadius μ z / massRadius μ ζ ≤ K := by
    intro ζ hζ
    rw [mem_ball, dist_comm] at hζ
    have h := hc3 μ hμ z ζ R' hR'1
      (hζ.le.trans (mul_le_mul_of_nonneg_right (hrR.trans (le_max_left _ _)) hρz.le))
    refine ⟨?_, h.2⟩
    rw [hK, mul_inv, ← Real.rpow_neg (by linarith)]
    exact h.1
  have hdens : ∀ ζ : ℂ, (massRadius μ ζ ^ 2)⁻¹ =
      (massRadius μ z / massRadius μ ζ) ^ 2 * (massRadius μ z ^ 2)⁻¹ := by
    intro ζ
    have hρζ := hμ.massRadius_pos ζ
    field_simp
  unfold rhoBall
  constructor
  · refine le_trans ?_ (le_sigmaMeasure_ball hr.le (c := (K ^ 2)⁻¹) (by positivity) hρz
      fun ζ hζ ↦ ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (max (Real.pi * K ^ 2) (K ^ 2 / Real.pi))⁻¹ ≤ (K ^ 2 / Real.pi)⁻¹ :=
        inv_anti₀ (by positivity) (le_max_right _ _)
      have h2 : (K ^ 2 / Real.pi)⁻¹ = (K ^ 2)⁻¹ * Real.pi := by
        rw [inv_div, div_eq_inv_mul]
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · have := hμ.massRadius_pos ζ
      rw [hdens ζ]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (hratio ζ hζ).1 2
  · refine (sigmaMeasure_ball_le hr.le (c := K ^ 2) (by positivity) hρz fun ζ hζ ↦ ?_).trans ?_
    · have hρζ := hμ.massRadius_pos ζ
      rw [hdens ζ]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (hratio ζ hζ).2 2
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [mul_comm]
      exact le_max_left _ _

/-- `σ = ρ⁻² dm` is finite on discs (so it is locally finite and σ-finite). -/
theorem IsDoublingMeasure.sigmaMeasure_ball_lt_top {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) (z : ℂ) (r : ℝ) : sigmaMeasure μ (ball z r) < ∞ := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, measure_empty]
    exact ENNReal.zero_lt_top
  have hρ := h.massRadius_pos z
  obtain ⟨A, -, hσ⟩ := sigma_rhoBall_bounds Cd (r / massRadius μ z)
  have := (hσ μ h z (r / massRadius μ z) (by positivity) le_rfl).2
  rw [rhoBall, div_mul_cancel₀ r hρ.ne'] at this
  exact this.trans_lt ENNReal.ofReal_lt_top

/-- **Remark 2, (b')** (p. 870): `lim_{r → ∞} sup_z ∫_{|ζ - z| ≥ rρ(z)} dμ(ζ)/d_φ^m(z,ζ) = 0`,
with `1/d_φ^m` replaced by `(1 + |z-ζ|/ρ(z))^{-m}` (comparable to `(ρ(z)/|z-ζ|)^m` on the domain
of integration), in the form: for every `ε > 0` there is `R` with the tail integral `≤ ε` for all
`z` and all `μ`. -/
theorem remark2 (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in (rhoBall μ z R)ᶜ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := by
  obtain ⟨B, s, hB, hs, hμb⟩ := exists_measure_rhoBall_le Cd
  refine ⟨s + 1, by positivity, fun m hm ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < 2 * B * 2 ^ s))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 ^ K, by positivity, fun μ hμ z ↦ ?_⟩
  refine (lintegral_compl_ball_rpow_le μ z (hμ.massRadius_pos z) hB.le (by linarith) hm
    (fun k ↦ hμb μ hμ z _ (one_le_pow₀ one_le_two)) K).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [lt_div_iff₀ (by positivity)] at hK
  linarith

/-- **Remark 2, decay measured at the variable of integration**: the tails
`∫_{|z-ζ| ≥ Rρ(ζ)} (1 + |z-ζ|/ρ(ζ))^{-m} dμ(ζ)` tend to `0` as `R → ∞`, uniformly in `z` and
`μ`. -/
theorem remark2' (Cd : ℝ≥0) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, m₀ ≤ m → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z : ℂ,
        ∫⁻ ζ in {ζ | R * massRadius μ ζ ≤ dist z ζ}, ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ ≤
          ENNReal.ofReal ε := by
  obtain ⟨m₀, hm₀, hr2⟩ := remark2 Cd
  obtain ⟨A, δ, hA, hδ, -, hC⟩ := one_add_qdist_rpow_le Cd
  refine ⟨m₀ / δ, by positivity, fun m hm ε hε ↦ ?_⟩
  have hmδ : m₀ ≤ m * δ := by rwa [div_le_iff₀ hδ] at hm
  have hm0 : 0 ≤ m := (div_pos hm₀ hδ).le.trans hm
  have hAm : 0 < A ^ m := Real.rpow_pos_of_pos (by linarith) m
  obtain ⟨R₂, hR₂, hR₂b⟩ := hr2 (m * δ) hmδ (ε / A ^ m) (by positivity)
  refine ⟨(A * (1 + R₂)) ^ δ⁻¹, by positivity, fun μ hμ z ↦ ?_⟩
  have hsub : {ζ | (A * (1 + R₂)) ^ δ⁻¹ * massRadius μ ζ ≤ dist z ζ} ⊆ (rhoBall μ z R₂)ᶜ := by
    intro ζ hζ
    replace hζ : (A * (1 + R₂)) ^ δ⁻¹ * massRadius μ ζ ≤ dist z ζ := hζ
    have hρζ := hμ.massRadius_pos ζ
    have hρz := hμ.massRadius_pos z
    have hq : (A * (1 + R₂)) ^ δ⁻¹ ≤ qdist μ ζ z := by
      rw [qdist, dist_comm, le_div_iff₀ hρζ]
      exact hζ
    have h1 : A * (1 + R₂) ≤ (1 + qdist μ ζ z) ^ δ := by
      calc A * (1 + R₂) = ((A * (1 + R₂)) ^ δ⁻¹) ^ δ :=
            (Real.rpow_inv_rpow (by positivity) hδ.ne').symm
        _ ≤ (1 + qdist μ ζ z) ^ δ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
    have h2 := (h1.trans (hC μ hμ ζ z))
    have h3 : R₂ ≤ qdist μ z ζ := by
      have := le_of_mul_le_mul_left h2 (by linarith : 0 < A)
      linarith
    rw [qdist, le_div_iff₀ hρz] at h3
    simp only [rhoBall, mem_compl_iff, mem_ball, not_lt]
    rw [dist_comm]
    exact h3
  calc ∫⁻ ζ in {ζ | (A * (1 + R₂)) ^ δ⁻¹ * massRadius μ ζ ≤ dist z ζ},
        ENNReal.ofReal ((1 + qdist μ ζ z) ^ (-m)) ∂μ
      ≤ ∫⁻ ζ in {ζ | (A * (1 + R₂)) ^ δ⁻¹ * massRadius μ ζ ≤ dist z ζ},
          ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂μ :=
        lintegral_mono fun ζ ↦ ofReal_one_add_qdist_rpow_neg_le hA hm0 (hC μ hμ) z ζ
    _ ≤ ∫⁻ ζ in (rhoBall μ z R₂)ᶜ,
          ENNReal.ofReal (A ^ m) * ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂μ :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal (A ^ m) *
          ∫⁻ ζ in (rhoBall μ z R₂)ᶜ, ENNReal.ofReal ((1 + qdist μ z ζ) ^ (-(m * δ))) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (A ^ m) * ENNReal.ofReal (ε / A ^ m) := by
        gcongr
        exact hR₂b μ hμ z
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hAm.le]
        congr 1
        field_simp

end MMO
