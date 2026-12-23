/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals
public import AnalysisToolkit.Complex.Polar
public import AnalysisToolkit.Complex.WeakLaplacian
public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The canonical example of a doubling weight

For `β > 0` the function `φ(z) = |z|^β` is a doubling weight with `Δφ = β² |z|^{β-2} dm`
(`example_rpow`, `isDoublingWeight_rpow`).

The auxiliary results are: a continuous function which is `C²` off one point, with locally
integrable Laplacian, satisfies `∫ φ Δχ = ∫ Δφ χ` (cut-off argument around the point), and a
density comparable to `|z|^γ`, `γ > -2`, defines a doubling measure with `ρ(z) ≃ (1 + |z|)^{-γ/2}`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO.Calc

/-! ### Helpers -/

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
  have h : ddbar f z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_ddbar_subset _ h)
  rw [laplacian_eq_four_mul_ddbar, h, mul_zero]

/-! ### The scaled bump -/

/-- A fixed bump on `ℂ`: `1` on `D̄(0,1)`, supported in `D(0,2)`. -/
def bumpB : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The scaled bump `b_ε(z) = B((z - a)/ε)`. -/
def scaledBump (a : ℂ) (ε : ℝ) (z : ℂ) : ℝ :=
  bumpB (ε⁻¹ • (z - a))

theorem contDiff_bumpB (n : ℕ) : ContDiff ℝ n (bumpB : ℂ → ℝ) :=
  bumpB.contDiff.of_le (by exact_mod_cast le_top)

theorem scaledBump_eq_comp (a : ℂ) (ε : ℝ) :
    scaledBump a ε =
      fun z ↦ ((bumpB : ℂ → ℝ) ∘ (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) (z - a) := by
  funext z
  simp [scaledBump]

theorem contDiff_scaledBump (a : ℂ) (ε : ℝ) (n : ℕ) : ContDiff ℝ n (scaledBump a ε) := by
  rw [scaledBump_eq_comp]
  exact ((contDiff_bumpB n).comp (ContinuousLinearMap.contDiff _)).comp
    (contDiff_id.sub contDiff_const)

theorem scaledBump_nonneg (a : ℂ) (ε : ℝ) (z : ℂ) : 0 ≤ scaledBump a ε z :=
  bumpB.nonneg

theorem scaledBump_le_one (a : ℂ) (ε : ℝ) (z : ℂ) : scaledBump a ε z ≤ 1 :=
  bumpB.le_one

theorem norm_smul_sub_eq {a z : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ‖ε⁻¹ • (z - a)‖ = ε⁻¹ * dist z a := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, dist_eq_norm]

theorem scaledBump_eq_one {a z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : dist z a ≤ ε) :
    scaledBump a ε z = 1 := by
  apply bumpB.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul_sub_eq hε]
  change ε⁻¹ * dist z a ≤ 1
  rw [inv_mul_le_iff₀ hε]
  linarith

theorem scaledBump_eq_zero {a z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : 2 * ε ≤ dist z a) :
    scaledBump a ε z = 0 := by
  apply bumpB.zero_of_le_dist
  rw [dist_zero_right, norm_smul_sub_eq hε]
  change 2 ≤ ε⁻¹ * dist z a
  rw [le_inv_mul_iff₀ hε]
  linarith

/-- `‖D^j b_ε(z)‖ ≤ ε^{-j} ‖D^j B((z - a)/ε)‖`. -/
theorem norm_iteratedFDeriv_scaledBump_le {a : ℂ} {ε : ℝ} (hε : 0 < ε) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (scaledBump a ε) z‖ ≤
      ε⁻¹ ^ j * ‖iteratedFDeriv ℝ j (bumpB : ℂ → ℝ) (ε⁻¹ • (z - a))‖ := by
  set L : ℂ →L[ℝ] ℂ := ε⁻¹ • ContinuousLinearMap.id ℝ ℂ with hL
  have hLn : ‖L‖ ≤ ε⁻¹ := by
    refine (norm_smul_le ε⁻¹ (ContinuousLinearMap.id ℝ ℂ)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    calc ε⁻¹ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ ε⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.2 hε.le)
      _ = ε⁻¹ := mul_one _
  rw [scaledBump_eq_comp, iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right (contDiff_bumpB j) (z - a) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hLz : L (z - a) = ε⁻¹ • (z - a) := by simp [hL]
  rw [hLz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hLn j) (norm_nonneg _)

/-! ### Bounds on the Laplacian -/

/-- `|Δf(z)| ≤ 2‖D²f(z)‖`. -/
theorem abs_laplacian_le (f : ℂ → ℝ) (z : ℂ) :
    |Laplacian.laplacian f z| ≤ 2 * ‖iteratedFDeriv ℝ 2 f z‖ := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h1 : ∀ v : ℂ, ‖v‖ = 1 →
      |iteratedFDeriv ℝ 2 f z ![v, v]| ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
    intro v hv
    have := (iteratedFDeriv ℝ 2 f z).le_opNorm ![v, v]
    simpa [Fin.prod_univ_two, hv] using this
  calc _ ≤ |iteratedFDeriv ℝ 2 f z ![1, 1]| + |iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]| :=
        abs_add_le _ _
    _ ≤ _ := by linarith [h1 1 (by simp), h1 Complex.I (by simp)]

/-- The derivatives of order `≤ 2` of a `C²` function with compact support are bounded. -/
theorem exists_bound_iteratedFDeriv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ N := by
  have h : ∀ i : ℕ, i ≤ 2 → ∃ C, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ C := fun i hi ↦
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  obtain ⟨C0, h0⟩ := h 0 (by norm_num)
  obtain ⟨C1, h1⟩ := h 1 (by norm_num)
  obtain ⟨C2, h2⟩ := h 2 le_rfl
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), fun i hi z ↦ ?_⟩
  interval_cases i
  · exact (h0 z).trans (le_max_of_le_left (le_max_left _ _))
  · exact (h1 z).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h2 z).trans (le_max_of_le_right (le_max_left _ _))

/-- **The key estimate**: `|Δ(χ b_ε)| ≤ K ε⁻²` for `0 < ε ≤ 1`, with `K` independent of `ε`. -/
theorem exists_bound_laplacian_mul_scaledBump {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) (a : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z,
      |Laplacian.laplacian (fun w ↦ χ w * scaledBump a ε w) z| ≤ K * ε⁻¹ ^ 2 := by
  obtain ⟨N, hN, hNb⟩ := exists_bound_iteratedFDeriv hχ hc
  obtain ⟨M, hM, hMb⟩ := exists_bound_iteratedFDeriv (contDiff_bumpB 2) bumpB.hasCompactSupport
  refine ⟨8 * N * M, by positivity, fun ε hε hε1 z ↦ ?_⟩
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hb : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (scaledBump a ε) z‖ ≤ M * ε⁻¹ ^ 2 := by
    intro j hj
    refine (norm_iteratedFDeriv_scaledBump_le hε j z).trans ?_
    rw [mul_comm M]
    exact mul_le_mul (pow_le_pow_right₀ hinv hj) (hMb j hj _) (norm_nonneg _) (by positivity)
  have hL := norm_iteratedFDeriv_mul_le hχ (contDiff_scaledBump a ε 2) z (n := 2) le_rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul] at hL
  have h0 := mul_le_mul (hNb 0 (by norm_num) z) (hb (2 - 0) (by norm_num)) (norm_nonneg _) hN
  have h1 := mul_le_mul (hNb 1 (by norm_num) z) (hb (2 - 1) (by norm_num)) (norm_nonneg _) hN
  have h2 := mul_le_mul (hNb 2 le_rfl z) (hb (2 - 2) (by norm_num)) (norm_nonneg _) hN
  refine (abs_laplacian_le _ z).trans ?_
  linarith

/-! ### The cut-off argument -/

theorem tsupport_mul_scaledBump_subset (χ : ℂ → ℝ) {a : ℂ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun w ↦ χ w * scaledBump a ε w) ⊆ closedBall a (2 * ε) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [mem_closedBall]
  by_contra h
  exact hz (by
    change χ z * scaledBump a ε z = 0
    rw [scaledBump_eq_zero hε (not_le.1 h).le, mul_zero])

theorem tsupport_mul_one_sub_scaledBump_subset (χ : ℂ → ℝ) {a : ℂ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun w ↦ χ w * (1 - scaledBump a ε w)) ⊆ {a}ᶜ := by
  have hsub : tsupport (fun w ↦ χ w * (1 - scaledBump a ε w)) ⊆ (ball a ε)ᶜ := by
    refine closure_minimal (fun z hz ↦ ?_) isOpen_ball.isClosed_compl
    intro hzb
    exact hz (by
      change χ z * (1 - scaledBump a ε z) = 0
      rw [scaledBump_eq_one hε (mem_ball.1 hzb).le, sub_self, mul_zero])
  intro z hz hza
  rw [mem_singleton_iff] at hza
  subst hza
  exact hsub hz (mem_ball_self hε)

/-- The identity `∫ φ Δχ = ∫ Δφ χ(1 - b_ε) + ∫ (φ - φ(a)) Δ(χ b_ε)`, for a fixed cut-off `b_ε`
(the integral of `Δ(χ b_ε)` vanishes). -/
theorem integral_mul_laplacian_cutoff_split {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z, φ z * Laplacian.laplacian χ z =
      (∫ z, Laplacian.laplacian φ z * (χ z * (1 - scaledBump a ε z))) +
        ∫ z, (φ z - φ a) * Laplacian.laplacian (fun w ↦ χ w * scaledBump a ε w) z := by
  set ψ : ℂ → ℝ := fun w ↦ χ w * scaledBump a ε w with hψdef
  set θ : ℂ → ℝ := fun w ↦ χ w * (1 - scaledBump a ε w) with hθdef
  have hψ2 : ContDiff ℝ 2 ψ := hχ.mul (contDiff_scaledBump a ε 2)
  have hθ2 : ContDiff ℝ 2 θ := hχ.mul (contDiff_const.sub (contDiff_scaledBump a ε 2))
  have hψc : HasCompactSupport ψ := hc.mul_right
  have hθc : HasCompactSupport θ := hc.mul_right
  have hsplit : χ = θ + ψ := by
    funext w
    simp only [hθdef, hψdef, Pi.add_apply]
    ring
  have hΔsplit : ∀ z, Laplacian.laplacian χ z =
      Laplacian.laplacian θ z + Laplacian.laplacian ψ z := fun z ↦ by
    conv_lhs => rw [hsplit]
    exact hθ2.contDiffAt.laplacian_add hψ2.contDiffAt
  have hint : ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun z ↦ φ z * Laplacian.laplacian f z) := fun f hf hfc ↦
    (hφ.mul (hf.continuous_laplacian)).integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian hfc).mul_left
  -- `∫ Δ(χ b_ε) = 0`
  have hzero : ∫ z, Laplacian.laplacian ψ z = 0 := by
    have h := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume)
      isOpen_univ (U := fun _ ↦ (1 : ℝ))
      contDiffOn_const hψ2 hψc (subset_univ _)
    simpa [InnerProductSpace.laplacian_const] using h
  have e1 : ∫ z, φ z * Laplacian.laplacian χ z =
      (∫ z, φ z * Laplacian.laplacian θ z) + ∫ z, φ z * Laplacian.laplacian ψ z := by
    rw [← integral_add (hint _ hθ2 hθc) (hint _ hψ2 hψc)]
    congr 1
    funext z
    rw [hΔsplit z, mul_add]
  have e2 : ∫ z, φ z * Laplacian.laplacian θ z = ∫ z, Laplacian.laplacian φ z * θ z :=
    integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) isOpen_compl_singleton h2 hθ2 hθc
      (tsupport_mul_one_sub_scaledBump_subset χ hε)
  have e3 : ∫ z, (φ z - φ a) * Laplacian.laplacian ψ z =
      ∫ z, φ z * Laplacian.laplacian ψ z := by
    simp_rw [sub_mul]
    rw [integral_sub (hint _ hψ2 hψc)
      (((hψ2.continuous_laplacian).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian hψc)).const_mul (φ a)), integral_const_mul,
      hzero, mul_zero, sub_zero]
  rw [e1, e2, e3]

/-- First term: `∫ Δφ χ (1 - b_ε) → ∫ Δφ χ` as `ε = 1/(n+1) → 0` (dominated convergence). -/
theorem tendsto_integral_laplacian_mul_cutoff {φ : ℂ → ℝ} {a : ℂ}
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    Tendsto (fun n : ℕ ↦ ∫ z, Laplacian.laplacian φ z *
        (χ z * (1 - scaledBump a (1 / ((n : ℝ) + 1)) z))) atTop
      (𝓝 (∫ z, Laplacian.laplacian φ z * χ z)) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  set θ : ℕ → ℂ → ℝ := fun n w ↦ χ w * (1 - scaledBump a (ε n) w) with hθdef
  have hθ2 : ∀ n, ContDiff ℝ 2 (θ n) := fun n ↦
    hχ.mul (contDiff_const.sub (contDiff_scaledBump a (ε n) 2))
  change Tendsto (fun n ↦ ∫ z, Laplacian.laplacian φ z * θ n z) atTop
      (𝓝 (∫ z, Laplacian.laplacian φ z * χ z))
  have hbound : Integrable (fun z ↦ Laplacian.laplacian φ z * χ z) := by
    simpa [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hχ.continuous hc
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖Laplacian.laplacian φ z * χ z‖)
    (fun n ↦ hloc.aestronglyMeasurable.mul (hθ2 n).continuous.aestronglyMeasurable)
    hbound.norm (fun n ↦ Eventually.of_forall fun z ↦ ?_) ?_
  · simp only [hθdef, norm_mul]
    have h01 : ‖1 - scaledBump a (ε n) z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [scaledBump_nonneg a (ε n) z, scaledBump_le_one a (ε n) z]
    calc ‖Laplacian.laplacian φ z‖ * (‖χ z‖ * ‖1 - scaledBump a (ε n) z‖)
        ≤ ‖Laplacian.laplacian φ z‖ * (‖χ z‖ * 1) := by gcongr
      _ = ‖Laplacian.laplacian φ z‖ * ‖χ z‖ := by rw [mul_one]
  · have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ a := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hae] with z hz
    have hd : 0 < dist z a := dist_pos.2 hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hd)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hεn : ε n ≤ ε N := by
      simp only [hεdef]
      gcongr
    have : 2 * ε n ≤ dist z a := by
      have : ε N < dist z a / 2 := hN
      linarith
    simp only [hθdef, scaledBump_eq_zero (hε n) this, sub_zero, mul_one]

/-- Second term: `∫ (φ - φ(a)) Δ(χ b_ε) → 0` as `ε = 1/(n+1) → 0` (continuity of `φ` at `a`). -/
theorem tendsto_integral_sub_mul_laplacian_cutoff {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    Tendsto (fun n : ℕ ↦ ∫ z, (φ z - φ a) * Laplacian.laplacian
        (fun w ↦ χ w * scaledBump a (1 / ((n : ℝ) + 1)) w) z) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n ↦ by
    rw [hεdef, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set ψ : ℕ → ℂ → ℝ := fun n w ↦ χ w * scaledBump a (ε n) w
  change Tendsto (fun n ↦ ∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z) atTop (𝓝 0)
  obtain ⟨K, hK, hKb⟩ := exists_bound_laplacian_mul_scaledBump hχ hc a
  -- the bound `|∫ (φ - φ a) Δψ| ≤ 4π K η`
  have hest : ∀ n (η : ℝ), (∀ z ∈ closedBall a (2 * ε n), |φ z - φ a| ≤ η) →
      ‖∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z‖ ≤ 4 * Real.pi * K * η := by
    intro n η hη
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη a (mem_closedBall_self (by
      linarith [hε n])))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall a (2 * ε n))
      (fun z hz ↦ by
        rw [laplacian_eq_zero_of_notMem_tsupport
          (fun h ↦ hz (tsupport_mul_scaledBump_subset χ (hε n) h)), mul_zero])]
    have hvol : volume (closedBall a (2 * ε n)) < ⊤ := measure_closedBall_lt_top
    refine (norm_setIntegral_le_of_norm_le_const (C := η * (K * (ε n)⁻¹ ^ 2)) hvol
      fun z hz ↦ ?_).trans (le_of_eq ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hη z hz) (hKb (ε n) (hε n) (hε1 n) z) (abs_nonneg _) hη0
    · rw [Measure.real, Complex.volume_closedBall]
      have h2ε : 0 ≤ 2 * ε n := by linarith [hε n]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h2ε,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      have := (hε n).ne'
      field_simp
      ring
  rw [Metric.tendsto_atTop]
  intro η' hη'
  set K' := 4 * Real.pi * K
  set η := η' / (K' + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hφ.continuousAt η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hεn : ε n ≤ ε N := by
    simp only [hεdef]
    gcongr
  have hball : ∀ z ∈ closedBall a (2 * ε n), |φ z - φ a| ≤ η := by
    intro z hz
    have hz' : dist z a < δ := by
      have : ε N < δ / 2 := hN
      linarith [mem_closedBall.1 hz]
    exact (hδb hz').le
  rw [dist_zero_right]
  calc ‖∫ z, (φ z - φ a) * Laplacian.laplacian (ψ n) z‖ ≤ K' * η := hest n η hball
    _ < η' := by
      rw [hηdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **A point is removable for the weak Laplacian of a continuous function.**  If `φ` is
continuous, `C²` off `a`, and `Δφ` (pointwise, off `a`) is locally integrable, then
`∫ φ Δχ = ∫ Δφ χ` for every `C²` function `χ` with compact support. -/
theorem integral_mul_laplacian_of_contDiffOn_compl {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ)
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∫ z, φ z * Laplacian.laplacian χ z = ∫ z, Laplacian.laplacian φ z * χ z := by
  have hid := fun n : ℕ ↦ integral_mul_laplacian_cutoff_split hφ h2 hχ hc
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := (tendsto_integral_laplacian_mul_cutoff (a := a) hloc hχ hc).add
    (tendsto_integral_sub_mul_laplacian_cutoff (a := a) hφ hχ hc)
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hid n) hlim

/-! ### `φ(z) = |z|^β` -/

theorem norm_rpow_eq_comp_normSq (β : ℝ) :
    (fun z : ℂ ↦ ‖z‖ ^ β) = fun w ↦ (‖w‖ ^ 2) ^ (β / 2) := by
  funext w
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
  congr 1
  push_cast
  ring

theorem contDiffAt_norm_rpow (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ β) z := by
  have hs : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [norm_rpow_eq_comp_normSq]
  exact (Real.contDiffAt_rpow_const_of_ne hs).comp z (contDiff_norm_sq ℝ).contDiffAt

/-- `Δ|z|^β = β² |z|^{β-2}` for `z ≠ 0`. -/
theorem laplacian_norm_rpow (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ β) z = β ^ 2 * ‖z‖ ^ (β - 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs0 : 0 < ‖z‖ ^ 2 := by positivity
  rw [norm_rpow_eq_comp_normSq, laplacian_eq_four_mul_ddbar,
    ddbar_comp_norm_sq (Real.contDiffAt_rpow_const_of_ne hs0.ne')]
  have d1 : deriv (fun x : ℝ ↦ x ^ (β / 2)) (‖z‖ ^ 2) =
      β / 2 * (‖z‖ ^ 2) ^ (β / 2 - 1) := by
    simpa using Real.iter_deriv_rpow_const (β / 2) (‖z‖ ^ 2) 1
  have d2 : deriv (deriv fun x : ℝ ↦ x ^ (β / 2)) (‖z‖ ^ 2) =
      β / 2 * (β / 2 - 1) * (‖z‖ ^ 2) ^ (β / 2 - 2) := by
    have h := Real.iter_deriv_rpow_const (β / 2) (‖z‖ ^ 2) 2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      Function.id_comp] at h
    rw [h]
    simp [descPochhammer_succ_right]
  rw [d1, d2]
  set s := ‖z‖ ^ 2 with hsdef
  have hsβ : s ^ (β / 2) = ‖z‖ ^ β := congrFun (norm_rpow_eq_comp_normSq β).symm z
  rw [Real.rpow_sub hs0, Real.rpow_sub hs0, Real.rpow_one, Real.rpow_two, hsβ,
    Real.rpow_sub hn, Real.rpow_two]
  rw [hsdef]
  field_simp
  ring

theorem locallyIntegrable_of_withDensity_ball_lt_top {W : ℂ → ℝ} (hW : Measurable W)
    (h0 : ∀ z, 0 ≤ W z)
    (hball : ∀ (z : ℂ) (r : ℝ), (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) < ⊤) :
    LocallyIntegrable W := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, hW.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
  have := hball x 1
  rwa [withDensity_apply _ measurableSet_ball] at this

end MMO.Calc

namespace MMO.ExMeasure

/-! ## Real-variable inequalities -/

/-- If `a ≤ x ≤ a⁻¹` (`0 < a`), then `a^{|γ|} ≤ x^γ ≤ (a⁻¹)^{|γ|}`. -/
theorem rpow_mem_of_mem_Icc {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a⁻¹) (γ : ℝ) :
    a ^ |γ| ≤ x ^ γ ∧ x ^ γ ≤ a⁻¹ ^ |γ| := by
  have hx : 0 < x := ha.trans_le hax
  have h1 : |Real.log x| ≤ -Real.log a := by
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [Real.log_le_log ha hax]
    · have := Real.log_le_log hx hxa
      rwa [Real.log_inv] at this
  have h2 : |Real.log x * γ| ≤ -Real.log a * |γ| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have h3 := abs_le.1 h2
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (inv_pos.2 ha),
    Real.log_inv]
  constructor
  · exact Real.exp_le_exp.2 (by linarith)
  · exact Real.exp_le_exp.2 (by linarith)

/-- If `y/4 ≤ x ≤ 4y`, then `4^{-|γ|} y^γ ≤ x^γ ≤ 4^{|γ|} y^γ`. -/
theorem rpow_comparable {x y : ℝ} (hy : 0 < y) (h1 : y / 4 ≤ x) (h2 : x ≤ 4 * y) (γ : ℝ) :
    (1 / 4) ^ |γ| * y ^ γ ≤ x ^ γ ∧ x ^ γ ≤ 4 ^ |γ| * y ^ γ := by
  have hx : 0 < x := (by positivity : 0 < y / 4).trans_le h1
  have hq1 : 1 / 4 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
  have hq2 : x / y ≤ (1 / 4)⁻¹ := by rw [div_le_iff₀ hy]; norm_num; linarith
  obtain ⟨l, u⟩ := rpow_mem_of_mem_Icc (by norm_num) hq1 hq2 γ
  have hxy : x ^ γ = (x / y) ^ γ * y ^ γ := by
    rw [← Real.mul_rpow (div_pos hx hy).le hy.le, div_mul_cancel₀ _ hy.ne']
  have hyγ : 0 < y ^ γ := Real.rpow_pos_of_pos hy γ
  norm_num at u
  rw [hxy]
  exact ⟨mul_le_mul_of_nonneg_right l hyγ.le, mul_le_mul_of_nonneg_right u hyγ.le⟩

/-! ## The comparison volume `V(z, r) = r² max(|z|, r)^γ` -/

/-- `V(z, r) = r² max(|z|, r)^γ`, the size of `μ(D(z, r))` for a density `≃ |ζ|^γ`. -/
def rpowVol (γ : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  r ^ 2 * max ‖z‖ r ^ γ

theorem rpowVol_pos (γ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) : 0 < rpowVol γ z r :=
  mul_pos (pow_pos hr 2) (Real.rpow_pos_of_pos (lt_max_of_lt_right hr) γ)

/-- Doubling of `V`: `V(z, 2r) ≤ 4 · 4^{|γ|} V(z, r)`. -/
theorem rpowVol_two_mul_le (γ : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    rpowVol γ z (2 * r) ≤ 4 * 4 ^ |γ| * rpowVol γ z r := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  have h1 : max ‖z‖ r / 4 ≤ max ‖z‖ (2 * r) := by
    have : max ‖z‖ r ≤ max ‖z‖ (2 * r) := max_le_max le_rfl (by linarith)
    linarith
  have h2 : max ‖z‖ (2 * r) ≤ 4 * max ‖z‖ r := by
    refine max_le ?_ ?_
    · linarith [le_max_left ‖z‖ r]
    · linarith [le_max_right ‖z‖ r]
  have := (rpow_comparable hM h1 h2 γ).2
  unfold rpowVol
  calc (2 * r) ^ 2 * max ‖z‖ (2 * r) ^ γ = 4 * r ^ 2 * max ‖z‖ (2 * r) ^ γ := by ring
    _ ≤ 4 * r ^ 2 * (4 ^ |γ| * max ‖z‖ r ^ γ) := by gcongr
    _ = 4 * 4 ^ |γ| * (r ^ 2 * max ‖z‖ r ^ γ) := by ring

/-- Growth of `V`: `V(z, L r) ≥ L^m V(z, r)` for `L ≥ 1`, with `m = 2 + min(γ, 0) > 0`. -/
theorem rpowVol_mul_ge (γ : ℝ) (z : ℂ) {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) :
    L ^ (2 + min γ 0) * rpowVol γ z r ≤ rpowVol γ z (L * r) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  set M₁ := max ‖z‖ r with hM₁
  set M₂ := max ‖z‖ (L * r) with hM₂
  have hM₁0 : 0 < M₁ := lt_max_of_lt_right hr
  have hr' : r ≤ L * r := le_mul_of_one_le_left hr.le hL
  have h12 : M₁ ≤ M₂ := max_le_max le_rfl hr'
  have h21 : M₂ ≤ L * M₁ := by
    refine max_le ?_ ?_
    · exact (le_max_left ‖z‖ r).trans (le_mul_of_one_le_left hM₁0.le hL)
    · exact mul_le_mul_of_nonneg_left (le_max_right ‖z‖ r) hL0.le
  set q := M₂ / M₁ with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hM₁0]; linarith
  have hqL : q ≤ L := by rw [hq, div_le_iff₀ hM₁0]; linarith
  have hM₂q : M₂ = q * M₁ := by rw [hq, div_mul_cancel₀ _ hM₁0.ne']
  have hqγ : L ^ min γ 0 ≤ q ^ γ :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) hqL (min_le_right _ _)).trans
      (Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _))
  unfold rpowVol
  rw [← hM₁, ← hM₂, hM₂q, Real.mul_rpow (by linarith) hM₁0.le, Real.rpow_add hL0,
    Real.rpow_two]
  calc L ^ 2 * L ^ min γ 0 * (r ^ 2 * M₁ ^ γ) = L ^ 2 * r ^ 2 * (L ^ min γ 0 * M₁ ^ γ) := by
        ring
    _ ≤ L ^ 2 * r ^ 2 * (q ^ γ * M₁ ^ γ) := by gcongr
    _ = (L * r) ^ 2 * (q ^ γ * M₁ ^ γ) := by ring

/-- At the scale `r₀ = (1 + |z|)^{-γ/2}`, `V(z, r₀) ≃ 1` (for `γ > -2`). -/
theorem rpowVol_scale_bounds {γ : ℝ} (hγ : -2 < γ) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ ∀ z : ℂ,
      k₁ ≤ rpowVol γ z ((1 + ‖z‖) ^ (-γ / 2)) ∧ rpowVol γ z ((1 + ‖z‖) ^ (-γ / 2)) ≤ k₂ := by
  set q₀ : ℝ := min (1 / 2) ((2 : ℝ) ^ (-γ / 2 - 1))
  have hq₀0 : 0 < q₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hq₀1 : q₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨q₀ ^ |γ|, q₀⁻¹ ^ |γ|, Real.rpow_pos_of_pos hq₀0 _,
    Real.rpow_pos_of_pos (inv_pos.2 hq₀0) _, fun z ↦ ?_⟩
  set t := 1 + ‖z‖
  have ht1 : 1 ≤ t := by linarith [norm_nonneg z]
  have ht0 : 0 < t := by linarith
  set r₀ := t ^ (-γ / 2) with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos ht0 _
  set M := max ‖z‖ r₀ with hM
  have hM0 : 0 < M := lt_max_of_lt_right hr₀0
  -- `V(z, r₀) = (M / t)^γ`
  have hV : rpowVol γ z r₀ = (M / t) ^ γ := by
    unfold rpowVol
    rw [← hM, Real.div_rpow hM0.le ht0.le, ← Real.rpow_natCast, hr₀, ← Real.rpow_mul ht0.le]
    rw [show -γ / 2 * ((2 : ℕ) : ℝ) = -γ by push_cast; ring, Real.rpow_neg ht0.le]
    ring
  -- `q₀ t ≤ M ≤ t`
  have hMt : M ≤ t := by
    refine max_le (by linarith) ?_
    calc r₀ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      _ = t := Real.rpow_one t
  have hMq : q₀ * t ≤ M := by
    rcases le_or_gt 1 ‖z‖ with hz | hz
    · calc q₀ * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
        _ ≤ ‖z‖ := by linarith
        _ ≤ M := le_max_left _ _
    · have ht2 : t ≤ 2 := by linarith
      have h1 : (2 : ℝ) ^ (-γ / 2 - 1) ≤ t ^ (-γ / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 ht2 (by linarith)
      have h2 : t ^ (-γ / 2 - 1) * t = r₀ := by
        rw [Real.rpow_sub ht0, Real.rpow_one, div_mul_cancel₀ _ ht0.ne']
      calc q₀ * t ≤ (2 : ℝ) ^ (-γ / 2 - 1) * t :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
        _ ≤ t ^ (-γ / 2 - 1) * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ = r₀ := h2
        _ ≤ M := le_max_right _ _
  have hlo : q₀ ≤ M / t := by rw [le_div_iff₀ ht0]; exact hMq
  have hhi : M / t ≤ q₀⁻¹ := by
    rw [div_le_iff₀ ht0]
    calc M ≤ t := hMt
      _ ≤ q₀⁻¹ * t := le_mul_of_one_le_left ht0.le (one_le_inv₀ hq₀0 |>.2 hq₀1)
  rw [hV]
  exact rpow_mem_of_mem_Icc hq₀0 hlo hhi γ

/-! ## Polar coordinates -/

/-- `∫_{D(0,R)} |ζ|^γ dm = 2π R^{γ+2}/(γ+2)` for `γ > -2`. -/
theorem lintegral_ball_zero_norm_rpow {γ : ℝ} (hγ : -2 < γ) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ γ) =
      ENNReal.ofReal (2 * Real.pi * (R ^ (γ + 2) / (γ + 2))) := by
  have hF : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ γ) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)
  have h := setLIntegral_ball_comp_norm_sub 0 R hF
  simp only [sub_zero] at h
  rw [h]
  have h1 : ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal s * ENNReal.ofReal (s ^ γ) =
      ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ (γ + 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul hs.1.le, Real.rpow_add hs.1, Real.rpow_one, mul_comm]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (γ + 1)) (Ioo 0 R) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by linarith)).1).mono_set
      Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun s : ℝ ↦ s ^ (γ + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  congr 2
  ring_nf

/-! ## `μ(D(z, r)) ≃ V(z, r)` -/

/-- For `2 r < |z|`, the disc `D(z, r)` misses `D(0, max(|z|, r)/4)`. -/
private theorem ball_inter_small_eq_empty {z : ℂ} {r : ℝ} (hr : 0 < r) (h2r : 2 * r < ‖z‖) :
    ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4) = ∅ := by
  have hMz : max ‖z‖ r = ‖z‖ := max_eq_left (by linarith)
  refine eq_empty_of_forall_notMem fun ζ hζ ↦ ?_
  have h1 := hζ.1
  have h2 := hζ.2
  rw [mem_ball, dist_eq_norm] at h1
  rw [mem_ball, dist_zero_right, hMz] at h2
  have := norm_le_norm_add_norm_sub' z ζ
  rw [norm_sub_rev] at this
  linarith

/-- The volume of `D(z, r) ∩ D(0, max(|z|, r)/4)` is at most `π r² / 4`. -/
private theorem volume_ball_inter_le {z : ℂ} {r : ℝ} (hr : 0 < r) :
    volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4)) ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  rcases lt_or_ge (2 * r) ‖z‖ with h2r | h2r
  · rw [ball_inter_small_eq_empty hr h2r, measure_empty]
    positivity
  · have hM2 : max ‖z‖ r ≤ 2 * r := max_le h2r (by linarith)
    calc volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4))
        ≤ volume (ball (0 : ℂ) (max ‖z‖ r / 4)) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (Real.pi * (max ‖z‖ r / 4) ^ 2) :=
          volume_ball_eq_ofReal 0 (by positivity)
      _ ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (max ‖z‖ r / 4) ^ 2 ≤ r ^ 2 / 4 := by nlinarith
          nlinarith [Real.pi_pos]

/-- The volume of `D(z, r) ∖ D(0, max(|z|, r)/4)` is at least `3π r² / 4`. -/
private theorem volume_ball_sdiff_ge {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) ≤
      volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := by
  have hvolball : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
    volume_ball_eq_ofReal z hr.le
  have hsplit := measure_inter_add_sdiff (μ := volume) (ball z r)
    (measurableSet_ball (x := (0 : ℂ)) (ε := max ‖z‖ r / 4))
  rw [hvolball] at hsplit
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (Real.pi * r ^ 2 / 4))
    ENNReal.ofReal_ne_top ?_
  calc ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) + ENNReal.ofReal (Real.pi * r ^ 2 / 4)
      = ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ = volume (ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4)) +
          volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := hsplit.symm
    _ ≤ ENNReal.ofReal (Real.pi * r ^ 2 / 4) +
          volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) := by
        gcongr
        exact volume_ball_inter_le hr
    _ = volume (ball z r \ ball (0 : ℂ) (max ‖z‖ r / 4)) +
          ENNReal.ofReal (Real.pi * r ^ 2 / 4) := add_comm _ _

/-- The contribution of the small disc `D(0, max(|z|, r)/4)` to `μ(D(z, r))` (upper bound). -/
private theorem lintegral_inter_small_le {W : ℂ → ℝ} {γ C : ℝ} (hγ : -2 < γ) (hC : 0 < C)
    (hWb : ∀ z : ℂ, z ≠ 0 → W z ≤ C * ‖z‖ ^ γ) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ∫⁻ ζ in ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4), ENNReal.ofReal (W ζ) ≤
      ENNReal.ofReal (C * (4 : ℝ) ^ |γ| * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) := by
  have hM : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  set M := max ‖z‖ r with hMdef
  set B : Set ℂ := ball (0 : ℂ) (M / 4)
  set b₄ : ℝ := (4 : ℝ) ^ |γ|
  have hb₄0 : 0 < b₄ := by positivity
  have hsmall : 2 * r < ‖z‖ → ball z r ∩ B = ∅ := ball_inter_small_eq_empty hr
  have hγ2 : 0 < γ + 2 := by linarith
  rcases lt_or_ge (2 * r) ‖z‖ with h2r | h2r
  · rw [hsmall h2r, Measure.restrict_empty, lintegral_zero_measure]
    positivity
  have hM2 : M ≤ 2 * r := max_le h2r (by linarith)
  have hne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ 0 := by
    have : volume ({0} : Set ℂ) = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.1 this
  have hpow : (M / 4) ^ (γ + 2) ≤ b₄ * M ^ γ * (r ^ 2 / 4) := by
    rw [Real.rpow_add (by positivity), Real.rpow_two]
    have h1 := (rpow_comparable hM (by linarith) (by linarith) γ (x := M / 4)).2
    have h2 : (M / 4) ^ 2 ≤ r ^ 2 / 4 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc ∫⁻ ζ in ball z r ∩ ball (0 : ℂ) (max ‖z‖ r / 4), ENNReal.ofReal (W ζ)
      ≤ ∫⁻ ζ in B, ENNReal.ofReal (W ζ) := lintegral_mono_set inter_subset_right
    _ ≤ ∫⁻ ζ in B, ENNReal.ofReal C * ENNReal.ofReal (‖ζ‖ ^ γ) := by
        refine setLIntegral_mono_ae (by fun_prop) ?_
        filter_upwards [hne] with ζ hζ _
        rw [← ENNReal.ofReal_mul hC.le]
        exact ENNReal.ofReal_le_ofReal (hWb ζ hζ)
    _ = ENNReal.ofReal C * ∫⁻ ζ in B, ENNReal.ofReal (‖ζ‖ ^ γ) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal C * ENNReal.ofReal (2 * Real.pi * ((M / 4) ^ (γ + 2) / (γ + 2))) := by
        rw [lintegral_ball_zero_norm_rpow hγ (by positivity)]
    _ ≤ ENNReal.ofReal C *
          ENNReal.ofReal (2 * Real.pi * (b₄ * M ^ γ * (r ^ 2 / 4) / (γ + 2))) := by
        gcongr
    _ = ENNReal.ofReal (C * b₄ * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) := by
        rw [← ENNReal.ofReal_mul hC.le, rpowVol, ← hMdef]
        congr 1
        field_simp
        ring

/-- **Key estimate**: for a density `W` with `c|ζ|^γ ≤ W(ζ) ≤ C|ζ|^γ`
(`ζ ≠ 0`, `γ > -2`), `μ(D(z, r)) ≃ r² max(|z|, r)^γ` for all `z` and `r > 0`. -/
theorem measure_ball_rpow_bounds {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (z : ℂ) (r : ℝ), 0 < r →
      ENNReal.ofReal (c₁ * rpowVol γ z r) ≤
          (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) ∧
        (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) (ball z r) ≤
          ENNReal.ofReal (c₂ * rpowVol γ z r) := by
  -- `C ≥ c > 0`
  have hcC : c ≤ C := by
    have := hWb 1 one_ne_zero
    simp only [norm_one, Real.one_rpow, mul_one] at this
    exact this.1.trans this.2
  have hC : 0 < C := hc.trans_le hcC
  have hγ2 : 0 < γ + 2 := by linarith
  set a₄ : ℝ := (1 / 4) ^ |γ|
  set b₄ : ℝ := (4 : ℝ) ^ |γ|
  refine ⟨c * a₄ * (3 / 4 * Real.pi), C * b₄ * Real.pi + C * b₄ * (Real.pi / (2 * (γ + 2))),
    by positivity, by positivity, fun z r hr ↦ ?_⟩
  have hWm : Measurable fun z ↦ ENNReal.ofReal (W z) := ENNReal.measurable_ofReal.comp hW
  rw [withDensity_apply _ measurableSet_ball]
  set M := max ‖z‖ r with hMdef
  have hM : 0 < M := lt_max_of_lt_right hr
  set B : Set ℂ := ball (0 : ℂ) (M / 4) with hB
  set S : Set ℂ := ball z r \ B with hS
  -- the density on `S`
  have hWS : ∀ ζ ∈ S, c * a₄ * M ^ γ ≤ W ζ ∧ W ζ ≤ C * b₄ * M ^ γ := by
    intro ζ hζ
    have h1 : M / 4 ≤ ‖ζ‖ := by
      have := hζ.2
      rwa [hB, mem_ball, dist_zero_right, not_lt] at this
    have h2 : ‖ζ‖ ≤ 4 * M := by
      have h := hζ.1
      rw [mem_ball, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' ζ z
      linarith [le_max_left ‖z‖ r, le_max_right ‖z‖ r]
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      linarith
    obtain ⟨l, u⟩ := rpow_comparable hM h1 h2 γ
    obtain ⟨w1, w2⟩ := hWb ζ hζ0
    constructor
    · calc c * a₄ * M ^ γ = c * (a₄ * M ^ γ) := by ring
        _ ≤ c * ‖ζ‖ ^ γ := mul_le_mul_of_nonneg_left l hc.le
        _ ≤ W ζ := w1
    · calc W ζ ≤ C * ‖ζ‖ ^ γ := w2
        _ ≤ C * (b₄ * M ^ γ) := mul_le_mul_of_nonneg_left u hC.le
        _ = C * b₄ * M ^ γ := by ring
  -- the volume of `D(z, r) ∩ B` and of `S`
  have hvolball : volume (ball z r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
    volume_ball_eq_ofReal z hr.le
  have hvolS : ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) ≤ volume S := volume_ball_sdiff_ge hr
  constructor
  · -- lower bound
    calc ENNReal.ofReal (c * a₄ * (3 / 4 * Real.pi) * rpowVol γ z r)
        = ENNReal.ofReal (c * a₄ * M ^ γ) * ENNReal.ofReal (3 / 4 * Real.pi * r ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), rpowVol, ← hMdef]
          ring_nf
      _ ≤ ENNReal.ofReal (c * a₄ * M ^ γ) * volume S := by gcongr
      _ = ∫⁻ _ in S, ENNReal.ofReal (c * a₄ * M ^ γ) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ζ in S, ENNReal.ofReal (W ζ) :=
          setLIntegral_mono hWm fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hWS ζ hζ).1
      _ ≤ ∫⁻ ζ in ball z r, ENNReal.ofReal (W ζ) := lintegral_mono_set sdiff_subset
  · -- upper bound
    rw [← lintegral_inter_add_sdiff _ (ball z r) (measurableSet_ball (x := (0 : ℂ)) (ε := M / 4))]
    rw [← hB, ← hS]
    have hup1 : ∫⁻ ζ in S, ENNReal.ofReal (W ζ) ≤
        ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := by
      calc ∫⁻ ζ in S, ENNReal.ofReal (W ζ) ≤ ∫⁻ _ in S, ENNReal.ofReal (C * b₄ * M ^ γ) :=
            setLIntegral_mono measurable_const fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hWS ζ hζ).2
        _ = ENNReal.ofReal (C * b₄ * M ^ γ) * volume S := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (C * b₄ * M ^ γ) * volume (ball z r) := by
            gcongr
            exact sdiff_subset
        _ = ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := by
            rw [hvolball, ← ENNReal.ofReal_mul (by positivity), rpowVol, ← hMdef]
            ring_nf
    have hup2 := lintegral_inter_small_le hγ hC (fun ζ hζ ↦ (hWb ζ hζ).2) (z := z) hr
    calc (∫⁻ ζ in ball z r ∩ B, ENNReal.ofReal (W ζ)) + ∫⁻ ζ in S, ENNReal.ofReal (W ζ)
        ≤ ENNReal.ofReal (C * b₄ * (Real.pi / (2 * (γ + 2))) * rpowVol γ z r) +
            ENNReal.ofReal (C * b₄ * Real.pi * rpowVol γ z r) := add_le_add hup2 hup1
      _ = ENNReal.ofReal ((C * b₄ * Real.pi + C * b₄ * (Real.pi / (2 * (γ + 2)))) *
            rpowVol γ z r) := by
          have := rpowVol_pos γ z hr
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-! ## Doubling and `ρ(z) ≃ (1 + |z|)^{-γ/2}` -/

/-- The statement of `MMO.isDoublingMeasure_of_rpow_comparable`: a density
comparable to `|z|^γ`, `γ > -2`, is doubling with `ρ(z) ≃ (1 + |z|)^{-γ/2}`. -/
theorem isDoublingMeasure_of_rpow_bounds {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ (Cd : ℝ≥0) (A : ℝ),
      IsDoublingMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (-γ / 2) ≤
          massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ∧
        massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ≤
          A * (1 + ‖z‖) ^ (-γ / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := measure_ball_rpow_bounds hγ hc hW hWb
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := rpowVol_scale_bounds hγ
  set μ := volume.withDensity fun z ↦ ENNReal.ofReal (W z)
  -- doubling
  set Cd : ℝ≥0 := Real.toNNReal (c₂ * (4 * 4 ^ |γ|) / c₁)
  have hCd' : (Cd : ℝ≥0∞) = ENNReal.ofReal (c₂ * (4 * 4 ^ |γ|) / c₁) := rfl
  have hdw : IsDoublingWith μ Cd := by
    intro z r hr
    have hV := rpowVol_two_mul_le γ z hr
    calc μ (ball z (2 * r)) ≤ ENNReal.ofReal (c₂ * rpowVol γ z (2 * r)) :=
          (hb z (2 * r) (by positivity)).2
      _ ≤ ENNReal.ofReal (c₂ * (4 * 4 ^ |γ|) / c₁ * (c₁ * rpowVol γ z r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, mul_comm c₁, ← mul_assoc, mul_div_assoc, div_self hc₁.ne',
            mul_one]
          calc c₂ * rpowVol γ z (2 * r) ≤ c₂ * (4 * 4 ^ |γ| * rpowVol γ z r) := by gcongr
            _ = c₂ * (4 * 4 ^ |γ|) * rpowVol γ z r := by ring
      _ = Cd * ENNReal.ofReal (c₁ * rpowVol γ z r) := by
          rw [hCd', ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ Cd * μ (ball z r) := by gcongr; exact (hb z r hr).1
  have hne : μ ≠ 0 := by
    intro h0
    have h1 := (hb 0 1 one_pos).1
    rw [h0, FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    have := rpowVol_pos γ 0 one_pos
    nlinarith
  have hfin : ∀ (z : ℂ) (r : ℝ), μ (ball z r) < ∞ := by
    intro z r
    rcases le_or_gt r 0 with hr | hr
    · rw [ball_eq_empty.2 hr, measure_empty]
      exact ENNReal.zero_lt_top
    · exact (hb z r hr).2.trans_lt ENNReal.ofReal_lt_top
  have hμ : IsDoublingMeasure μ Cd := ⟨hdw, hne, hfin⟩
  -- the scale `L`
  set m : ℝ := 2 + min γ 0 with hm
  have hm0 : 0 < m := by
    rcases le_total γ 0 with h | h
    · rw [hm, min_eq_left h]; linarith
    · rw [hm, min_eq_right h]; norm_num
  set N : ℝ := max 1 (max (1 / (c₁ * k₁)) (2 * c₂ * k₂))
  have hN1 : 1 ≤ N := le_max_left _ _
  set L : ℝ := N ^ (1 / m) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hN1 (by positivity)
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLm : L ^ m = N := by
    rw [hL, ← Real.rpow_mul (by linarith), one_div_mul_cancel hm0.ne', Real.rpow_one]
  refine ⟨Cd, L, hμ, hL0, fun z ↦ ?_⟩
  set r₀ := (1 + ‖z‖) ^ (-γ / 2)
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hk1, hk2⟩ := hk z
  constructor
  · -- `L⁻¹ r₀ < ρ(z)`: `μ(D(z, r₀/L)) < 1`
    refine le_of_lt ((hμ.measure_ball_lt_one_iff z).1 ?_)
    have hr' : 0 < L⁻¹ * r₀ := by positivity
    have hg := rpowVol_mul_ge γ z hr' hL1
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at hg
    have hV0 := rpowVol_pos γ z hr'
    refine (hb z _ hr').2.trans_lt (ENNReal.ofReal_lt_one.2 ?_)
    have h2 : 2 * c₂ * k₂ ≤ L ^ m := by
      rw [hLm]; exact (le_max_right _ _).trans (le_max_right _ _)
    have h3 : L ^ m * rpowVol γ z (L⁻¹ * r₀) ≤ k₂ := hg.trans hk2
    -- `c₂ V(r₀/L) ≤ c₂ k₂ / L^m ≤ 1/2`
    have h5 : 2 * c₂ * k₂ * rpowVol γ z (L⁻¹ * r₀) ≤ k₂ := by
      calc 2 * c₂ * k₂ * rpowVol γ z (L⁻¹ * r₀) ≤ L ^ m * rpowVol γ z (L⁻¹ * r₀) := by gcongr
        _ ≤ k₂ := h3
    nlinarith
  · -- `ρ(z) ≤ L r₀`: `1 ≤ μ(D(z, L r₀))`
    refine (hμ.one_le_measure_ball_iff z).1 ?_
    have hg := rpowVol_mul_ge γ z hr₀0 hL1
    have h2 : 1 / (c₁ * k₁) ≤ L ^ m := by
      rw [hLm]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 1 ≤ c₁ * rpowVol γ z (L * r₀) := by
      have h4 : 1 ≤ c₁ * (L ^ m * k₁) := by
        rw [div_le_iff₀ (by positivity)] at h2
        nlinarith
      calc (1 : ℝ) ≤ c₁ * (L ^ m * k₁) := h4
        _ ≤ c₁ * (L ^ m * rpowVol γ z r₀) := by gcongr
        _ ≤ c₁ * rpowVol γ z (L * r₀) := by gcongr
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (c₁ * rpowVol γ z (L * r₀)) := ENNReal.ofReal_le_ofReal h3
      _ ≤ μ (ball z (L * r₀)) := (hb z _ (by positivity)).1

end MMO.ExMeasure

namespace MMO

/-! ## Tools -/

/-- A continuous function that is `C²` off one point `a`, with nonnegative and locally integrable
pointwise Laplacian there, is a subharmonic weight whose Riesz measure is `Δφ dm`. -/
theorem isSubharmonicWeight_of_contDiffOn_compl {φ : ℂ → ℝ} {a : ℂ} (hφ : Continuous φ)
    (h2 : ContDiffOn ℝ 2 φ {a}ᶜ) (hΔ : ∀ z, z ≠ a → 0 ≤ Laplacian.laplacian φ z)
    (hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian φ z)) :
    IsSubharmonicWeight univ φ
      (volume.withDensity fun z ↦ ENNReal.ofReal (Laplacian.laplacian φ z)) := by
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (Laplacian.laplacian φ z)) :=
    hloc.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ a := by simp [ae_iff, measure_singleton]
  refine ⟨hφ.continuousOn, fun K _ hK ↦ ?_, by simp, fun χ hχ hc _ ↦ ?_⟩
  · rw [withDensity_apply _ hK.measurableSet]
    calc ∫⁻ z in K, ENNReal.ofReal (Laplacian.laplacian φ z)
        ≤ ∫⁻ z in K, ‖Laplacian.laplacian φ z‖ₑ := lintegral_mono fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ⊤ := (hloc.integrableOn_isCompact hK).2
  · have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Calc.integral_mul_laplacian_of_contDiffOn_compl hφ h2 hloc hχ2 hc]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [ENNReal.toReal_ofReal (hΔ z hz), smul_eq_mul]

/-- A density comparable to `|z|^γ`, `γ > -2`, defines a doubling measure with
`ρ(z) ≃ (1 + |z|)^{-γ/2}`. -/
theorem isDoublingMeasure_of_rpow_comparable {W : ℂ → ℝ} {γ c C : ℝ} (hγ : -2 < γ) (hc : 0 < c)
    (hW : Measurable W) (hWb : ∀ z : ℂ, z ≠ 0 → c * ‖z‖ ^ γ ≤ W z ∧ W z ≤ C * ‖z‖ ^ γ) :
    ∃ (Cd : ℝ≥0) (A : ℝ),
      IsDoublingMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (-γ / 2) ≤
          massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ∧
        massRadius (volume.withDensity fun z ↦ ENNReal.ofReal (W z)) z ≤
          A * (1 + ‖z‖) ^ (-γ / 2) :=
  ExMeasure.isDoublingMeasure_of_rpow_bounds hγ hc hW hWb

/-! ## `φ(z) = |z|^β` (p. 863) -/

/-- The Riesz measure `Δ|z|^β = β² |z|^{β-2} dm`. -/
def rpowDensity (β : ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (β ^ 2 * ‖z‖ ^ (β - 2))

/-- **The canonical examples** (p. 863): for `β > 0`, `φ(z) = |z|^β` is a doubling weight, with
`Δφ = β²|z|^{β-2} dm` and `ρ(z) ≃ (1 + |z|)^{1-β/2}`. -/
theorem example_rpow {β : ℝ} (hβ : 0 < β) :
    IsDoublingWeight (fun z ↦ ‖z‖ ^ β) (rpowDensity β) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (1 - β / 2) ≤ massRadius (rpowDensity β) z ∧
        massRadius (rpowDensity β) z ≤ A * (1 + ‖z‖) ^ (1 - β / 2) := by
  let W : ℂ → ℝ := fun z ↦ β ^ 2 * ‖z‖ ^ (β - 2)
  have hnp : Measurable (fun z : ℂ ↦ ‖z‖ ^ (β - 2)) := continuous_norm.measurable.pow_const _
  have hWm : Measurable W := measurable_const.mul hnp
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by positivity
  obtain ⟨Cd, A, hd, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (W := W) (γ := β - 2)
    (c := β ^ 2) (C := β ^ 2) (by linarith) (by positivity) hWm fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  have hΔ : ∀ z : ℂ, z ≠ 0 → Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z = W z :=
    fun _ hz ↦ Calc.laplacian_norm_rpow β hz
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by simp [ae_iff, measure_singleton]
  have hloc : LocallyIntegrable (fun z ↦ Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z) :=
    (Calc.locallyIntegrable_of_withDensity_ball_lt_top hWm hW0 hd.measure_ball_lt_top).congr
      (by filter_upwards [hae] with z hz using (hΔ z hz).symm)
  have hsw := isSubharmonicWeight_of_contDiffOn_compl (a := 0)
    (continuous_norm.rpow_const fun _ ↦ Or.inr hβ.le)
    (fun z hz ↦ (Calc.contDiffAt_norm_rpow β (mem_compl_singleton_iff.1 hz)).contDiffWithinAt)
    (fun z hz ↦ by rw [hΔ z hz]; exact hW0 z) hloc
  have hμ : (volume.withDensity fun z ↦
      ENNReal.ofReal (Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ β) z)) = rpowDensity β := by
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hΔ z hz]
  rw [hμ] at hsw
  have e : -(β - 2) / 2 = 1 - β / 2 := by ring
  refine ⟨⟨hsw, ⟨Cd, hd.doublingWith⟩, hd.ne_zero⟩, A, hA, fun z ↦ ?_⟩
  rw [← e]
  exact hρ z

/-- The weights `φ(z) = |z|^β`, `β > 0`, are doubling weights. -/
theorem isDoublingWeight_rpow {β : ℝ} (hβ : 0 < β) :
    IsDoublingWeight (fun z ↦ ‖z‖ ^ β) (densityMeasure fun z ↦ β ^ 2 * ‖z‖ ^ (β - 2)) :=
  (example_rpow hβ).1

end MMO
