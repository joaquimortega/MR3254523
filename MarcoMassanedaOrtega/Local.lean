/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Local.MeanValue
public import MarcoMassanedaOrtega.LocalPotential

/-!
# Local estimates of holomorphic functions (Marco, Massaneda and Ortega-Cerdà, p. 883)

* **Lemma 19 (a), (c)** (`lemma19a`, `lemma19a_pow`, `lemma19c`), in root form, uniform in
  `p ∈ [1, ∞]` and in `Cd`.
* **Oscillation** (`oscillation`, `oscillation_small`): replaces the gradient estimate of
  Lemma 19(b); valid for every doubling weight.

Adapted from MR2006561; only these results are kept (see `VENDORED_A.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## Lemma 19 (a), (c): pointwise estimates -/

/-- **Lemma 19(c)** (paper, p. 883), root form: for `r < s` (and `0 < s`),
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^s(z) \ D^r(z))}`. -/
theorem lemma19c (Cd : ℝ≥0) (r s : ℝ) (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z s \ rhoBall μ z r)) := by
  obtain ⟨A, -, hAH⟩ := lemma13_holomorphic Cd s
  set rp := max r 0 with hrp
  have hrps : rp < s := max_lt hrs hs
  set k := (1 + s) ^ 2 / (Real.pi * (s ^ 2 - rp ^ 2)) with hk
  refine ⟨Real.exp A * max 1 k, by positivity, ?_⟩
  intro φ μ hφ hd p hp f z hf
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  obtain ⟨H, hH, hH0, hHb⟩ := hAH φ μ hφ hd z
  have hann : rhoBall μ z s \ rhoBall μ z r = ball z (s * ρ) \ ball z (rp * ρ) := by
    rcases le_total r 0 with hr | hr
    · have h1 : rhoBall μ z r = ∅ := ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hr hρ.le)
      have h2 : rp = 0 := max_eq_right hr
      rw [h1, h2, zero_mul, ball_zero, sdiff_empty, sdiff_empty]; rfl
    · rw [hrp, max_eq_left hr]; rfl
  rw [hann]
  set Ann := ball z (s * ρ) \ ball z (rp * ρ) with hAnn
  have hAnnm : MeasurableSet Ann := measurableSet_ball.diff measurableSet_ball
  set G : ℂ → ℂ := fun w ↦ ((Real.exp (-φ z) : ℝ) : ℂ) * (f w * Complex.exp (-H w)) with hGdef
  have hG : DifferentiableOn ℂ G (ball z (s * ρ)) :=
    (differentiableOn_const _).mul (hf.mul hH.neg.cexp)
  have hGz : ‖G z‖ₑ = ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) := by
    rw [← ofReal_norm, hGdef]
    simp only [hH0, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring_nf
  have hκ : 0 < (((1 + s) * ρ) ^ 2)⁻¹ := by positivity
  have core := enorm_le_eLpNorm_annulus_of_le (c := z) (r' := rp * ρ) (s := s * ρ)
    (by positivity) (by nlinarith) hG hp (ν := sigmaMeasure μ) hκ
    (fun B hB hBm ↦ ofReal_mul_volume_le_sigmaMeasure hμ z (hB.trans sdiff_subset) hBm)
  have hconst : 1 / ((((1 + s) * ρ) ^ 2)⁻¹ * (Real.pi * ((s * ρ) ^ 2 - (rp * ρ) ^ 2))) = k := by
    rw [hk]; field_simp
  rw [hconst, ← hAnn] at core
  have hGm : AEStronglyMeasurable G ((sigmaMeasure μ).restrict Ann) :=
    (hG.continuousOn.mono sdiff_subset).aestronglyMeasurable hAnnm
  have hGle : eLpNorm G p ((sigmaMeasure μ).restrict Ann) ≤ ENNReal.ofReal (Real.exp A) *
      eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann) := by
    calc eLpNorm G p ((sigmaMeasure μ).restrict Ann)
        ≤ eLpNorm (((Real.exp A : ℝ) : ℂ) • fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict Ann) := by
          refine eLpNorm_mono_ae hGm ?_
          rw [ae_restrict_iff' hAnnm]
          refine Eventually.of_forall fun w hw ↦ ?_
          have hwD : w ∈ rhoBall μ z s := sdiff_subset hw
          have h1 := hHb w hwD
          simp only [hGdef, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp, Complex.neg_re]
          have h2 : Real.exp (-φ z) * Real.exp (-(H w).re) ≤ Real.exp A * Real.exp (-φ w) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [abs_le.1 h1])
          calc Real.exp (-φ z) * (‖f w‖ * Real.exp (-(H w).re))
              = ‖f w‖ * (Real.exp (-φ z) * Real.exp (-(H w).re)) := by ring
            _ ≤ ‖f w‖ * (Real.exp A * Real.exp (-φ w)) := by gcongr
            _ = Real.exp A * (‖f w‖ * Real.exp (-φ w)) := by ring
      _ = ENNReal.ofReal (Real.exp A) *
            eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
  rw [← hGz]
  calc ‖G z‖ₑ ≤ ENNReal.ofReal (max 1 k) * eLpNorm G p ((sigmaMeasure μ).restrict Ann) := core
    _ ≤ ENNReal.ofReal (max 1 k) * (ENNReal.ofReal (Real.exp A) *
          eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p ((sigmaMeasure μ).restrict Ann)) := by
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Lemma 19(a)** (paper, p. 883), root form, uniform in `p ∈ [1, ∞]` and `Cd`:
`|f(z)| e^{-φ(z)} ≤ C ‖f e^{-φ}‖_{L^p(σ|D^r(z))}` for `f` holomorphic on `D^r(z)`. -/
theorem lemma19a (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ≤
          ENNReal.ofReal C * eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
            ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  obtain ⟨C, hC, h⟩ := lemma19c Cd 0 r hr hr
  refine ⟨C, hC, fun φ μ hφ hd p hp f z hf ↦ ?_⟩
  have h0 : rhoBall μ z 0 = ∅ := by rw [rhoBall, zero_mul, ball_zero]
  simpa [h0] using h φ μ hφ hd p hp f z hf

/-- **Lemma 19(a)** in the printed form, `1 ≤ p < ∞`:
`|f(z)|^p e^{-pφ(z)} ≤ C ∫_{D^r(z)} |f|^p e^{-pφ} dσ`. -/
theorem lemma19a_pow (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p ≤
          ENNReal.ofReal C * ∫⁻ w in rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ) := by
  obtain ⟨C, hC, h⟩ := lemma19a Cd r hr
  have hp0 : 0 < p := by linarith
  refine ⟨C ^ p, by positivity, fun φ μ hφ hd f z hf ↦ ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h1 := h φ μ hφ hd (ENNReal.ofReal p) hp1 f z hf
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hFm : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ))
      ((sigmaMeasure μ).restrict (rhoBall μ z r)) :=
    (hf.continuousOn.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp hφc.neg)).continuousOn).aestronglyMeasurable measurableSet_ball
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top hFm,
    ENNReal.toReal_ofReal hp0.le] at h1
  have hpt : ∀ w, ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ = ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) :=
    fun w ↦ by
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [hpt] at h1
  calc ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)) ^ p
      ≤ (ENNReal.ofReal C * (∫⁻ w in rhoBall μ z r,
          ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ p ∂(sigmaMeasure μ)) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC.le hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-! ## The oscillation estimate (replaces Lemma 19(b)) -/

/-- `|e^x - 1| ≤ e^{|x|} |x|`. -/
theorem abs_exp_sub_one_le_exp_abs_mul (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hx])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- Cauchy estimate and mean value theorem for a function holomorphic on `D(z, rρ)` and bounded
by `M` on `D̄(z, (r/2)ρ)`: `‖G w - G z‖ ≤ M / ((r/4)ρ) · |w - z|` when `|w - z| ≤ τ₀ ρ`,
`τ₀ ≤ r/4`. -/
private theorem oscillation_mvt {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ M : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ M) (hτ : dist w z ≤ τ₀ * ρ) :
    ‖G w - G z‖ ≤ M / (r / 4 * ρ) * dist w z := by
  have hτρ1 : τ₀ * ρ ≤ r / 4 * ρ := mul_le_mul_of_nonneg_right hτ1 hρ.le
  have hderiv : ∀ ζ ∈ closedBall z (τ₀ * ρ), ‖deriv G ζ‖ ≤ M / (r / 4 * ρ) := by
    intro ζ hζ
    rw [mem_closedBall] at hζ
    have hsub : closedBall ζ (r / 4 * ρ) ⊆ ball z (r * ρ) := by
      intro u hu
      rw [mem_closedBall] at hu
      change dist u z < r * ρ
      nlinarith [dist_triangle u ζ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hGd.diffContOnCl_ball hsub) fun u hu ↦ hGbd u ?_
    rw [mem_sphere] at hu
    nlinarith [dist_triangle u ζ z]
  have hmvt := (convex_closedBall z (τ₀ * ρ)).norm_image_sub_le_of_norm_deriv_le
    (fun ζ hζ ↦ hGd.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_closedBall] at hζ; change dist ζ z < r * ρ; nlinarith))) hderiv
    (mem_closedBall_self (by positivity)) (by rw [mem_closedBall]; exact hτ)
  rw [dist_eq_norm]
  exact hmvt

/-- Near case of the oscillation estimate: the real-variable computation. -/
private theorem oscillation_near {G : ℂ → ℂ} {z w : ℂ} {r ρ τ₀ V Cb n C₂ mr t φz κ vw : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hτ₀0 : 0 < τ₀) (hτ1 : τ₀ ≤ r / 4) (hτ2 : τ₀ ≤ 1 / 4)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCb : 0 < Cb)
    (hGd : DifferentiableOn ℂ G (ball z (r * ρ)))
    (hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp φz * (Real.exp V * (Cb * n)))
    (hb : ‖G z‖ * Real.exp (-φz) ≤ Cb * n) (hb0 : 0 ≤ ‖G z‖ * Real.exp (-φz))
    (ht : dist w z = t) (hτ : t ≤ τ₀ * ρ)
    (hvw : |vw| ≤ C₂ * (1 + mr) * (t / ρ) ^ κ) (hvwV : |vw| ≤ V) (hn : 0 ≤ n) :
    |‖G w‖ * Real.exp (-φz) * Real.exp (-vw) - ‖G z‖ * Real.exp (-φz)| ≤
      (4 * Real.exp (2 * V) * Cb / r + Cb * Real.exp V * (C₂ * (1 + mr))) * (t / ρ) ^ κ * n := by
  have ht0 : 0 ≤ t := ht ▸ dist_nonneg
  have hτρ2 : τ₀ * ρ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right hτ2 hρ.le
  have hsρ : t / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
  have hsκ : t / ρ ≤ (t / ρ) ^ κ := by
    calc t / ρ = (t / ρ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t / ρ) ^ κ := Real.rpow_le_rpow_of_exponent_ge' (by positivity) hsρ hκ.le hκ1
  have hmvt' : ‖G w - G z‖ ≤ Real.exp φz * (Real.exp V * (Cb * n)) / (r / 4 * ρ) * t := by
    have := oscillation_mvt hr hρ hτ₀0 hτ1 hGd hGbd (ht ▸ hτ)
    rwa [ht] at this
  have hab : |‖G w‖ * Real.exp (-φz) - ‖G z‖ * Real.exp (-φz)| ≤
      4 * Real.exp V * Cb * n * (t / ρ) / r := by
    rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |‖G w‖ - ‖G z‖| * Real.exp (-φz) ≤ ‖G w - G z‖ * Real.exp (-φz) := by
          gcongr; exact abs_norm_sub_norm_le _ _
      _ ≤ (Real.exp φz * (Real.exp V * (Cb * n)) / (r / 4 * ρ) * t) *
            Real.exp (-φz) := by gcongr
      _ = 4 * Real.exp V * Cb * n * (t / ρ) / r := by
          rw [show Real.exp φz = (Real.exp (-φz))⁻¹ by rw [Real.exp_neg, inv_inv]]
          field_simp
  set a := ‖G w‖ * Real.exp (-φz)
  set b := ‖G z‖ * Real.exp (-φz)
  have hexp1 : |Real.exp (-vw) - 1| ≤ Real.exp V * |vw| := by
    refine (abs_exp_sub_one_le_exp_abs_mul _).trans ?_
    rw [abs_neg]
    gcongr
  have hexp2 : Real.exp (-vw) ≤ Real.exp V :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le vw])
  calc |a * Real.exp (-vw) - b| = |(a - b) * Real.exp (-vw) + b * (Real.exp (-vw) - 1)| := by
        ring_nf
    _ ≤ |a - b| * Real.exp (-vw) + b * |Real.exp (-vw) - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hb0]
    _ ≤ (4 * Real.exp V * Cb * n * (t / ρ) / r) * Real.exp V +
          (Cb * n) * (Real.exp V * (C₂ * (1 + mr) * (t / ρ) ^ κ)) := by
        gcongr
        · exact hexp1.trans (by gcongr)
    _ = (4 * Real.exp (2 * V) * Cb / r) * (t / ρ) * n +
          Cb * Real.exp V * (C₂ * (1 + mr)) * (t / ρ) ^ κ * n := by
        rw [show 2 * V = V + V by ring, Real.exp_add]; ring
    _ ≤ (4 * Real.exp (2 * V) * Cb / r) * (t / ρ) ^ κ * n +
          Cb * Real.exp V * (C₂ * (1 + mr)) * (t / ρ) ^ κ * n := by gcongr
    _ = _ := by ring


/-- The norm of `G = f e^{-H}` in terms of that of `f e^{-φ}` and the potential `v`. -/
private theorem oscillation_Gnorm {f H : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    (hdec : ∀ ζ ∈ D, φ ζ = φ z + (H ζ).re + v ζ) {ζ : ℂ} (hζ : ζ ∈ D) :
    ‖f ζ * Complex.exp (-H ζ)‖ * Real.exp (-φ z) =
      ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ) := by
  have h := hdec ζ hζ
  simp only [norm_mul, Complex.norm_exp, Complex.neg_re]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  linarith

/-- The sup bound for `G = f e^{-H}` near the centre. -/
private theorem oscillation_Gbd {G f : ℂ → ℂ} {φ v : ℂ → ℝ} {z : ℂ} {D : Set ℂ}
    {V Cb n ρ r : ℝ}
    (hGnorm : ∀ ζ ∈ D, ‖G ζ‖ * Real.exp (-φ z) = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ))
    (hvV : ∀ ζ ∈ D, |v ζ| ≤ V)
    (hsup : ∀ ξ, dist ξ z ≤ r / 2 * ρ → ‖f ξ‖ * Real.exp (-φ ξ) ≤ Cb * n)
    (hD : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ζ ∈ D) :
    ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp (φ z) * (Real.exp V * (Cb * n)) := by
  intro ζ hζ
  have hζD : ζ ∈ D := hD ζ hζ
  have h1 := hGnorm ζ hζD
  have h2 : Real.exp (v ζ) ≤ Real.exp V := Real.exp_le_exp.2 ((le_abs_self _).trans (hvV ζ hζD))
  have h3 : ‖G ζ‖ * Real.exp (-φ z) ≤ Real.exp V * (Cb * n) := by
    rw [h1, mul_comm]
    exact mul_le_mul h2 (hsup ζ hζ) (by positivity) (Real.exp_pos _).le
  calc ‖G ζ‖ = (‖G ζ‖ * Real.exp (-φ z)) * Real.exp (φ z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (Real.exp V * (Cb * n)) * Real.exp (φ z) := by gcongr
    _ = _ := by ring

/-- Geometry for the oscillation estimate: `D^{r/(2+r)}(ξ) ⊆ D^r(z)` when
`|ξ - z| ≤ (r/2) ρ(z)`. -/
private theorem oscillation_rhoBall_sub (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (z ξ : ℂ)
    (hρ : 0 < massRadius μ z)
    (hξ : dist ξ z ≤ r / 2 * massRadius μ z) : rhoBall μ ξ (r / (2 + r)) ⊆ rhoBall μ z r := by
  intro ζ hζ
  have h1 : dist ζ ξ < r / (2 + r) * massRadius μ ξ := hζ
  have h2 := massRadius_le_add_dist μ ξ z
  have h3 : r / (2 + r) * massRadius μ ξ ≤
      r / (2 + r) * (massRadius μ z + r / 2 * massRadius μ z) := by gcongr; linarith
  have h4 : r / (2 + r) * (massRadius μ z + r / 2 * massRadius μ z) = r / 2 * massRadius μ z := by
    field_simp
  change dist ζ z < r * massRadius μ z
  linarith [dist_triangle ζ ξ z]

/-- Far case of the oscillation estimate: both terms are bounded by `Cb n`. -/
private theorem oscillation_far {a b τ₀ κ C t ρ n Cb : ℝ} (hτ₀0 : 0 < τ₀) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hn : 0 ≤ n) (ha : 0 ≤ a) (haM : a ≤ Cb * n) (hb : 0 ≤ b)
    (hbM : b ≤ Cb * n) (hτ : τ₀ * ρ < t) (hC : 2 * Cb * (τ₀ ^ κ)⁻¹ ≤ C) :
    |a - b| ≤ C * (t / ρ) ^ κ * n := by
  have hτρ : τ₀ ≤ t / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hτκ : τ₀ ^ κ ≤ (t / ρ) ^ κ := Real.rpow_le_rpow hτ₀0.le hτρ hκ.le
  calc |a - b| ≤ 2 * Cb * n := by
        rw [abs_le]; constructor <;> linarith
    _ = 2 * Cb * (τ₀ ^ κ)⁻¹ * τ₀ ^ κ * n := by field_simp
    _ ≤ 2 * Cb * (τ₀ ^ κ)⁻¹ * (t / ρ) ^ κ * n := by gcongr
    _ ≤ C * (t / ρ) ^ κ * n := by
        have := Real.rpow_nonneg (hτ₀0.le.trans hτρ) κ
        gcongr

/-- The case of an infinite norm in the oscillation estimate. -/
private theorem oscillation_top {a b C κ t ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (ht0 : 0 ≤ t)
    (h0 : t = 0 → a = b) :
    ENNReal.ofReal |a - b| ≤ ENNReal.ofReal (C * (t / ρ) ^ κ) * ∞ := by
  rcases ht0.eq_or_lt with ht0' | ht0'
  · rw [h0 ht0'.symm, sub_self, abs_zero, ENNReal.ofReal_zero]; exact zero_le
  · rw [ENNReal.mul_top]
    · exact le_top
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)

/-- The local sup bound in the oscillation estimate (from Lemma 19(a) at the smaller radius). -/
private theorem oscillation_hsup {φ : ℂ → ℝ} {μ : Measure ℂ} {p : ℝ≥0∞} {f : ℂ → ℂ} {z : ℂ}
    {r Cb : ℝ} (hr : 0 < r) (hρ : 0 < massRadius μ z) (hCb : 0 < Cb)
    (hNt : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
      ((sigmaMeasure μ).restrict (rhoBall μ z r)) ≠ ∞)
    (h19 : ∀ ξ : ℂ, DifferentiableOn ℂ f (rhoBall μ ξ (r / (2 + r))) →
      ENNReal.ofReal (‖f ξ‖ * Real.exp (-φ ξ)) ≤ ENNReal.ofReal Cb *
        eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) p
          ((sigmaMeasure μ).restrict (rhoBall μ ξ (r / (2 + r)))))
    (hf : DifferentiableOn ℂ f (rhoBall μ z r)) :
    ∀ ξ, dist ξ z ≤ r / 2 * massRadius μ z → ‖f ξ‖ * Real.exp (-φ ξ) ≤
      Cb * (eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
        ((sigmaMeasure μ).restrict (rhoBall μ z r))).toReal := by
  intro ξ hξ
  have hsub : rhoBall μ ξ (r / (2 + r)) ⊆ rhoBall μ z r :=
    oscillation_rhoBall_sub μ hr z ξ hρ hξ
  have h1 := h19 ξ (hf.mono hsub)
  have h2 : eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
      ((sigmaMeasure μ).restrict (rhoBall μ ξ (r / (2 + r)))) ≤
      eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
        ((sigmaMeasure μ).restrict (rhoBall μ z r)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul hCb.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- **Oscillation estimate** (replaces Lemma 19(b)): for `|w - z| ≤ (r/2) ρ(z)`,
`||f(w)| e^{-φ(w)} - |f(z)| e^{-φ(z)}| ≤ C (|w - z|/ρ(z))^κ ‖f e^{-φ}‖_{L^p(σ|D^r(z))}`,
with `C, κ` depending only on `Cd` and `r`. -/
theorem oscillation (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ),
        DifferentiableOn ℂ f (rhoBall μ z r) → ∀ w : ℂ, dist w z ≤ r / 2 * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal (C * (dist w z / massRadius μ z) ^ κ) *
              eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
                ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  -- constants
  set s'' := r / (2 + r)
  have hs''0 : 0 < s'' := by positivity
  obtain ⟨Cb, hCb, h19⟩ := lemma19a Cd s'' hs''0
  obtain ⟨C₁, hC₁, hP1⟩ := abs_localPotential_sub_le Cd
  obtain ⟨C₂, κ, hC₂, hκ, hκ1, hP2⟩ := abs_localPotential_sub_le_rpow Cd
  obtain ⟨γ, A, -, -, hA, hbd⟩ := measure_rhoBall_bounds Cd
  set mr := A * max (r ^ γ) (r ^ (1 / γ))
  have hmr0 : 0 ≤ mr := by positivity
  set V := C₁ * mr with hV
  set τ₀ := min (r / 4) (1 / 4)
  have hτ₀0 : 0 < τ₀ := by positivity
  set C' := 4 * Real.exp (2 * V) * Cb / r + Cb * Real.exp V * (C₂ * (1 + mr)) with hC'
  have hC'0 : 0 < C' := by positivity
  set C := max C' (2 * Cb * (τ₀ ^ κ)⁻¹)
  refine ⟨C, κ, lt_of_lt_of_le hC'0 (le_max_left _ _), hκ, hκ1, ?_⟩
  intro φ μ hφ hd p hp f z hf w hw
  have hμ := hφ.isDoublingMeasure hd
  set ρ := massRadius μ z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  set D := rhoBall μ z r
  have hr2 : r / 2 * ρ < r * ρ := by nlinarith
  have hr2' : 0 ≤ r / 2 * ρ := by positivity
  set N := eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p ((sigmaMeasure μ).restrict D)
  set t := dist w z with ht
  have ht0 : 0 ≤ t := dist_nonneg
  -- the case `N = ∞`
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt]
    exact oscillation_top (lt_of_lt_of_le hC'0 (le_max_left _ _)) hρ ht0 fun h0 ↦ by
      rw [dist_eq_zero.1 h0]
  set n := N.toReal
  -- local sup bound
  have hsup : ∀ ξ, dist ξ z ≤ r / 2 * ρ → ‖f ξ‖ * Real.exp (-φ ξ) ≤ Cb * n :=
    oscillation_hsup hr hρ hCb hNt (fun ξ h ↦ h19 φ μ hφ hd p hp f ξ h) hf
  -- Lemma 13: `φ = φ(z) + Re H + v` on `D`
  obtain ⟨H, hH, hH0, hdec⟩ := lemma13_decomposition hφ r z
  set v : ℂ → ℝ := fun ζ ↦ localPotential μ z (r * ρ) ζ - localPotential μ z (r * ρ) z
  have hmeas : (μ (ball z (r * ρ))).toReal ≤ mr :=
    ENNReal.toReal_le_of_le_ofReal hmr0 (hbd μ hμ z r hr).2
  have hvV : ∀ ζ ∈ D, |v ζ| ≤ V := fun ζ hζ ↦ by
    refine (hP1 μ hμ z ζ (r * ρ) hζ).trans ?_
    rw [hV]; gcongr
  have hwD : w ∈ D := by
    change dist w z < r * ρ
    linarith
  -- the holomorphic factor
  set G : ℂ → ℂ := fun ζ ↦ f ζ * Complex.exp (-H ζ) with hGdef
  have hGd : DifferentiableOn ℂ G D := hf.mul hH.neg.cexp
  have hGnorm : ∀ ζ ∈ D, ‖G ζ‖ * Real.exp (-φ z) = ‖f ζ‖ * Real.exp (-φ ζ) * Real.exp (v ζ) :=
    fun ζ hζ ↦ oscillation_Gnorm hdec hζ
  have hGbd : ∀ ζ, dist ζ z ≤ r / 2 * ρ → ‖G ζ‖ ≤ Real.exp (φ z) * (Real.exp V * (Cb * n)) :=
    oscillation_Gbd (D := D) hGnorm hvV hsup fun ζ hζ ↦ by
      change dist ζ z < r * ρ; linarith
  -- the quantity to estimate
  have hFw : ‖f w‖ * Real.exp (-φ w) = (‖G w‖ * Real.exp (-φ z)) * Real.exp (-v w) := by
    rw [hGnorm w hwD, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hFz : ‖f z‖ * Real.exp (-φ z) = ‖G z‖ * Real.exp (-φ z) := by
    simp [hGdef, hH0]
  have hzz : dist z z ≤ r / 2 * ρ := by rw [dist_self]; exact hr2'
  have hb : ‖G z‖ * Real.exp (-φ z) ≤ Cb * n := hFz ▸ hsup z hzz
  have hb0 : 0 ≤ ‖G z‖ * Real.exp (-φ z) := by positivity
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hreal : |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤ C * (t / ρ) ^ κ * n := by
    by_cases hτ : t ≤ τ₀ * ρ
    · -- near case: Cauchy estimate and the mean value theorem for `G`
      have hτ1 : τ₀ ≤ r / 4 := min_le_left _ _
      have hτ2 : τ₀ ≤ 1 / 4 := min_le_right _ _
      have hτρ2 : τ₀ * ρ ≤ 1 / 4 * ρ := mul_le_mul_of_nonneg_right hτ2 hρ.le
      have hvw : |v w| ≤ C₂ * (1 + mr) * (t / ρ) ^ κ := by
        have h1 := hP2 μ hμ z (r * ρ) z w (by linarith)
        refine h1.trans ?_
        gcongr
      have h := oscillation_near (G := G) (z := z) (w := w) (r := r) (ρ := ρ) (τ₀ := τ₀)
        (V := V) (Cb := Cb) (n := n) (C₂ := C₂) (mr := mr) (t := t) (φz := φ z) (κ := κ)
        (vw := v w) hr hρ hτ₀0 hτ1 hτ2 hκ hκ1 hCb hGd hGbd hb hb0 ht.symm hτ hvw
        (hvV w hwD) hn
      rw [hFw, hFz]
      refine h.trans ?_
      rw [← hC']
      gcongr; exact le_max_left _ _
    · -- far case: both terms are bounded by `Cb n`
      push Not at hτ
      have h1 := hsup w hw
      have h2 : 0 ≤ ‖f w‖ * Real.exp (-φ w) := by positivity
      have h3 : ‖f z‖ * Real.exp (-φ z) ≤ Cb * n := hFz ▸ hb
      exact oscillation_far hτ₀0 hρ hκ hCb.le hn h2 h1 (by positivity) h3 hτ (le_max_right _ _)
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Oscillation estimate, `ε`–`δ` form**. -/
theorem oscillation_small (Cd : ℝ≥0) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ∀ w : ℂ, dist w z ≤ δ * massRadius μ z →
          ENNReal.ofReal |‖f w‖ * Real.exp (-φ w) - ‖f z‖ * Real.exp (-φ z)| ≤
            ENNReal.ofReal ε * eLpNorm (fun ζ ↦ f ζ * (Real.exp (-φ ζ) : ℂ)) p
              ((sigmaMeasure μ).restrict (rhoBall μ z r)) := by
  obtain ⟨C, κ, hC, hκ, -, h⟩ := oscillation Cd r hr
  set δ := min (r / 2) ((ε / C) ^ (1 / κ))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ0, fun φ μ hφ hd p hp f z hf w hw ↦ ?_⟩
  have hρ : 0 < massRadius μ z := (hφ.isDoublingMeasure hd).massRadius_pos z
  have hw' : dist w z ≤ r / 2 * massRadius μ z :=
    hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)
  refine (h φ μ hφ hd p hp f z hf w hw').trans ?_
  gcongr
  have hs : dist w z / massRadius μ z ≤ (ε / C) ^ (1 / κ) := by
    rw [div_le_iff₀ hρ]
    exact hw.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
  calc C * (dist w z / massRadius μ z) ^ κ ≤ C * ((ε / C) ^ (1 / κ)) ^ κ := by
        gcongr
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one]
        field_simp

end MMO
