# M10. The weights `|z|^α/2`
File `RandomZeros/PowerWeights.lean`. `φ = |z|^α/2`, `μ = Δφ`; `μ` is determined by `φ` (two measures with the same integrals against smooth functions), so `μ = densityMeasure (α²/2 |z|^{α-2})` (`isDoublingWeight_rpow` and `const_mul` with `c = ½`).
* `integral_Ioi_rpow_mul_exp_neg_le`: `u^se^{-u} ≤ e^{-X/2}u^se^{-u/2}` for `u ≥ X`, `∫_0^∞u^se^{-u/2}du = 2^{s+1}Γ(s+1)`.
* `rpow_div_Gamma_le`: `Γ(s+1) ≥ ∫_x^∞u^se^{-u}du ≥ x^se^{-x}`.
* `tsum_rpow_div_Gamma_le`: `x^{βn}/Γ(βn+1) = 2^{-βn}(2x)^{βn}/Γ(βn+1) ≤ 2^{-βn}e^{2x}`; `C = 1/(1-2^{-β})`. (`x = 0`, `n = 0`: `0^0 = 1`, `Γ(1) = 1`.) The paper uses the sharper `E(x) ≲ e^{x^{1/a}}`; the factor 2 is harmless.
* `massRadius_scaled_rpow`: `Lμ(D(z,s)) = μ(D(L^{1/α}z, L^{1/α}s))` (change of variables, homogeneity `α-2+2 = α`), and rotation invariance.
* `fockNormSq_pow_bounds`: `ρ ≃ (1+|z|)^{1-α/2}` (`example_rpow` and `massRadius_smul_comparison`), polar coordinates: `∫r^{2n+1}e^{-r^α}(1+r)^{α-2}dr`. On `r ≥ 1`, `(1+r)^{α-2} ≃ r^{α-2}` and `u = r^α`: `≃ ∫_1^∞u^{2n/α}e^{-u}du`. On `r ≤ 1` the integral is `≤ C/(2n+2)`-size, and `≤ C∫_1^∞u^{2n/α}e^{-u}du`.
  Finally `∫_0^1u^{2n/α}e^{-u}du ≤ 1 ≤ C∫_1^∞u^{2n/α}e^{-u}du`, so `∫_1^∞ ≃ Γ(2n/α+1)`. The tail: only `r ≥ X ≥ 1`.
* `isFockBasis_rpow'`. `c_n² = ‖zⁿ‖²` for `L = 1`; for general `L` substitute `w = L^{1/α}z`: `dm(z)/ρ_L(z)² = dm(w)/ρ(w)²` (`massRadius_scaled_rpow`), so the norm of `(L^{1/α}z)ⁿ` does not depend on `L`. Orthogonality: rotation invariance of `σ_L` and `φ` (`w → e^{it}w`, or polar coordinates and `∫e^{i(n-m)t}dt = 0`).
  Completeness: `f ∈ F²`, `f = ∑f_nzⁿ`, `⟨f,zᵐ⟩ = lim_{R→∞}∫_{D(0,R)}f\bar z^me^{-2φ_L}dσ_L = lim f_m∫_{D(0,R)}|z|^{2m}e^{-2φ_L}dσ_L = f_m‖zᵐ‖²` (uniform convergence on discs). So `⟨f,eₙ⟩ = 0` for all `n` gives `f = 0`.
* `hasFastDecay_rpow'`. By `IsFockBasis.covKernel_eq`, `K_L(z,w) = ∑(L^{2/α}z\bar w)ⁿ/cₙ²`. Given `C, r, z₀`; let `D^r(z₀) ⊂ D(0,r₀)`, `r₀ ≥ 1`; `R` with `D^R(z₀) ⊃ D(0,R')`, `R' ≥ 1` to be chosen, so `ℂ∖D^R(z₀) ⊂ ℂ∖D(0,R')`. With `β = 2/α`, `x = L|z|^α`, `X = LR'^α`, by orthogonality on the complement of a disc:
  `∫_{|w|≥R'}|K_L(z,w)|²e^{-2φ_L}dσ_L = ∑ₙ (x^{βn}/cₙ²)·T_n/cₙ²`, `T_n = ∫_{|w|≥X^{1/α}}|w|^{2n}e^{-|w|^α}dσ ≤ CΓ(βn+1,X)` (`X ≥ 1`), so it is `≤ C∑ₙ (x^{βn}/Γ(βn+1))·min(1, Γ(βn+1,X)/Γ(βn+1))`.
  Terms with `βn ≤ X/4`: ratio `≤ 2·2^{X/4}e^{-X/2} ≤ 2e^{-0.32X}`; sum `≤ Ce^{-0.32X}e^{2x}`. Terms with `βn > X/4`: `x^{βn} = e^{-βn}(ex)^{βn} ≤ e^{-X/4}(ex)^{βn}`; sum `≤ Ce^{-X/4}e^{2ex}`. Total `≤ Ce^{-X/4+6x}`, `x ≤ Lr₀^α`: `R'^α ≥ 4(C+1+6r₀^α)`, and `L₀` absorbs the constant.

## Implementation notes
All seven statements are proved in `RandomZeros/PowerWeights.lean`. Black boxes from other modules: `fockInner_self` (M01) and `IsFockBasis.covKernel_eq` (M03).
* SIMPLIFICATION (`μ`, `ρ`): `ρ ≃ (1+|z|)^{1-α/2}` comes from `isDoublingMeasure_of_rpow_comparable` applied to the density `α²/2 |z|^{α-2}` of `μ`; `massRadius_smul_comparison` is not needed.
* SIMPLIFICATION (dilations): for `‖c‖ = L^{1/α}` the map `z ↦ cz` preserves measure from `σ_L` to `σ` (`measurePreserving_mul`). With `L = 1` this is rotation invariance. Orthonormality and completeness are proved for `L = 1` and transported.
* SIMPLIFICATION (decay): `|K_L|²` is bounded by Fatou's lemma and orthogonality of the partial sums, so only an inequality is needed (`lintegral_norm_tsum_sq_le`). Each term is at most `2C³e^{-X/4}(ex)^{βn}/Γ(βn+1)` in both ranges of `n` (`term_bound`),
  so the total is `≤ C' e^{-X/4+2ex}`, and `R'^α ≥ 4(C+1+2e r₀^α)`. The factor `e^{-2Lφ(z)}` is bounded by `1`.
* Files after the quality pass: `PowerWeights/Gamma` (Gamma and Mittag-Leffler inequalities), `/Scaling` (measure, radius, dilations; `measurePreserving_mul`), `/Norms` (norms of the monomials), `/Basis`; the fast decay is in `PowerWeights.lean`.
