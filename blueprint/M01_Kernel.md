# M01. The Fock space and its reproducing kernel
Files `RandomZeros/Kernel/{Basic,Regularization,Decay}.lean`. Uses `WeightedFock/{BergmanSpace,Regularization,Psi,MainEstimate,Integrability,Metric}`, `MarcoMassanedaOrtega/{Doubling/Basic,Regularization,Local}`.

## Basic
Put `χ = fockWeight φ μ = φ + log ρ`.
**Complete Lean proofs** by the referee rv2, to be adapted: `scratch/rv2_basic.lean` (most of `Basic`), `scratch/rv2_reg.lean` (`isRegularization_fockWeight`), `scratch/rv2_decay.lean` (`norm_bergmanKernel_le_of_isRegularization`). `import all WeightedFock.Psi` gives access to `private` lemmas of the vendored files.
* `IsDoublingMeasure` for `μ`: `MMO.IsDoublingWeight.exists_isDoublingMeasure`.
* `massRadius_pos`: in `MMO` for `IsDoublingMeasure`. `continuous_fockWeight`: `ρ` is 1-Lipschitz (`lipschitzWith_massRadius`) and positive.
* `memFockSpace_iff`: `σ = ofReal(ρ⁻²) dm`. `MemLp g 2 (withDensity)`: `∫⁻ ‖f e^{-φ}‖² ρ⁻² dm = ∫⁻ ‖f e^{-χ}‖² dm` since `e^{-χ} = e^{-φ}/ρ`. Measurability is not an issue: `f` is continuous (if it is not differentiable both sides are false).
  `fockInner_eq_integral`, `fockNormSq_eq_integral`: `integral_withDensity_eq_integral_toReal_smul` (density measurable, finite), `e^{-2φ}ρ⁻² = e^{-2χ}`.
* `fockInner_self`: `f \bar f = |f|²`, `integral_ofReal`. `add`, `const_mul`, `sum`: `MemLp.add` etc.
* `memFockSpace_of_decay`: `|f|²e^{-2φ} ≤ B²(1+q(η,z))^{-2M}`, and `∫ (1+q(η,z))^{-2M} dσ(z) ≤ C`: this is `MMO.lemma5b_sigma`, `M = m₀/2`.
* `norm_sq_le_fockNormSq`: `lemma19a` with `r = 1`, `p = 2`; bound the restricted norm by the full one; square; `eLpNorm² = ofReal (fockNormSq)`.
* `isFockKernel_iff`: `K` here has `K(·,w) ∈ F²` and `f(w) = ∫ f \overline{K(·,w)} e^{-2χ}`; `IsBergmanKernel χ K` says `\overline{K(z,·)} ∈ F²` and `f(z) = ∫ f K(z,·) e^{-2χ}`.
  (⇐) by `IsBergmanKernel.conj_symm`: `conj (K w ζ) = K ζ w`. (⇒) `K'(z,ζ) := conj (K ζ z)` is a Bergman kernel by definition (`conj conj = id`); by its `conj_symm`, `K'(z,ζ) = conj K'(ζ,z) = K z ζ`, so `K = K'`.
* `existsUnique_isFockKernel'`: from `existsUnique_isBergmanKernel (continuous_fockWeight hφ)`. `conj_symm`, `self_eq`: transfer.
* `exists_isFockBasis'`. Let `H = TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure χ)`, a closed subspace of `L²(e^{-2χ}dm)` (`memFock_two_iff`, `inner_toLp_fockMeasure`, `isBergmanMeasure_fockMeasure`, `MemFock.toLp_mem_weightedBergmanSpace` in `WeightedFock/BergmanSpace.lean`). `H` is separable (subspace of a separable metric
  space) and infinite-dimensional: with `P` from `appendix_peak` with `δ = M + n` (`memFockSpace_of_decay`), the functions `P, zP, …, zⁿP` are in `F²` for each `n` and linearly independent, so `dim H ≥ n+1` for all `n`.
  An orthonormal Hilbert basis of `H` is countable (separable) and infinite, hence indexed by `ℕ` (`exists_hilbertBasis`, `Countable`/`Infinite`, `nonempty_denumerable`). Pick the entire representatives. Completeness: `f ⟂ eₙ` for all `n` gives class `0`, so `f = 0` a.e., and `f` is continuous.

## Regularization (`isRegularization_fockWeight`)
`Cd` given. Let `A₁, Cd₁` be the constants of `WeightedFock.proposition2_9 Cd`, `K₁` that of `smoothedDens_bounds Cd`, `C₁` that of `smoothedDens_deriv_bounds Cd`. Put `C₂ = K₁C₁·4 + 4K₁²C₁² + 1` and `M = 2A₁C₂`.
1. `(φ/M, μ/M)` is a doubling weight with constant `Cd` (`IsDoublingWeight.const_mul`, `c = 1/M`); let `Φ₁` be its regularization, `ρ_M` its radius. `s = smoothedDens (μ/M)` is smooth (`theorem14_regular`), positive.
2. `Φ = M Φ₁ - ½ log s`. `|φ - MΦ₁| ≤ MA₁`. `s ρ_M² ∈ [K₁⁻¹, K₁]`, so `|-½ log s - log ρ_M| ≤ ½ log K₁`; `ρ_M ≃ ρ` with a constant `A₂(Cd, M)` (`massRadius_smul_comparison`), so `|log ρ_M - log ρ| ≤ log A₂`.
3. `Δ log s = Δs/s - |∇s|²/s²`; `|Δs| ≤ 2‖D²s‖`, `|∇s| ≤ ‖Ds‖`(up to a factor 2), so `|½ Δ log s| ≤ C₂/ρ_M²`. Then `C₂/ρ_M² ≤ (M/A₁ - C₂)/ρ_M² ≤ ΔΦ ≤ (MA₁ + C₂)/ρ_M²`.
4. `ν = ΔΦ dm` is comparable to `ΔΦ₁ dm`, which is doubling with constant `Cd₁`: so `ν` is doubling with a constant `Cd'(Cd)`, its radius is comparable to `ρ_M` (if `λ ≤ c ν` then `ρ_{cν} ≤ ρ_λ`, and `massRadius_smul_comparison`).
   `IsDoublingWeight Φ ν`: the model is `exists_isDoublingWeight_of_laplacian_mem` in `WeightedFock/Psi.lean`. With `M = 4A₁C₂`, `¾MΔΦ₁ ≤ ΔΦ ≤ (5/4)MΔΦ₁`, so that lemma applies to `(5/4)MΦ₁`.

## Decay
`norm_bergmanKernel_le_of_isRegularization`: copy `lemma3_3`, `norm_sq_le_exp_neg_psi`, `theorem1_1`, `theorem1_1_phiDist` (`WeightedFock/Psi.lean`, `MainEstimate.lean`), with these changes:
the weight `φ` is the continuous `χ`; `IsDoublingWeight φ μ` is only used for (i) the continuity of `φ`, (ii) `IsDoublingMeasure μ Cd`, (iii) the regularization, which is now a hypothesis with constants `(Cd', A)`, (iv) mean value estimates
for `|f|²e^{-2φ}`: apply them to the doubling weight `Φ`, whose radius is comparable to `ρ`, and `|χ - Φ| ≤ A`; (v) only the upper diagonal bound `K(z,z) ≤ C e^{2χ}/ρ²`, which follows from (iv) and `K(z,z) = sup |f(z)|²`.
`norm_fockKernel_le`: the Bergman kernel of `χ` is `K` (`isFockKernel_iff`); `e^{χ(z)+χ(w)}/(ρ(z)ρ(w)) = e^{φ(z)+φ(w)}`. The constants `Cd', A` come from `isRegularization_fockWeight Cd`.
