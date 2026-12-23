# M03. Counting, bases and frames
File `RandomZeros/Frames.lean`.

## Counting
`HasBoundedCount μ p N`: at most `N` indices with `pₙ ∈ D^1(ζ)`, for every `ζ`.
* `tsum_exp_phiDist_le`. For `w ∈ D^1(p)`… compare each term with an integral: if `|w-p| < s ρ(p)`, `s = s(Cd)` small, then `ρ(w) ≃ ρ(p)`, `|d(w,ζ) - d(p,ζ)| ≤ d(w,p) ≤ C` (`lemma2_6_near`), and `|p-ζ|^k ≤ C(|w-ζ|^k + ρ(w)^k)`. With `(x+C)^ε ≤ C'(x^ε+1)`: `e^{-c d(p,ζ)^ε} ≤ C e^{-c' d(w,ζ)^ε}`, `c' = c/2^{ε+1}`(any `c'(c,ε)`).
  So the term is `≤ C ∫_{D^s(p)} (|w-ζ|^k+ρ(w)^k)e^{-c'd(w,ζ)^ε} dσ(w)` because `σ(D^s(p)) ≥ A⁻¹s²` (`sigma_rhoBall_bounds`). Sum: `∑ₙ 1_{D^s(pₙ)}(w) ≤ N`, since `w ∈ D^s(pₙ)` implies `pₙ ∈ D^1(w)` for `s` small. Then `lemma2_7`, and for `ρ(w)^k` first `massRadius_rpow_mul_exp_le`.
* `tsum_exp_phiDist_tail_le`: the same, with the integral over `(D^{R'}(ζ))ᶜ`, `R' → ∞` as `R → ∞` (if `|p-ζ| ≥ Rρ(ζ)` and `|w-p| ≤ sρ(p) ≤ s(ρ(ζ)+|p-ζ|)`, then `|w-ζ| ≥ (R(1-s)-s)ρ(ζ)`), and `lemma2_7_tail`; for the term `ρ(w)^k e^{-c'd^ε} ≤ Cρ(ζ)^k e^{-(c'/2)d^ε}`.
* `encard_mem_ball_le`: for `p ∈ D(ζ,R)`, `R ≥ ρ(ζ)`: `ρ(p) ≤ 2R`, `D^1(p) ⊂ D(ζ,3R)`, `μ(D^1(p)) = 1`. With `s ≤ 1` as before (`w ∈ D^s(p) ⇒ p ∈ D^1(w)`) and `μ(D^s(p)) ≥ c`: `c·#F ≤ ∑_{p∈F} μ(D^s(p)) ≤ N μ(D(ζ,3R)) ≤ N Cd² μ(D(ζ,R))` for every finite `F`.
* `exists_separated_covering`: Zorn: a maximal set `S` with `|p-q| ≥ (δ/4)(ρ(p)+ρ(q))` for `p ≠ q`. Discs `D^{δ/4}` disjoint. Covering: if `z ∉ S` there is `p` with `|z-p| < (δ/4)(ρ(z)+ρ(p)) ≤ (δ/4)(2ρ(p)+|z-p|)`, so `|z-p| < (2/3)δρ(p)`. `S` is countable (disjoint open sets) and infinite (a finite union of discs is bounded).
  Count: the discs `D^{δ/4}(p)` with `p ∈ D^1(ζ)` are disjoint, have `σ ≥ A⁻¹(δ/4)²` and lie in `D^{R₀}(ζ)`, whose `σ` is `≤ AR₀²`. Something similar is in `MarcoMassanedaOrtega/` (separated coverings): search first.

## Bases
* `IsFockBasis.isFockExpansion` (`B = 1`): Parseval in the Hilbert space of M01: `bₙ = ⟨f,eₙ⟩`, `f = ∑bₙeₙ` in norm, hence pointwise (`norm_sq_le_fockNormSq`), as `HasSum` (unconditional). `‖∑_{s}bₙeₙ‖² = ∑_s|bₙ|²`.
* `covKernel_eq`: `K(·,w) = ∑ ⟨K(·,w),eₙ⟩eₙ`, and `⟨K(·,w),eₙ⟩ = conj ⟨eₙ,K(·,w)⟩ = conj eₙ(w)`; evaluate at `z`.

## Frames
Let `uₙ = k_{pₙ}`, `Tf = (⟨f,uₙ⟩)ₙ`, `⟨f,uₙ⟩ = f(pₙ)/K(pₙ,pₙ)^{1/2}`.
* Diagonal of the reproducing kernel: a basis `e` exists, `K = covKernel e`, so `covKernel_self_bounds`, `le_norm_covKernel` with `B = 1` apply to `K`. Hence `|⟨f,uₙ⟩|² ≃ |f(pₙ)|²e^{-2φ(pₙ)}` and by (2.9) `B₀⁻¹‖f‖² ≤ ∑|⟨f,uₙ⟩|² ≤ B₀‖f‖²`, `B₀ = B₀(Cd,Cs)`.
* `IsSamplingWith.hasBoundedCount`: apply the first inequality of (2.9) to `f = k_ζ` (`‖k_ζ‖ = 1`): `∑ₙ|k_ζ(pₙ)|²e^{-2φ(pₙ)} ≤ Cs`, and `|k_ζ(w)|²e^{-2φ(w)} ≥ c` on `D^r(ζ)`: at most `Cs/c` points in `D^r(ζ)`. `D^1(ζ)` is covered by discs `D^r(ζᵢ)` of `exists_separated_covering` with `δ = r ≤ 1/2`; those which meet `D^1(ζ)` satisfy `|ζᵢ-ζ| < 3ρ(ζ)`, so their number is bounded by `encard_mem_ball_le` with `R = 3ρ(ζ)` and `measure_rhoBall_bounds`.
* `IsFockFrame.isFockExpansion`. (S2) `‖∑_s bₙuₙ‖² = sup_{‖f‖≤1}|∑_s \bar bₙ⟨f,uₙ⟩|² ≤ B₀∑_s|bₙ|²`. (S3) `S = T*T : F² → F²`, `⟨Sf,f⟩ = ∑|⟨f,uₙ⟩|² ≥ B₀⁻¹‖f‖²`: bounded, self-adjoint and bounded below, so invertible (`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`, `c = B₀⁻¹`; Mathlib's Lax–Milgram is only for real spaces). For `f` let `g = S⁻¹f`, `bₙ = ⟨g,uₙ⟩`:
  `f = Sg = ∑bₙuₙ`, `∑|bₙ|² = ⟨Sg,g⟩ = ⟨f,g⟩ ≤ ‖f‖‖g‖ ≤ B₀‖f‖²`.
* `exists_canonicalDual`. Define `T`, `S` once and use them here too. `T*c = ∑cₙuₙ` converges unconditionally in `F²`, hence pointwise. `kt n = S⁻¹uₙ`. `∑ₙ⟨kt m,uₙ⟩uₙ = S(kt m) = u_m`. `(⟨f,kt n⟩)ₙ = (⟨S⁻¹f,uₙ⟩)ₙ = TS⁻¹f`, so `∑ₙ⟨f,kt n⟩uₙ = SS⁻¹f = f`.
  Let `c = (conj uₙ(w))ₙ ∈ ℓ²` (`covKernel_self_bounds`). `K_w := covKernel u (·,w) = T*c ∈ F²`, `(⟨K_w,kt n⟩)ₙ = TS⁻¹T*c`; `TS⁻¹T*` is self-adjoint and fixes `TS⁻¹f`, so `∑ₙ⟨f,kt n⟩conj⟨K_w,kt n⟩ = ⟨TS⁻¹f,c⟩ = ∑ₙ⟨f,kt n⟩uₙ(w) = f(w)`; absolutely convergent (two `ℓ²` sequences), so `HasSum`.
* `norm_normalizedKernel_le`: `norm_fockKernel_le` divided by `K(ζ,ζ)^{1/2} ≥ C^{-1/2}e^{φ(ζ)}`. `IsFockSystem.isFockExpansion`: the larger of the two constants.
* `norm_covKernel_le`. Basis: `K` is the reproducing kernel, `norm_fockKernel_le`. Frame: `|K(z,w)| ≤ ∑|k_{pₙ}(z)||k_{pₙ}(w)| ≤ C e^{φ(z)+φ(w)}∑ₙe^{-d(z,pₙ)^ε-d(pₙ,w)^ε}`; for each `n`, `d(z,pₙ) ≥ d(z,w)/2` or `d(pₙ,w) ≥ d(z,w)/2`, so the sum is `≤ e^{-2^{-ε}d(z,w)^ε}(∑e^{-d(pₙ,w)^ε}+∑e^{-d(z,pₙ)^ε}) ≤ Ce^{-2^{-ε}d(z,w)^ε}` (`tsum_exp_phiDist_le`, `k = 0`).
* `hasKernelEstimates`: collect; `C` the maximum of the constants; `|θ| = |K|/√(KK) ≤ C²e^{-cd^ε}`.
* `exists_isSamplingWith'`. `p` from `exists_separated_covering` with `δ` small. For `f ∈ F²` and `h = |f|e^{-φ}`: by `oscillation_small` (`r = 1/2`, `p = 2`, `ε = η`), for `|w-pₙ| ≤ δρ(pₙ)`: `|h(w)-h(pₙ)| ≤ η‖h‖_{L²(σ,D^{1/2}(pₙ))}`. Integrate over `D^δ(pₙ)`:
  `∫_{D^δ(pₙ)}h² ≤ 2σ(D^δ(pₙ))h(pₙ)² + 2η²σ(D^δ(pₙ))∫_{D^{1/2}(pₙ)}h²`. Sum: the discs `D^δ` cover, and `∑ₙ1_{D^{1/2}(pₙ)} ≤ N_δ ≃ δ^{-2}`, `σ(D^δ) ≤ Aδ²`: `‖f‖² ≤ C∑h(pₙ)² + C'η²‖f‖²` with `C'` independent of `δ` (`N_δσ(D^δ) ≤ C'`): needs `N_δ ≤ C(Cd)δ^{-2}`, by the volume argument above.
  So first fix `η` with `C'η² ≤ 1/2`, then `δ`. Upper sum: `h(pₙ)² ≤ C∫_{D^{1/2}(pₙ)}h²dσ` (`lemma19a`) and bounded overlap.
  Overlap: if `|w-p| < ρ(p)/2` then `ρ(w) ≥ ρ(p)/2 > |w-p|`, so `p ∈ D^1(w)` and `∑ₙ1_{D^{1/2}(pₙ)}(w) ≤ N_δ`; this is false in general for `D^1(pₙ)`. `δ = min(δ(η), 1)`.
