# bridge-bounds-lean

A Lean 4 + Mathlib formalization of results from the anonymous COLT 2027 submission "Finite-Sample Bounds for Estimating Normalizing Constants by Classification" (paper version 2026-11-29).

**Keep this repository private while the paper is under double-blind review.**

## Scope (Tier 1)

Tier 1 covers the deterministic and finite-dimensional results. The probabilistic statements are not formalized yet: the Bernstein bounds, the Berry–Esseen bounds, the minimax lower bound and the Markov chain results.

## Status

| Paper result | Lean declaration (namespace `BridgeBounds`) | Status |
|---|---|---|
| Lemma 1(b): $W$ is non-increasing and continuous, and strictly decreasing once a draw lies in $A$ | `W_antitone`, `W_continuous`, `W_strictAnti` | verified (drop 1.1) |
| Lemma 1(c): $\hat c=\sup\{c:W(c)>0\}$ is the unique root of $W$ when both samples meet $A$ | `estimate` (definition), `exists_root_of_meet`, `root_unique` | verified (drop 2); stated for every realization, so it assumes $f>0$ at the posterior draws and $g>0$ at the proposal draws, which holds almost surely |
| Theorem 5(a), all three claims | `sign_reduction`, `sign_reduction_ge`, `sign_reduction_ge_iff`; general forms `estimate_le_iff`, `nonneg_of_le_estimate`, `le_estimate_iff` | verified (drop 1.1) |
| Lemma 3(b), pointwise | `harmonic_le_min`, `min_le_two_harmonic` | verified (drop 1) |
| Lemma 3(a): $H=s_1\mathbb E_p\pi^\star=s_2\mathbb E_g(1-\pi^\star)$ | `overlap`, `respStar` (definitions), `overlap_eq_s₁_mul`, `overlap_eq_s₂_mul` | verified (drop 2) |
| Lemma 3(b): $\varepsilon_B/2\le H\le\varepsilon_B$ | `bayesError` (definition), `overlap_le_bayesError`, `bayesError_le_two_overlap` | verified (drop 2); assumes $p$ and $g$ measurable and $p$ integrable |
| Lemma 3(c): $I\ge\{1+s_1\chi^2(p\|g)\}^{-1}$ and $I\ge\{1+s_2\chi^2(g\|p)\}^{-1}$ | `chiSq`, `overlapI` (definitions), `chiSq_eq`, `overlapI_eq`, `overlapI_ge_chiSq`, `overlapI_ge_chiSq_swap` | drop 6, not yet verified; assumes $\chi^2<\infty$ in the form $p=0$ where $g=0$ and $p^2/g$ integrable, plus the assumptions of Lemma 3(d); proved by integrating $p(tg-m)^2\ge0$ rather than by Jensen's inequality |
| Lemma 3(d): $\beta=s_1s_2\int(p-g)^2/m\,d\nu$, and $\beta=0$ if and only if $p=g$ almost everywhere | `betaOverlap` (definition), `beta_integrand_identity`, `betaOverlap_eq_integral`, `betaOverlap_eq_zero_iff` | verified (drop 5.1); assumes $p,g$ measurable and integrable with $\int p=\int g=1$, and $s_1+s_2=1$ |
| Corollary 15(c), pointwise | `div_mix_le_div_pair`, `two_harmonic_le_sqrt` | verified (drop 1.1) |
| Corollary 15(c), edge bounds: $(s_i+s_j)H^{(2)}_{ij}/(1+\iota_{ij})\le H_{ij}\le(s_i+s_j)H^{(2)}_{ij}$ | `pairMix`, `twoSampleOverlap`, `intrusion` (definitions), `edgeOverlap_eq`, `twoSampleOverlap_eq`, `edgeOverlap_le`, `edgeOverlap_ge` | verified (drop 6); finite space |
| Lemma 12(e), at the level of the hitting-time equations | `commute_time`, `return_time`, `resistance_well_defined` | verified (drop 1); the link from the equations to expected hitting times is not formalized |
| Lemma 12(e), the overlap matrix of the model on a finite space: row-stochastic, reversible, and its effective resistance is a commute time | `mix`, `piStar`, `expect`, `overlapMat` (definitions), `overlapMat_row_sum`, `overlapMat_reversible`, `commute_time_overlap` | verified (drop 3) |
| Lemma 12(a): $\phi_l\le\phi_j\le\phi_k$, and $u_{kl}\in[\phi_l,\phi_k]$ where the mixture is positive | `potential_le_source`, `sink_le_potential` (network), `potential_bounds` (model) | verified (drop 5.1) |
| Lemma 12(b): $\mathbb E_{p_j}u_{kl}=\phi_j-a_j/s_j$ | `potentialFn` (definition), `expect_potential`, `expect_potential_unit` | verified (drop 3) |
| Lemma 12(c): $\sum_js_j\mathrm{Var}_{p_j}(u_{kl})=R_{kl}-s_k^{-1}-s_l^{-1}$ | `sum_variance_general`, `sum_variance_potential` | verified (drop 3); finite space |
| Lemma 12(c), remaining claims: $\mathbb E_{p_k}u_{kl}-\mathbb E_{p_l}u_{kl}=\beta_{kl}R_{kl}$, $\sum_js_j\mathrm{Var}_{p_j}(u_{kl})=\beta_{kl}R_{kl}$, $R_{kl}\ge s_k^{-1}+s_l^{-1}$, $\beta_{kl}\in[0,1)$ | `betaContrast` (definition, Definition 11), `expect_diff_potential`, `sum_variance_eq_beta_mul`, `resistance_ge_inv_add_inv`, `betaContrast_nonneg`, `betaContrast_lt_one` | verified (drop 5.1) |
| Lemma 12(d): for $K=2$, $R_{12}=1/H$, $\beta_{12}=\beta$, $\sigma_{12}=\sigma_N$, $n_{\mathrm{ov},12}=n_{\mathrm{ov}}$ | `overlap_two`, `resistance_two`, `betaContrast_two`, `sigma_neff_two` | verified (drop 5.1) |
| Corollary 15(b), upper bound: $R_{kl}\le\sum_iH_{j_{i-1}j_i}^{-1}$ for every path without repeated vertices | `series_bound` | verified (drop 5.1) |
| Corollary 15(b), lower bound: Dirichlet's principle $R_{kl}\ge(\psi_k-\psi_l)^2/\mathcal E(\psi,\psi)$ | `energy` (definition), `green`, `resistance_eq_energy`, `dirichlet`, `resistance_ge_of_test` | verified (drop 5.1) |
| Corollary 15(b), lower bound for the path $1,\dots,K$: $R_{1K}\ge R_{\mathrm{path}}^2/(R_{\mathrm{path}}+\Omega)$ | `pathEdge`, `rpathFn`, `pathOmega` (definitions), `energy_rpathFn`, `path_lower_bound` | verified (drop 5.2); vertices `Fin (n + 1)` in path order |

Each declaration's docstring names the paper result it formalizes. The names follow the paper:
- `resp`: the responsibility $\pi_c$;
- `W`: the estimating function;
- `estimate`: $\hat c$;
- `lap`: the overlap Laplacian $\mathrm{diag}(s)(\mathrm{Id}-\mathcal O)$;
- `unitCurrent`: $e_k-e_l$.

## Setup

```
# 1. Lean, if not installed
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# 2. A Mathlib project whose toolchain matches Mathlib
lake +leanprover-community/mathlib4:lean-toolchain new BridgeBounds math
cd BridgeBounds
lake exe cache get

# 3. Copy BridgeBounds.lean, BridgeBounds/*.lean and README.md from this drop into the project,
#    overwriting BridgeBounds.lean, and delete BridgeBounds/Basic.lean.

# 4. Build
lake build
```

Commit `lake-manifest.json`, because it pins the Mathlib commit the proofs were checked against.

## Reporting back

Paste the full output of `lake build`. If it is long, give for each error:
- the file, line and column;
- the error message;
- the goal state, if Lean prints one.

Also list every "declaration uses 'sorry'" warning. No drop so far contains an intentional `sorry`.

## Module system

Every file is a Lean module:
- it starts with `module`;
- it imports with `public import`;
- its declarations sit in an `@[expose] public section`, so the other files can see them and unfold their definitions.

## AI assistance

The Lean code in this repository was drafted with Claude (Anthropic), an AI assistant, and checked by compiling it with Lean and Mathlib. The author reviewed it and is responsible for its content. Commits containing code drafted with Claude carry the trailer `Co-authored-by: Claude <noreply@anthropic.com>`.
