# BridgeBounds

A Lean 4 formalization, with Mathlib, of the deterministic and finite-dimensional results of the paper *Finite-Sample Bounds for Estimating Normalizing Constants by Classification*, an anonymous submission to COLT 2027.

**Keep this repository private while the paper is under double-blind review.**

## Paper version

The statements are checked against the paper of 21 December 2026. Its text is the block between the `BEGIN SHARED TEXT` and `END SHARED TEXT` markers of `submission.tex` and `arxiv.tex`, which has SHA-256 `38c8755d8e8850baebac49bb75e398ac5fc340742e59a3db019dc7e2d22a72bf`. Result and equation numbers below refer to that version; the docstrings in the Lean files use the same numbers. When the paper changes, recheck the table against it and update the hash.

## Building

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc2` (file `lean-toolchain`) |
| Mathlib | tag `v4.37.0-rc2`, commit `0c200c9b54fe785fbaeea52be8f47c60245788bc` (file `lake-manifest.json`) |

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
```

`lake build` checks every declaration in the table below. The workflow `.github/workflows/lean_action_ci.yml` runs the same build on every push and then builds the documentation with doc-gen4. The repository contains no `sorry` and no `axiom`.

## Formalized results

Every declaration listed below compiles: `lake build` checks it against the pinned Mathlib. Every declaration is in the namespace `BridgeBounds`.

| Paper result | Lean declarations | File | Differences from the paper statement |
|---|---|---|---|
| Lemma 1(b): $W$ is continuous and non-increasing, and strictly decreasing once a draw lies in $A$ | `W_continuous`, `W_antitone`, `W_strictAnti` | `SignReduction` | The formula $W'(c)=-\sum\pi_c(1-\pi_c)$ is not formalized. |
| Lemma 1(c): if $f>0$ at every posterior draw, $g>0$ at every proposal draw and both samples meet $A$, then $\hat c=\sup\{c:W(c)>0\}$ is the unique root of $W$ | `estimate` (definition), `exists_root_of_meet`, `root_unique` | `SignReduction`, `Root` | Same hypotheses. Not formalized: $\widehat{\mathcal Z}$ is the unique positive solution of eq. (1). |
| Definition 2: $H$, $I$ and $\beta$ | `overlap`, `overlapI`, `betaOverlap` (definitions), `respStar` (the responsibility $\pi^\star$) | `Overlap`, `ChiSquare` | $n_{\mathrm{ov}}$ and $\sigma_N$ are not separate definitions; they appear in `sigma_neff_two`. |
| Lemma 3(a): $H=s_1\mathbb E_p\pi^\star=s_2\mathbb E_g(1-\pi^\star)$ | `overlap_eq_s₁_mul`, `overlap_eq_s₂_mul` | `Overlap` | None. |
| Lemma 3(b): $\varepsilon_B/2\le H\le\varepsilon_B$ | `bayesError` (definition), `overlap_le_bayesError`, `bayesError_le_two_overlap`; pointwise steps `harmonic_le_min`, `min_le_two_harmonic` | `Overlap`, `OverlapPointwise` | Assumes $p$ and $g$ measurable and $p$ integrable, which the paper leaves implicit. |
| Lemma 3(c): $I\ge\{1+s_1\chi^2(p\Vert g)\}^{-1}$ and $I\ge\{1+s_2\chi^2(g\Vert p)\}^{-1}$ | `chiSq` (definition), `chiSq_eq`, `overlapI_eq`, `overlapI_ge_chiSq`, `overlapI_ge_chiSq_swap` | `ChiSquare` | Assumes $\chi^2(p\Vert g)<\infty$ in the form "$p=0$ wherever $g=0$, and $p^2/g$ integrable" (with $p$ and $g$ exchanged for the second bound); for $\chi^2=\infty$ the paper's bound reads $I\ge0$. Also assumes the hypotheses of Lemma 3(d). The proof integrates $p(tg-m)^2\ge0$ instead of using Jensen's inequality. |
| Lemma 3(d): $\beta=s_1s_2\int(p-g)^2/m\,d\nu$, and $\beta=0$ if and only if $p=g$ almost everywhere | `beta_integrand_identity`, `betaOverlap_eq_integral`, `betaOverlap_eq_zero_iff` | `Overlap` | Assumes $p$ and $g$ measurable and integrable, with $\int p=\int g=1$ and $s_1+s_2=1$. |
| Theorem 5(a), all three claims | `sign_reduction`, `sign_reduction_ge`, `sign_reduction_ge_iff`; general forms `estimate_le_iff`, `nonneg_of_le_estimate`, `le_estimate_iff` | `SignReduction` | Stated for every realization of the draws, which implies the paper's "for every joint law of the draws". |
| Definition 11: $\beta_{kl}=1-(s_k^{-1}+s_l^{-1})/R_{kl}$ | `betaContrast` (definition) | `Contrast` | $R_{kl}$ is $\phi_k-\phi_l$; see Conventions. |
| Lemma 12(a): $\phi_l\le\phi_j\le\phi_k$, and $u_{kl}$ takes values in $[\phi_l,\phi_k]$ | `potential_le_source`, `sink_le_potential` (for every reversible network), `potential_bounds` (for the overlap matrix of the model) | `Energy`, `Contrast` | Finite $\Theta$. The bound on $u_{kl}$ is stated where the mixture $m$ is positive. |
| Lemma 12(b): $\mathbb E_{p_j}u_{kl}=\phi_j-a_j/s_j$ | `expect_potential_unit`; general right-hand side `expect_potential` | `Potential` | Finite $\Theta$. |
| Lemma 12(c): $\sum_jN_j\mathrm{Var}_{p_j}(u_{kl})=N\beta_{kl}R_{kl}$, $\mathbb E_{p_k}u_{kl}-\mathbb E_{p_l}u_{kl}=\beta_{kl}R_{kl}$, $R_{kl}\ge s_k^{-1}+s_l^{-1}$, $\beta_{kl}\in[0,1)$ | `sum_variance_potential`, `sum_variance_eq_beta_mul`, `expect_diff_potential`, `resistance_ge_inv_add_inv`, `betaContrast_nonneg`, `betaContrast_lt_one`; general right-hand side `sum_variance_general` | `Potential`, `Contrast` | Finite $\Theta$. The variance identity is stated with $s_j$ in place of $N_j$, that is, divided by $N$. |
| Lemma 12(d): for $K=2$, $R_{12}=1/H$, $\beta_{12}=\beta$, $\sigma_{12}=\sigma_N$ and $n_{\mathrm{ov},12}=n_{\mathrm{ov}}$ | `overlap_two`, `resistance_two`, `betaContrast_two`, `sigma_neff_two` | `Contrast` | Finite $\Theta$. $H$ is the finite sum of `overlap_two`, not the integral `overlap` of `Overlap`. |
| Lemma 12(e): $\mathcal O$ is row-stochastic and reversible with respect to $s$; $R_{kl}$ is the commute time between $k$ and $l$; the mean return time to $k$ is $1/s_k$ | `overlapMat` (definition), `overlapMat_row_sum`, `overlapMat_reversible`, `commute_time_overlap`; for every reversible network `commute_time`, `return_time`, `resistance_well_defined` | `Potential`, `Resistance` | Finite $\Theta$. Hitting times enter as solutions of the first-step equations; that the expected hitting times solve them, and that $\mathcal O$ is the transition matrix of the overlap chain, are not formalized. See Conventions for $\mathcal H=\mathrm{diag}(s)(\mathrm{Id}-\mathcal O)$. |
| Corollary 15(b), upper bound: $R_{kl}\le\sum_{i=1}^rH_{j_{i-1}j_i}^{-1}$ for every path $k=j_0,\dots,j_r=l$ in the overlap graph | `series_bound` | `Energy` | The path has no repeated vertex and positive edge overlaps, which is what a path in the overlap graph means. |
| Corollary 15(b), lower bound for the path $1,\dots,K$: $R_{1K}\ge R_{\mathrm{path}}^2/(R_{\mathrm{path}}+\Omega)$ | `pathEdge`, `rpathFn`, `pathOmega` (definitions), `energy_rpathFn`, `path_lower_bound`; Dirichlet's principle `energy` (definition), `green`, `resistance_eq_energy`, `dirichlet`, `resistance_ge_of_test`, `resistance_ge_of_test'` | `Energy`, `Path` | The vertices are `Fin (n + 1)` in path order, so the paper's vertex $j$ is vertex $j-1$, and `rpathFn j` is the paper's $R_{\mathrm{path}}(j+1)$. |
| Corollary 15(c), edge bounds: $(s_i+s_j)H^{(2)}_{ij}/(1+\iota_{ij})\le H_{ij}\le(s_i+s_j)H^{(2)}_{ij}$ | `pairMix`, `twoSampleOverlap`, `intrusion` (definitions), `edgeOverlap_eq`, `twoSampleOverlap_eq`, `edgeOverlap_le`, `edgeOverlap_ge`; pointwise step `div_mix_le_div_pair` | `EdgeOverlap`, `OverlapPointwise` | Finite $\Theta$. |
| Corollary 15(c), $I^{(2)}_{ij}\le\mathrm{BC}_{ij}$ | `two_harmonic_le_sqrt` (pointwise) | `OverlapPointwise` | Only the pointwise inequality $2xy/(x+y)\le\sqrt{xy}$. |
| Lemma F.3: the characteristic function of a reversible chain, with the eigenvalue $\lambda_\omega$, its simplicity, and parts (i)–(iii) | `lemma_F3` | `CharFunction` | On a finite state space $\Theta$. The constant is $C_\star=1000$; the bounds proved are smaller. |

## Not formalized

- **Lemma 1:** parts (a) and (d), the formula for $W'$ in (b), and the claim about eq. (1) in (c).
- **Lemma 3(e):** the asymptotic variance.
- **Corollary 15(c):** the bound $\mathrm{BC}_{ij}^2\le I^{(2)}_{ij}$, the two-sided bound on $R_{1K}$ along a path, and the numbers of draws.
- **Probabilistic results:** Theorem 5(b),(c), Corollary 6, Theorems 7 and 8, Proposition 9, Corollary 10, Theorems 13 and 14, Corollary 15(a), and Theorems 18, 19 and 20 (Markov chain draws).
- **Appendix:** the results of the appendix, except where they are listed above.

## Lemma F.3: setting and proof

The file `CharFunction` states and proves Lemma F.3, the characteristic function of a reversible chain, on a finite state space $\Theta$.

**Setting.**
- `RevChain Θ` is Assumption 16 on $\Theta$: a stationary law $p>0$; a transition matrix $P$, reversible with respect to $p$; and spectral gaps $\gamma\in(0,1]$ and $\gamma_->0$.
- The gaps are stated as $(-1+\gamma_-)\Vert v\Vert^2\le\langle v,Pv\rangle\le(1-\gamma)\Vert v\Vert^2$ for real $v$ with $\mathbb E_pv=0$. For the $p$-self-adjoint $P$, this is the paper's $\mathrm{spec}(P|L^2_0)\subset[-1+\gamma_-,1-\gamma]$.
- `γs` is $\gamma_*=\min(\gamma,\gamma_-)$.

**Objects.**
- `twist (center y) (ω * I)` is $\chi_\omega=e^{i\omega y^\circ/2}$, and `opK (center y) (ω * I)` is $\mathsf K_\omega$ (`opKLin` is the same operator as a linear map).
- `charFun (center y) ω k` is $\mathbb E_p\exp\{i\omega\sum_{j=1}^ny^\circ(X_j)\}$ with $n=k+1$, written as a sum over paths of the chain started from $p$.
- `var y` is $V_y$, and `asympVar y` is $\sigma_y^2=\langle y^\circ,(2\mathsf F-\mathrm{Id})y^\circ\rangle$ with $\mathsf F=(\mathrm{Id}-P+\Pi)^{-1}$. That this formula equals the asymptotic variance is not formalized.

**Statement.** `lemma_F3` states the lemma: there is an absolute constant $C_\star\ge1$ (the proof takes $C_\star=1000$) such that, for $|\omega|\le\gamma_*/16$, $\mathsf K_\omega$ has a single eigenvalue within $\gamma/2$ of one, it is simple (its generalized eigenspace has dimension one), and the characteristic function decomposes with bounds (i), (ii) and (iii).

**Proof.** On a finite space the proof needs no complex analysis.
- `charFun_eq_bil` (the Markov property) writes the characteristic function as $\mathbb E_p[\chi_\omega\,\mathsf K_\omega^k\chi_\omega]$.
- `eig_props`: $\lambda_\omega$ is the fixed point of a contraction on the disk $|\mu-1|\le\gamma/4$ (`ContractingWith`), and the only eigenvalue within $\gamma/2$ of one. The block equations on centred functions are solved by coercivity (`coercive`) and finite dimension.
- `eig_simple`: the eigenvector $\varphi_\omega=1+\psi_\omega$ spans the generalized eigenspace, because every eigenvector of $\lambda_\omega$ is a multiple of $\varphi_\omega$ and $\mathsf K_\omega-\lambda_\omega$ is injective on the bilinear complement of $\varphi_\omega$.
- `decomposition` (parts (ii) and (iii)): on that complement the centred part contracts by $1-\gamma_*/2$ at each step (`W_step`). This uses the absolute spectral gap $\Vert Pz\Vert\le(1-\gamma_*)\Vert z\Vert$ on centred functions, obtained by polarizing the two one-sided bounds of Assumption 16 (`nrm_opP_le_gap`).
- `eig_cubic` (part (i)): a direct second-order expansion of the fixed-point equation, with the comparison solution $(i\omega/2)(2\mathsf Fy^\circ-y^\circ)$ and the identity $V+\langle y^\circ,Py^\circ\rangle+\langle y^\circ+Py^\circ,2\mathsf Fy^\circ-y^\circ\rangle=2\sigma_y^2$.
- `sigma2_nonneg` and `sigma2_add_vr_le` bound $\sigma_y^2$ through $\sigma_y^2=\Vert h\Vert^2-\Vert Ph\Vert^2$ with $h=\mathsf Fy^\circ$.

The proof takes $C_\star=1000$; the bounds it proves are smaller.

## Written, not yet compiled

These files contain complete proofs without `sorry`, which have not yet been compiled.

| Paper result | Lean declarations | File | Differences from the paper statement |
|---|---|---|---|
| Lemma C.1: the mean $\mu(t)$ and variance $v(t)$ of $W(c^\star+t)$ under independent sampling, parts (a)–(c) | `meanW_eq`, `meanW_sign`, `abs_meanW_bounds`, `abs_meanW_add_le`, `varW_zero`, `varW_le_cosh`, `varW_bounds` | `MeanVar` | $\mu$ and $v$ are defined by their closed forms $N(s_2\mathbb E_g[1-\pi_t]-s_1\mathbb E_p\pi_t)$ and $N(s_2\mathrm{Var}_g\pi_t+s_1\mathrm{Var}_p\pi_t)$, which are the mean and variance of $W(c^\star+t)$ under Assumption 4 by linearity and independence. The sign of $\mu(t)$ is stated as three cases. |
| Corollary 15(c), the rest: $I^{(2)}_{ij}=4H^{(2)}_{ij}$ with equal fractions, $\mathrm{BC}_{ij}^2\le I^{(2)}_{ij}\le\mathrm{BC}_{ij}$, and the two-sided bound on $R_{1K}$ along the path $1,\dots,K$ | `overlapI2_eq`, `bhattacharyya_sq_le_overlapI2`, `overlapI2_le_bhattacharyya`, `path_resistance_two_sided` | `PathOverlap` | On a finite state space. The upper bound holds for any $\bar\iota$ that bounds the intrusions of the path's edges (the paper takes their maximum), and the two-sample overlaps along the path are assumed positive. The last sentence, on the number of draws, rests on the probabilistic Corollary 15(a) and is not formalized. |

## Lemma F.2: first bound written, not yet compiled

The file `Bennett` states and proves the first bound of Lemma F.2, the Bennett-type inequality for reversible chains, on a finite state space $\Theta$ (`lemma_F2`): for $r\ge0$ with $(1-\gamma)e^{rM}<1$, which is the paper's $r<\log\{1/(1-\gamma)\}/M$, $\mathbb E_p\exp\{r\sum_{j\le k}u(X_j)\}\le\exp\{(k+1)\gamma\mathrm{Var}_p(u)\,\mathbb E\mathsf h_M(rL_\gamma)\}$, with the closed form of $\gamma\mathrm{Var}_p(u)\,\mathbb E\mathsf h_M(rL_\gamma)$. The structure `GapChain` assumes only the upper spectral gap, as the lemma does. The file contains no `sorry`; the proofs of Bennett's lemma (`mean_exp_le`) and of the key inequality (`key_ineq`) have not been compiled yet.

**Proof.** The Markov property (`mgf_eq_ip`), the comparison with the lazy chain (`quad_P_le`), Cauchy–Schwarz with a positive weight (`ip_opT_le_z`), positivity and polarization (`abs_ip_opT_le`, `sq_opT_le`), and the iteration (`ip_iter_le`). Bennett's lemma comes from the pointwise bound `exp_le_bennett`, proved from the exponential series. The key inequality $\gamma\mathbb E_p[e^{ru}/\{z_0-(1-\gamma)e^{ru}\}]\le1$ expands each term as a geometric series of exponentials, applies Bennett's bound term by term (`geom_bennett`), and replaces the stochastic ordering of geometric laws by the closed-form inequality `geomA_anti`.

**Not yet formalized:** the second bound of Lemma F.2, through $b(\gamma)$.

## Conventions

- **Finite space for $K$ distributions.** In `Potential`, `Contrast`, `EdgeOverlap`, `Energy`, `Resistance` and `Path`, $\Theta$ is a finite type. The base measure gives weight `w θ ≥ 0` to the point `θ`, and `P k θ ≥ 0` is the density of $p_k$, with `∑ θ, w θ * P k θ = 1`. Integrals are the sums `∑ θ, w θ * (⋯)`. The two-distribution results in `Overlap`, `ChiSquare`, `OverlapPointwise`, `SignReduction` and `Root` hold on a general measurable space.
- **Potentials and resistances.** A potential is any solution `φ` of `lap s O φ = unitCurrent k l`, that is $\mathcal H\phi=e_k-e_l$, and $R_{kl}$ is `φ k - φ l`. This difference does not depend on the solution chosen (`resistance_well_defined`). The paper writes $R_{kl}=(e_k-e_l)^\top\mathcal H^+(e_k-e_l)$; the pseudo-inverse is not formalized.
- **Connectivity.** The paper assumes that the overlap graph is connected. Here this is the hypothesis `hker`: the kernel of `lap s O` consists of the constant vectors.
- **The overlap Laplacian.** `lap s O` is defined as $\mathrm{diag}(s)(\mathrm{Id}-\mathcal O)$, the identity in Lemma 12(e). `lap_eq_sum` and `s_mul_overlapMat` show that it acts as $\sum_{k<l}H_{kl}(e_k-e_l)(e_k-e_l)^\top$ with $H_{kl}=\mathbb E_m(\pi^\star_k\pi^\star_l)$, the second form of the paper's definition of $\mathcal H$. The first form, $\mathbb E_m(\mathrm{diag}\,\pi^\star-\pi^\star\pi^{\star\top})$, is not stated.
- **The estimate.** $\hat c$ takes values in `EReal`, that is $[-\infty,\infty]$.
- **Densities.** Unnormalized and normalized densities are real-valued functions `Θ → ℝ` with nonnegativity hypotheses.

## Names

| Paper | Lean | Paper | Lean |
|---|---|---|---|
| $\pi_c$ | `resp` | $W$ | `W` |
| $\hat c$ | `estimate` | $A=\{f>0,g>0\}$ | `InA` |
| $\pi^\star$ (two distributions) | `respStar` | $\pi^\star_k$ ($K$ distributions) | `piStar` |
| $H$, $I$, $\beta$ | `overlap`, `overlapI`, `betaOverlap` | $\varepsilon_B$, $\chi^2$ | `bayesError`, `chiSq` |
| $m$, $m_{ij}$ | `mix`, `pairMix` | $\mathbb E_{p_j}$ | `expect` |
| $\mathcal O$ | `overlapMat` | $\mathcal H$ | `lap` |
| $e_k-e_l$ | `unitCurrent` | $u_{kl}$ | `potentialFn` |
| $\beta_{kl}$ | `betaContrast` | $\mathcal E$ | `energy` |
| $H_{i,i+1}$ on the path | `pathEdge` | $R_{\mathrm{path}}(\cdot)$, $\Omega$ | `rpathFn`, `pathOmega` |
| $H^{(2)}_{ij}$ | `twoSampleOverlap` | $\iota_{ij}$ | `intrusion` |

## Module system

Every file is a Lean module:
- it starts with `module`;
- it imports with `public import`;
- its declarations sit in an `@[expose] public section`, so the other files can see them and unfold their definitions.

## AI assistance

The Lean code in this repository was drafted with Claude (Anthropic), an AI assistant, and checked by compiling it with Lean and Mathlib. The author reviewed it and is responsible for its content. Commits containing work drafted with Claude carry the trailer `Co-authored-by: Claude <noreply@anthropic.com>`.
