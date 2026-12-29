# Code for the paper

Every empirical number in the paper comes from `mbar_resistance.py`: Table G.1, Figure 2, and the experimental numbers quoted in Section 4 and Appendix G ($R_{15}$, $R_{\mathrm{path}}$, $H^{(2)}_{15}$, the RMSE ratio and coverage ranges, the path bounds of Corollary 15(c), and the condition of Theorem 13 at $\delta=0.05$).

The scripts need Python 3.10 or later, NumPy (tested with 2.x) and SciPy (tested with 1.18).

## Reproducing Table G.1 and Figure 2

```
cd code
python3 mbar_resistance.py --reps 5000 --seed 20261127
```

This takes about two minutes on one core and overwrites two files in this folder. With the seed and the replication count above, both should come out unchanged.
- `results.sty` defines one LaTeX macro for every experimental number quoted in the paper, for example `\numRfifteen`, `\numPathLower` and `\numRatioMin`, together with the caption (`\mbarcaption`) and the body (`\mbartable`) of Table G.1 and the points plotted in Figure 2 (`\netPathPoints`, `\netDirectPoints`). The paper loads this file. Pass `--outdir` to write it elsewhere.
- `results.json` is the raw output.

### What the script does

- **Population quantities.** For $K=5$ unnormalized Gaussians $q_k=Z_k\,\mathcal N(2(k-1),1)$ with equal fractions, it computes the overlap weights $H_{kl}=\mathbb E_m(\pi^\star_k\pi^\star_l)$ by quadrature on a fine grid. From them it derives the overlap Laplacian, the effective resistance $R_{15}$, the path resistance, $\beta_{15}$, $\sigma_{15}=(\beta_{15}R_{15}/N)^{1/2}$ and $n_{\mathrm{ov},15}$.
- **Figure 2.** From the same overlaps it computes the resistance of each wire, the number of draws for a standard deviation of $0.1$ along the path and with the two ends alone, and, for $K=2,\dots,7$ Gaussians at spacing 2, the resistance of the path against the direct resistance of its ends.
- **MBAR.** For $N_k\in\{20,50,200,1000\}$ draws per distribution, it runs MBAR (Newton steps with backtracking on the multinomial log-likelihood) and the two-sample optimal bridge between $p_1$ and $p_5$ (bisection on $W$).
- **Output.** It reports the root mean squared error of MBAR, its ratio to $\sigma_{15}$, the coverage of $\pm1.96\,\sigma_{15}$, the fraction of finite two-sample estimates, and the two-sample effective overlap.

## Self-checks (`checks/`)

These scripts check statements of the paper numerically. No number in the paper comes from them. Each runs in a few seconds.

- **`check_identities.py`.** The identities of Lemma 12 on random discrete problems, to machine precision: the maximum principle, $\mathbb E_{p_j}u_{kl}=\phi_j-a_j/s_j$, $\mathbb E_{p_k}u_{kl}-\mathbb E_{p_l}u_{kl}=R_{kl}-s_k^{-1}-s_l^{-1}$, and $\sum_jN_j\mathrm{Var}_{p_j}(u_{kl})=N(R_{kl}-s_k^{-1}-s_l^{-1})$. It also checks that the asymptotic variance of MBAR equals $\sigma_{kl}^2$.
- **`check_lower_bound.py`.** The two base measures in the proof of Theorem 14, on a random discrete problem, with every inequality of the proof: the density ratio, the KL bound, the shift of the contrast and the overlap weights.
- **`constants_multi.py`.** The constants $7.6$ and $59$ of Theorem 13, from the bounds in its proof under $N\ge200R_{\max}\mathsf L_K$.
- **`check_chain_lemmas.py`.** Lemma F.3(i) (the disk bound, the coefficients $\mathfrak c_1$, $\mathfrak c_2$ and $\mathfrak c_k$, and the bound in (i)) and Lemma F.5 ($\zeta_W\le\zeta_P$), on random reversible chains. It also computes the expected squared $\mathcal H^+$-norm of the gradient for Gaussian paths.
- **`check_path_bounds.py`.** Lemma 12(e) and Corollary 15(c), on random discrete problems and on the five unit Gaussians:
  - the overlap matrix $\mathcal O$ is stochastic and reversible, with $\mathcal H=\mathrm{diag}(\mathbf s)(\mathrm{Id}-\mathcal O)$;
  - $R_{kl}$ equals the commute time of the chain $\mathcal O$;
  - the edge bounds $(s_i+s_j)H^{(2)}_{ij}/(1+\iota_{ij})\le H_{ij}\le(s_i+s_j)H^{(2)}_{ij}$ hold, and $\mathrm{BC}^2\le I^{(2)}\le\mathrm{BC}$ holds for equal fractions;
  - the two-sided path bound holds.
