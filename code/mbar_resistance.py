#!/usr/bin/env python3
"""Effective resistance and the efficient variance of MBAR (Table G.1 and Figure 2 of the paper).

K = 5 unnormalized Gaussians q_k = Z_k N(2(k-1), 1), log Z_k = k - 1, with n draws from each.
Population quantities (pairwise overlaps H_kl, the overlap Laplacian, the effective resistance
R_15, the factor beta_15 and the efficient standard deviation sigma_15) are computed by
quadrature; MBAR is computed by Newton steps with backtracking. For comparison, the two-sample
optimal bridge uses the draws of p_1 and p_5 only. Also computes the two-sided path bounds of the
annealing-path corollary, and the numbers of Figure 2 (the edge resistances of the network, and the
resistance of a path of K Gaussians against the direct resistance of its ends, for K = 2,...,7).
Writes results.sty (every number quoted in the paper, the caption and the body of Table G.1, and the
points plotted in Figure 2, as LaTeX macros) to --outdir (default: the folder of this file) and the raw
output results.json next to this file.
Usage: python3 mbar_resistance.py [--reps R] [--seed S] [--outdir DIR]
"""
import argparse, json, os

__version__ = "2026-12-28"
import numpy as np
from scipy import integrate
from scipy.special import logsumexp
from scipy.stats import norm

K = 5
MU = 2.0 * np.arange(K)
LOGZ = np.arange(K, dtype=float)
TRUTH = LOGZ[K - 1] - LOGZ[0]


def population(s):
    """Overlap Laplacian for allocation s, by quadrature on a fine grid."""
    x = np.linspace(MU.min() - 14, MU.max() + 14, 200001)
    P = norm.pdf(x[None, :], MU[:, None], 1.0)          # p_k(x)
    m = s @ P
    pi = s[:, None] * P / m[None, :]
    H = np.zeros((K, K))
    for k in range(K):
        for l in range(K):
            if k != l:
                H[k, l] = integrate.trapezoid(pi[k] * pi[l] * m, x)
    Lap = np.diag(H.sum(1)) - H
    return H, Lap


def resistance(Lap, k, l):
    a = np.zeros(len(Lap)); a[k], a[l] = 1.0, -1.0
    return float(a @ np.linalg.pinv(Lap) @ a)


def mbar(LQ, lab, nk):
    """Maximum-likelihood intercepts c (with c_1 = 0) of the multinomial logistic regression."""
    N = LQ.shape[0]
    ls = np.log(nk / N)
    c = np.zeros(K)

    def state(c):
        A = LQ + (ls - c)[None, :]
        lse = logsumexp(A, axis=1)
        P = np.exp(A - lse[:, None])
        return np.sum(A[np.arange(N), lab] - lse), P, P.sum(0) - nk

    val, P, g = state(c)
    for _ in range(200):
        J = np.diag(P.sum(0)) - P.T @ P
        step = np.zeros(K)
        step[1:] = np.linalg.solve(J[1:, 1:], g[1:])
        tt = 1.0
        while True:
            nval, nP, ng = state(c + tt * step)
            if nval >= val - 1e-10 or tt < 1e-10:
                break
            tt /= 2
        c, val, P, g = c + tt * step, nval, nP, ng
        if np.max(np.abs(g)) < 1e-10 * N:
            break
    return c[K - 1] - c[0]


def two_sample_bridge(lr_post, lr_prop):
    """Root of W(c) = sum_i {1 - pi_c(prop_i)} - sum_j pi_c(post_j); log ratios lr = log(q_5/q_1)."""
    n1, n2 = len(lr_post), len(lr_prop)
    off = np.log(n1 / n2)
    def W(c):
        pj = 1.0 / (1.0 + np.exp(off + lr_post - c))
        pi_ = 1.0 / (1.0 + np.exp(off + lr_prop - c))
        return np.sum(1.0 - pi_) - np.sum(pj)
    lo, hi = -60.0, 60.0
    if W(hi) > 0:
        return np.inf
    if W(lo) <= 0:
        return -np.inf
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if W(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reps", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261127)
    ap.add_argument("--outdir", default=os.path.dirname(os.path.abspath(__file__)))
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)
    rng = np.random.default_rng(args.seed)
    s = np.full(K, 1.0 / K)
    H, Lap = population(s)
    R15 = resistance(Lap, 0, K - 1)
    Rpath = float(np.sum(1.0 / H[np.arange(K - 1), np.arange(1, K)]))
    beta15 = 1.0 - (1 / s[0] + 1 / s[K - 1]) / R15
    Rmax = max(resistance(Lap, i, j) for i in range(K) for j in range(i + 1, K))
    # two-sample overlap of p_1 and p_5 with s_1 = s_2 = 1/2
    H2 = population_two()
    out = {"R15": R15, "Rpath": Rpath, "beta15": beta15, "R_max": Rmax,
           "H_adjacent": [float(H[k, k + 1]) for k in range(K - 1)], "H15_two_sample": H2, "rows": []}
    pb = path_bounds(s, H)
    out["path_bounds"] = pb
    net = network(H, R15, Rmax, beta15, H2)
    out["network"] = net
    for n in [20, 50, 200, 1000]:
        N = K * n
        sigma = np.sqrt(beta15 * R15 / N)
        nov = N * beta15 / R15
        errs, berrs = [], []
        for r in range(args.reps):
            th = np.concatenate([rng.normal(MU[k], 1.0, n) for k in range(K)])
            lab = np.repeat(np.arange(K), n)
            LQ = norm.logpdf(th[:, None], MU[None, :], 1.0) + LOGZ[None, :]
            errs.append(mbar(LQ, lab, np.full(K, float(n))) - TRUTH)
            i1, i5 = lab == 0, lab == K - 1
            lr_post = LQ[i5, K - 1] - LQ[i5, 0]     # "posterior" p_5, proposal p_1
            lr_prop = LQ[i1, K - 1] - LQ[i1, 0]
            berrs.append(two_sample_bridge(lr_post, lr_prop) - TRUTH)
        errs, berrs = np.array(errs), np.array(berrs)
        fin = np.isfinite(berrs)
        row = {"n": n, "N": N, "sigma15": sigma, "nov15": nov,
               "mbar_rmse": float(np.sqrt(np.mean(errs ** 2))),
               "mbar_rmse_over_sigma": float(np.sqrt(np.mean(errs ** 2)) / sigma),
               "mbar_coverage": float(np.mean(np.abs(errs) <= 1.96 * sigma)),
               "bridge_finite": float(np.mean(fin)),
               "bridge_rmse_finite": float(np.sqrt(np.mean(berrs[fin] ** 2))) if fin.any() else float("nan"),
               "two_sample_nov": float(2 * n * H2 * (1 - H2 / 0.25))}
        out["rows"].append(row)
        print(row, flush=True)
    out["reps"] = args.reps; out["seed"] = args.seed
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w") as f:
        json.dump(out, f, indent=1)
    lines = [r"\begin{tabular}{@{}rrrcccrc@{}}\toprule",
             r" & & & \multicolumn{3}{c}{MBAR, all $5N_k$ draws} & \multicolumn{2}{c}{bridge, $p_1$ and $p_5$ only}\\",
             r"\cmidrule(lr){4-6}\cmidrule(l){7-8}",
             r"$N_k$ & $\sigma_{15}$ & $n_{\mathrm{ov},15}$ & RMSE & RMSE$/\sigma_{15}$ & coverage & finite (\%) & $\neff$\\\midrule"]
    for row in out["rows"]:
        lines.append(f"{row['n']} & {row['sigma15']:.3f} & {row['nov15']:.1f} & {row['mbar_rmse']:.3f} & "
                     f"{row['mbar_rmse_over_sigma']:.2f} & {row['mbar_coverage']:.3f} & "
                     f"{100 * row['bridge_finite']:.0f} & {row['two_sample_nov']:.3f}\\\\")
    lines.append(r"\bottomrule\end{tabular}")
    table = "\n".join(lines)
    ratios = [row["mbar_rmse_over_sigma"] for row in out["rows"]]
    covs = [row["mbar_coverage"] for row in out["rows"]]
    nov2 = [row["two_sample_nov"] for row in out["rows"]]
    def sci(x):
        m, e = f"{x:.1e}".split("e")
        return f"{m}\\times10^{{{int(e)}}}"
    def sci0(x):
        m, e = f"{x:.0e}".split("e")
        return f"{m}\\times10^{{{int(e)}}}"
    def points(rows, key):
        """Points (distance, log10 of the resistance) for the right panel of Figure 2."""
        return " ".join(f"({row['d']:g},{np.log10(row[key]):.3f})" for row in rows)
    macros = {
        "numCodeVersion": __version__, "numReps": str(args.reps), "numSeed": str(args.seed),
        "numRfifteen": f"{R15:.1f}", "numRpath": f"{Rpath:.1f}", "numRmax": f"{Rmax:.1f}",
        "numBetafifteen": f"{beta15:.3f}", "numHtwo": sci(H2),
        "numHadjMin": f"{min(out['H_adjacent']):.4f}", "numHadjMax": f"{max(out['H_adjacent']):.4f}",
        "numOmegaRatio": f"{pb['Omega_over_Rpath']:.2f}", "numIota": f"{max(pb['iota']):.3f}",
        "numPathLower": f"{pb['lower']:.1f}", "numPathUpper": f"{pb['upper']:.1f}",
        "numRatioMin": f"{min(ratios):.2f}", "numRatioMax": f"{max(ratios):.2f}",
        "numCovMin": f"{min(covs):.3f}", "numCovMax": f"{max(covs):.3f}", "numNovTwoMax": f"{max(nov2):.3f}",
        # Figure 2 and the text that refers to it
        "numEdgeEnd": f"{net['edge_end']:.1f}", "numEdgeMid": f"{net['edge_mid']:.1f}",
        "numEdgeSkip": f"{round(net['edge_skip'], -1):.0f}", "numEdgeFar": sci0(net["edge_far"]),
        "numResTwo": sci(net["direct"]), "numDrawsPath": f"{round(net['draws_path'], -2):.0f}",
        "numDrawsTwo": sci(net["draws_direct"]), "numCountTwo": f"{net['count_direct']:.2f}",
        "numCondition": sci(net["condition"]), "numPathCoef": f"{net['path_coef']:.1f}",
        "netPathPoints": points(net["scaling"], "path"), "netDirectPoints": points(net["scaling"], "direct"),
    }
    cap = ("Root mean squared error (RMSE) of MBAR for $\\log(Z_5/Z_1)$, against its asymptotic standard deviation "
           "$\\sigma_{15}$; coverage: the fraction of replications with error within $\\pm1.96\\,\\sigma_{15}$; finite: the "
           "percentage of replications in which the two-sample bridge estimate is finite; $\\neff$: the effective overlap of "
           "that bridge. For every $N_k$, RMSE$/\\sigma_{15}$ lies between $\\numRatioMin$ and $\\numRatioMax$ and the "
           "coverage between $\\numCovMin$ and $\\numCovMax$, while the two-sample bridge has $\\neff\\le\\numNovTwoMax$.")
    with open(os.path.join(args.outdir, "results.sty"), "w") as f:
        f.write("%% results.sty: generated by code/mbar_resistance.py (version %s, seed %d, %d replications per row).\n"
                "%% Do not edit; rerun the script instead.\n" % (__version__, args.seed, args.reps))
        f.write("\\ProvidesPackage{results}[%s numbers generated by code/mbar_resistance.py]\n" % __version__.replace("-", "/"))
        for k, v in macros.items():
            f.write("\\newcommand{\\%s}{%s}\n" % (k, v))
        f.write("\\newcommand{\\mbarcaption}{" + cap + "}\n")
        f.write("\\newcommand{\\mbartable}{%\n" + table + "}\n")


def path_bounds(s, H):
    """Quantities of Corollary 15(c) for the path 1,...,K with equal fractions: consecutive two-sample
    overlaps I2 (equal fractions), intrusions eps, omega = Omega / R_path, and the two-sided bound."""
    x = np.linspace(MU.min() - 14, MU.max() + 14, 200001)
    P = norm.pdf(x[None, :], MU[:, None], 1.0)
    I2, eps = [], []
    for i in range(K - 1):
        j = i + 1
        I2.append(integrate.trapezoid(2 * P[i] * P[j] / (P[i] + P[j]), x))
        mij = s[i] * P[i] + s[j] * P[j]
        base = integrate.trapezoid(P[i] * P[j] / mij, x)
        intr = sum(s[l] * integrate.trapezoid(P[i] * P[j] * P[l] / mij ** 2, x) for l in range(K) if l not in (i, j))
        eps.append(intr / base)
    I2, eps = np.array(I2), np.array(eps)
    Rp = np.concatenate([[0.0], np.cumsum(1.0 / H[np.arange(K - 1), np.arange(1, K)])])
    Omega = sum(H[a, b] * (Rp[b] - Rp[a]) ** 2 for a in range(K) for b in range(a + 2, K))
    omega = Omega / Rp[-1]
    S = float(np.sum(1.0 / I2))
    return {"I2": I2.tolist(), "iota": eps.tolist(), "Omega": float(Omega), "Omega_over_Rpath": float(omega),
            "lower": 2 * K / (1 + omega) * S, "upper": 2 * (1 + float(eps.max())) * K * S}


def network(H, R15, Rmax, beta15, H2, delta=0.05, sd=0.1):
    """Numbers of Figure 2: resistances of the wires, draws for standard deviation sd of log(Z_5/Z_1) through
    the path and with the two ends alone (the asymptotic variances are beta R / N in both cases), the overlap
    count N H of the two ends at the path's number of draws, the condition of Theorem 13 at level delta, and
    path against direct resistance for K = 2,...,7 unit Gaussians with spacing 2."""
    LK = (K - 1) * np.log(5) + np.log(4 / delta)
    draws_path = beta15 * R15 / sd ** 2
    rows = []
    for k in range(2, 8):
        mu = 2.0 * np.arange(k)
        x = np.linspace(-14, mu[-1] + 14, 400001)
        P = norm.pdf(x[None, :], mu[:, None], 1.0)
        m = P.mean(0)
        h = np.array([[integrate.trapezoid(P[i] * P[j] / m, x) / k ** 2 if i != j else 0.0 for j in range(k)]
                      for i in range(k)])
        direct = 1 / integrate.trapezoid(0.5 * P[0] * P[-1] / (P[0] + P[-1]), x)
        rows.append({"K": k, "d": float(mu[-1]), "path": resistance(np.diag(h.sum(1)) - h, 0, k - 1),
                     "direct": float(direct)})
    return {"edge_end": float(1 / H[0, 1]), "edge_mid": float(1 / H[1, 2]), "edge_skip": float(1 / H[0, 2]),
            "edge_far": float(1 / H[0, 3]), "direct": float(1 / H2), "draws_path": float(draws_path),
            "draws_direct": float((1 / H2 - 4) / sd ** 2), "count_direct": float(draws_path * H2),
            "condition": float(200 * Rmax * LK), "path_coef": float(R15 / (K * (K - 1))), "scaling": rows}


def population_two():
    x = np.linspace(-14, 22, 200001)
    p1, p5 = norm.pdf(x, MU[0], 1.0), norm.pdf(x, MU[K - 1], 1.0)
    m = 0.5 * p1 + 0.5 * p5
    return float(integrate.trapezoid(0.25 * p1 * p5 / m, x))


if __name__ == "__main__":
    main()
