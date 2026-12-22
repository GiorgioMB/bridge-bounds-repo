#!/usr/bin/env python3
"""Self-check of the Markov-chain lemmas changed in the 2026-11-29 revision.

(1) Lemma F.3(i), self-contained proof: for |r| <= gamma/8 the eigenvalue lambda(r) of
    K(r) = e^{r y/2} P e^{r y/2} near one satisfies |lambda(r) - 1| <= 2|r|^2 (sigma_y^2 + V_y);
    its Taylor coefficients satisfy c_1 = 0, c_2 = sigma_y^2/2 and |c_k| <= 2 (8/gamma)^{k-2}(sigma_y^2 + V_y);
    and |lambda(i w) - 1 + sigma_y^2 w^2/2| <= 32 (sigma_y^2 + V_y)|w|^3/gamma for |w| <= gamma/16.
(2) Lemma F.5: sigma_W'(t) <= zeta_P sigma_W(t), zeta_P = (c_+/c_-)^{1/2}.
(3) Remark on Theorem 13: E||grad Psi(c*)||^2_{H^+} / N = tr(H^+ (M - M D^{-1} M)) grows linearly in K.
Random reversible chains (Metropolis, and shifted ones with negative eigenvalues); finite state spaces."""
import numpy as np

rng = np.random.default_rng(11)


def metropolis(n):
    p = rng.dirichlet(2.0 * np.ones(n))
    Q = rng.random((n, n)); Q = (Q + Q.T) / 2; np.fill_diagonal(Q, 0); Q /= Q.sum(1).max()
    P = np.minimum(Q, Q * (p[None, :] / p[:, None]))
    np.fill_diagonal(P, 1 - P.sum(1))
    return p, P


def spectrum(p, P):
    d = np.sqrt(p)
    A = (d[:, None] * P) / d[None, :]
    ev = np.sort(np.linalg.eigvalsh((A + A.T) / 2))
    return 1 - ev[-2], 1 + ev[0]          # gamma (right gap), gamma_- (spec of P on L2_0 in [-1+gamma_-, 1-gamma])


def sigma2(p, P, y):
    yc = y - p @ y
    n = len(p)
    F = np.linalg.inv(np.eye(n) - P + np.outer(np.ones(n), p))   # (Id - P + Pi)^{-1}
    return float(p @ (yc * ((2 * F - np.eye(n)) @ yc))), float(p @ yc ** 2), yc


def lam(P, yc, r):
    e = np.exp(r * yc / 2)
    ev = np.linalg.eigvals(e[:, None] * P * e[None, :])
    return ev[np.argmin(np.abs(ev - 1))]


ok = True
worst = {"disk": 0.0, "c2": 0.0, "ck": 0.0, "chf": 0.0, "zeta": 0.0}
for trial in range(60):
    n = int(rng.integers(3, 9))
    p, P = metropolis(n)
    if trial % 2:                                                # shift down: negative eigenvalues
        a = 0.9 * P.diagonal().min()
        P = (P - a * np.eye(n)) / (1 - a)
    gam, gam_m = spectrum(p, P)
    y = rng.random(n) ** int(rng.integers(1, 4))
    s2, V, yc = sigma2(p, P, y)
    r0 = gam / 8
    rs = r0 * np.exp(2j * np.pi * np.arange(128) / 128)
    vals = np.array([lam(P, yc, r) for r in rs])
    worst["disk"] = max(worst["disk"], np.max(np.abs(vals - 1) / (2 * np.abs(rs) ** 2 * (s2 + V))))
    rho = 0.9 * r0
    rs2 = rho * np.exp(2j * np.pi * np.arange(256) / 256)
    v2 = np.array([lam(P, yc, r) for r in rs2])
    coef = [np.mean(v2 * rs2 ** (-k)) for k in range(12)]
    worst["c2"] = max(worst["c2"], abs(coef[2] - s2 / 2) / (s2 / 2), abs(coef[1]) / (s2 + V) * r0)
    for k in range(3, 12):
        worst["ck"] = max(worst["ck"], abs(coef[k]) / (2 * (8 / gam) ** (k - 2) * (s2 + V)))
    for w in np.linspace(-gam / 16, gam / 16, 41):
        if w != 0:
            worst["chf"] = max(worst["chf"], abs(lam(P, yc, 1j * w) - 1 + s2 * w * w / 2) / (32 * (s2 + V) * abs(w) ** 3 / gam))
    # Lemma F.5: zeta_W <= zeta_P for a two-distribution problem on the same finite space
    g = rng.dirichlet(np.ones(n)); s1 = rng.uniform(0.2, 0.8); N1, N2 = 100 * s1, 100 * (1 - s1)
    cplus, cminus = (2 - gam) / gam, gam_m / (2 - gam_m)
    zP = np.sqrt(cplus / cminus)
    for t in np.linspace(-0.25, 0.25, 11):
        pit = (1 - s1) * g / (s1 * p * np.exp(-t) + (1 - s1) * g)
        dpi = pit * (1 - pit)
        sW = N2 * (g @ pit ** 2 - (g @ pit) ** 2) + N1 * sigma2(p, P, pit)[0]
        sWp = N2 * (g @ dpi ** 2 - (g @ dpi) ** 2) + N1 * sigma2(p, P, dpi)[0]
        worst["zeta"] = max(worst["zeta"], np.sqrt(sWp / sW) / zP)
for k, v in worst.items():
    print(f"max ratio to the bound, {k}: {v:.3f}")
ok = worst["disk"] <= 1 and worst["ck"] <= 1 and worst["chf"] <= 1 and worst["zeta"] <= 1 and worst["c2"] < 1e-6
# (3) gradient dimension for Gaussian paths with spacing 2 and equal fractions
for K in (5, 10, 20):
    x = np.linspace(-10, 2.0 * (K - 1) + 10, 200001); dx = x[1] - x[0]
    P_ = np.exp(-0.5 * (x[None, :] - 2.0 * np.arange(K)[:, None]) ** 2) / np.sqrt(2 * np.pi)
    s = np.full(K, 1 / K); m = s @ P_
    pi = np.where(m > 0, s[:, None] * P_ / np.where(m > 0, m, 1), 0.0)
    M = (pi * m * dx) @ pi.T                                    # E_m[pi pi^T]
    Hl = np.diag(s) - M                                         # overlap Laplacian
    Vn = M - M @ np.diag(1 / s) @ M                             # score covariance per draw
    print(f"K={K}: E||grad Psi||^2_(H^+)/N = tr(H^+ V)/N = {np.trace(np.linalg.pinv(Hl) @ Vn):.2f}  (K-1 = {K-1})")
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
