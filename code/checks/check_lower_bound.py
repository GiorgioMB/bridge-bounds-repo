#!/usr/bin/env python3
"""Self-check of the two-point construction in the proof of Theorem 14 (local minimax lower bound).

Random discrete problem: K unnormalized densities on M points, base measure nu_0 = counting
measure. For several delta, builds nu_1 = (1 + vartheta (u_kl - u_mid)) nu_0 as in the proof
and checks: the density ratio stays in [1 - rho, 1 + rho], KL(P_1 || P_0) <= log(1/(4 delta)),
the half-shift of the target is at least (1 - rho)/(2(1 + rho)) sigma_kl sqrt(log(1/(4 delta))),
and the overlap weights change by factors within ((1 - rho)/(1 + rho))^{+-2}.
"""
import numpy as np

rng = np.random.default_rng(7)
K, M = 4, 30
q = np.exp(rng.normal(size=(K, M)) * 2.5)
s = np.array([0.3, 0.2, 0.25, 0.25]); N = 4000.0; Nk = N * s


def quantities(nu):
    Z = (q * nu).sum(1)
    P = q * nu / Z[:, None]
    m = s @ P
    pi = s[:, None] * P / m
    H = np.diag(s) - (pi * m) @ pi.T
    return Z, P, H


Z0, P0, H0 = quantities(np.ones(M))
pi0 = s[:, None] * P0 / (s @ P0)
k, l = 0, K - 1
a = np.zeros(K); a[k], a[l] = 1, -1
phi = np.linalg.pinv(H0) @ a
R = a @ phi
beta = 1 - (1 / s[k] + 1 / s[l]) / R
sigma = np.sqrt(beta * R / N)
n_ov = N * beta / R
u = phi @ pi0
print(f"R_kl={R:.3f} beta_kl={beta:.4f} sigma_kl={sigma:.5f} n_ov,kl={n_ov:.2f}")
ok_all = True
for delta in [0.2, 0.05, 1e-3]:
    L = np.log(1 / (4 * delta))
    x = 0.5 * np.sqrt(L / n_ov)
    rho = x / (1 + x)                                   # rho / (1 - rho) = x
    vartheta = 2 * rho / R
    w = 1 + vartheta * (u - (phi[k] + phi[l]) / 2)
    Z1, P1, H1 = quantities(w)
    shift = np.log(Z1[k] / Z1[l]) - np.log(Z0[k] / Z0[l])
    KL = sum(Nk[j] * np.sum(P1[j] * np.log(P1[j] / P0[j])) for j in range(K))
    claimed = (1 - rho) / (2 * (1 + rho)) * sigma * np.sqrt(L)
    mask = ~np.eye(K, dtype=bool)
    ratio = (-H1)[mask] / (-H0)[mask]
    lo, hi = ((1 - rho) / (1 + rho)) ** 2, ((1 + rho) / (1 - rho)) ** 2
    checks = [1 - rho <= w.min() + 1e-12, w.max() <= 1 + rho + 1e-12, KL <= L, shift / 2 >= claimed,
              lo <= ratio.min(), ratio.max() <= hi]
    ok_all &= all(checks)
    print(f"delta={delta:g}: rho={rho:.4f}, density ratio in [{w.min():.4f}, {w.max():.4f}]; KL={KL:.4f} <= {L:.4f}; "
          f"half shift={shift / 2:.5f} >= {claimed:.5f}; edge ratios in [{ratio.min():.3f}, {ratio.max():.3f}] "
          f"within [{lo:.3f}, {hi:.3f}]; all checks pass: {all(checks)}")
print("ALL CHECKS PASS" if ok_all else "SOME CHECK FAILED")
