#!/usr/bin/env python3
"""Self-check of Lemma 12(e) and Corollary 15(c).

(e) O_kl = E_{p_k} pi*_l is a stochastic matrix, reversible with respect to s, with
    Hlap = diag(s)(I - O); and R_kl = E_k T_l + E_l T_k is the commute time of the chain with transition O.
(c) (s_i + s_j) H2_ij / (1 + eps_ij) <= H_ij <= (s_i + s_j) H2_ij for every pair, BC_ij^2 <= I2_ij <= BC_ij,
    and, for the path with equal fractions, 2K/(1+omega) sum 1/I2 <= R_1K <= 2(1+max eps) K sum 1/I2.
Random discrete problems (unequal fractions) and the five unit Gaussians (equal fractions)."""
import numpy as np


def quantities(P, s, w):
    m = s @ P
    pi = s[:, None] * P / m
    M = (pi * m * w) @ pi.T                       # E_m[pi pi^T]
    H = M.copy(); np.fill_diagonal(H, 0.0)
    return H, np.diag(H.sum(1)) - H, M / s[:, None]


def hitting_times(O, l):
    K = O.shape[0]; idx = [j for j in range(K) if j != l]
    h = np.zeros(K); h[idx] = np.linalg.solve(np.eye(K - 1) - O[np.ix_(idx, idx)], np.ones(K - 1))
    return h


def pair_terms(P, s, w, i, j):
    K = P.shape[0]
    mij = s[i] * P[i] + s[j] * P[j]
    base = np.sum(P[i] * P[j] / mij * w)
    intr = sum(s[l] * np.sum(P[i] * P[j] * P[l] / mij ** 2 * w) for l in range(K) if l not in (i, j))
    BC = np.sum(np.sqrt(P[i] * P[j]) * w)
    I2 = np.sum(2 * P[i] * P[j] / (P[i] + P[j]) * w)
    return s[i] * s[j] * base, intr / base, BC, I2


def check(P, s, w, label, path=False):
    K = P.shape[0]
    H, Lap, O = quantities(P, s, w)
    ok = (np.allclose(O.sum(1), 1) and np.allclose(s[:, None] * O, (s[:, None] * O).T)
          and np.allclose(Lap, np.diag(s) @ (np.eye(K) - O)))
    Lp = np.linalg.pinv(Lap); worst = 0.0
    for k in range(K):
        for l in range(k + 1, K):
            a = np.zeros(K); a[k], a[l] = 1, -1
            R = a @ Lp @ a
            worst = max(worst, abs(R - hitting_times(O, l)[k] - hitting_times(O, k)[l]) / R)
    ok = ok and worst < 1e-8
    edges = True
    for i in range(K):
        for j in range(K):
            if i != j:
                up, eps, BC, I2 = pair_terms(P, s, w, i, j)
                edges &= (up / (1 + eps) <= H[i, j] * (1 + 1e-9)) and (H[i, j] <= up * (1 + 1e-9))
                edges &= (BC ** 2 <= I2 + 1e-12) and (I2 <= BC + 1e-12)
    msg = f"{label}: overlap chain checks {ok} (max relative |R - commute time| = {worst:.1e}); edge bounds {edges}"
    if path:
        terms = [pair_terms(P, s, w, i, i + 1) for i in range(K - 1)]
        I2 = np.array([t[3] for t in terms]); eps = max(t[1] for t in terms)
        Rp = np.concatenate([[0.0], np.cumsum(1.0 / H[np.arange(K - 1), np.arange(1, K)])])
        Omega = sum(H[a, b] * (Rp[b] - Rp[a]) ** 2 for a in range(K) for b in range(a + 2, K))
        omega = Omega / Rp[-1]
        lo, hi = 2 * K / (1 + omega) * np.sum(1 / I2), 2 * (1 + eps) * K * np.sum(1 / I2)
        a = np.zeros(K); a[0], a[-1] = 1, -1
        R1K = a @ Lp @ a
        msg += f"; path: Omega/R_path={omega:.3f}, max iota={eps:.3f}, {lo:.2f} <= R_1K={R1K:.2f} <= {hi:.2f}: {lo <= R1K <= hi}"
        ok = ok and (lo <= R1K <= hi)
    print(msg)
    return ok and edges


rng = np.random.default_rng(5)
ok = True
for t in range(5):
    K, M = 5, 40
    P = np.exp(rng.normal(size=(K, M)) * 2.0); P /= P.sum(1, keepdims=True)
    s = rng.dirichlet(2 * np.ones(K))
    ok &= check(P, s, np.ones(M), f"random problem {t}")
x = np.linspace(-14, 22, 200001); dx = x[1] - x[0]
P = np.exp(-0.5 * (x[None, :] - 2.0 * np.arange(5)[:, None]) ** 2) / np.sqrt(2 * np.pi)
ok &= check(P, np.full(5, 0.2), np.full(x.size, dx), "five unit Gaussians, means 0,2,...,8", path=True)
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
