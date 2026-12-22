import numpy as np
rng = np.random.default_rng(1)

def overlap_quantities(P, s):
    """P: K x M matrix of probabilities p_k(theta_m) w.r.t. counting measure on M points.
    s: allocations. Returns H (Laplacian), pi (K x M responsibilities), m (mixture)."""
    m = s @ P                         # mixture
    pi = (s[:, None] * P) / m[None, :]  # responsibilities
    Mmat = (pi * m[None, :]) @ pi.T    # E_m[pi pi^T]
    Hlap = np.diag(s) - Mmat
    return Hlap, pi, m

def check_random(K=5, M=40, trials=5):
    for tr in range(trials):
        # random sparse-ish distributions so the overlap graph is connected but weak
        logits = rng.normal(size=(K, M)) * 3
        P = np.exp(logits); P /= P.sum(1, keepdims=True)
        s = rng.dirichlet(np.ones(K) * 2)
        N = 1000.0
        Nk = N * s
        Hlap, pi, m = overlap_quantities(P, s)
        Hp = np.linalg.pinv(Hlap)
        for (k, l) in [(0, K - 1), (1, 2)]:
            a = np.zeros(K); a[k] = 1; a[l] = -1
            phi = Hp @ a
            R = a @ phi
            u = phi @ pi                      # potential function on Theta
            Eu = P @ u                         # E_{p_j} u
            Varu = P @ (u ** 2) - Eu ** 2
            lhs_var = (Nk * Varu).sum()
            rhs_var = N * (R - 1 / s[k] - 1 / s[l])
            lhs_mean = Eu[k] - Eu[l]
            # MBAR asymptotic variance J^+ V J^+ with J = N*Hlap, V = sum_k N_k Cov_{p_k}(pi)
            V = np.zeros((K, K))
            for j in range(K):
                mu_j = pi @ P[j]
                V += Nk[j] * ((pi * P[j][None, :]) @ pi.T - np.outer(mu_j, mu_j))
            Jp = np.linalg.pinv(N * Hlap)
            avar = a @ Jp @ V @ Jp @ a
            # max principle
            ok_range = (phi.max() - phi[k] < 1e-9) and (phi[l] - phi.min() < 1e-9)
            # E_{p_j}u = phi_j - a_j/s_j
            okmean = np.allclose(Eu, phi - a / s)
            print(f"trial {tr} pair {(k,l)}: R={R:.4f} sum N Var u={lhs_var:.6f} N(R-1/sk-1/sl)={rhs_var:.6f} "
                  f"Ek-El={lhs_mean:.6f} R-1/sk-1/sl={R-1/s[k]-1/s[l]:.6f} avar*N={avar*N:.6f} "
                  f"maxprinciple={ok_range} meanformula={okmean}")

check_random()
