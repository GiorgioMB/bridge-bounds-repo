import numpy as np
from scipy.optimize import brentq
C1 = 400.0
s = np.sqrt(1/C1)                       # rho_N = sqrt(R_max L_K/(2N)) <= s under N >= 200 R_max L_K
epsJ = np.sqrt(1.5) * s                 # epsilon_J <= sqrt(1.5) rho_N
w = 2*np.sqrt(2)*(1 + (2/3)*s)/np.sqrt(1-epsJ)       # w <= coef * sqrt(L_K)
Rbar = 2/(1-epsJ)                       # Rbar <= R_max/((1-epsJ)N) = coef * rho_N^2 / L_K
xi_coef = w*np.sqrt(Rbar)               # xi <= xi_coef * sqrt(L_K/(N lambda))
xi = xi_coef*s
f = lambda y: (y-1+np.exp(-y))/y        # y psi(y)
ymax = brentq(lambda y: f(y)-0.25, 0.1, 2.0)
psi = lambda r: (r-1+np.exp(-r))/r**2
fac = 1/psi(ymax)                       # ||x||_J <= fac * w   (valid whenever xi<=1/4)
print(f"epsJ<={epsJ:.5f}  w<={w:.5f} sqrtL  xi<={xi_coef:.5f} rho_N = {xi:.5f} (<=1/4: {xi<=0.25})")
print(f"y_max={ymax:.5f}  1/psi(y_max)={fac:.5f}")
fac_r = np.ceil(fac*1000)/1000
xJ = fac_r*w                            # ||x||_J <= xJ sqrt(L)
C2 = xJ/np.sqrt(1-epsJ)
print(f"(a) constant C2 = {C2:.4f}")
xNH = xJ/np.sqrt(1-epsJ)                # ||x||_{N H} <= xNH sqrt(L)
o_coef = fac_r*xi_coef                  # osc <= o_coef sqrt(L/(N lambda))
o_max = fac_r*xi
gam = epsJ/s + 0.5*o_coef*np.exp(o_max)*(1+epsJ)  # ||Id-Gamma|| <= gam * sqrt(L/(N lambda))
C3 = gam*xNH
print(f"osc<={o_coef:.4f} rho_N, <= {o_max:.4f};  ||Id-Gamma||<= {gam:.4f} rho_N;  C3 = {C3:.4f}; remainder constant C3/sqrt(2) = {C3/np.sqrt(2):.4f} (stated: 59)")
print("kappa(1/2)/(1/4) =", (1-np.exp(-0.5))**2/(2*np.cosh(0.25)**2+2/3*(1-np.exp(-0.5)))/0.25)
