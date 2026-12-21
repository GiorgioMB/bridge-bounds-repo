/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib

/-!
# Lemma F.2: a Bennett-type inequality for reversible chains

On a finite state space `Θ`, let `P` be a transition matrix that is reversible with respect to
`p` and satisfies `sup spec(P|_{L²₀(p)}) ≤ 1 - γ` (`GapChain`). Let `E_p u = 0` and `u ≤ M` with
`M > 0`. The first bound of Lemma F.2 (`lemma_F2`) states that, for `r ≥ 0` with
`(1 - γ) e^{rM} < 1`, the stationary chain `X₀, …, X_k` satisfies
`E_p exp(r ∑_j u(X_j)) ≤ exp((k + 1) γ Var_p(u) E 𝗁_M(r L_γ))`, where
`γ Var_p(u) E 𝗁_M(r L_γ) = (Var_p(u)/M²)(γ² e^{rM}/(1 - (1-γ) e^{rM}) - γ - rM)`
(`bennettRate`). The paper states the bound with `log` on the left; the two forms are equivalent.

The condition `(1 - γ) e^{rM} < 1` is the paper's `r < log{1/(1-γ)}/M`; for `γ = 1` it holds for
every `r`, as in the paper.

## Proof

* `mgf_eq_ip` (the Markov property): `E_p exp(r ∑_j u(X_j)) = ⟨𝖬1, (𝖬P𝖬)^k 𝖬1⟩`, where `𝖬` is
  multiplication by `e^{ru/2}`;
* `quad_P_le` (the comparison with the lazy chain): `⟨w, P w⟩ ≤ (1 - γ)‖w‖² + γ (E_p w)²`;
* `ip_opT_le_z` (Cauchy–Schwarz with the weight `z₀ - (1-γ) e^{ru}`): `⟨h, 𝖬P𝖬 h⟩ ≤ z₀ ‖h‖²`
  whenever `γ E_p[e^{ru}/(z₀ - (1-γ) e^{ru})] ≤ 1`;
* `abs_ip_opT_le` (positivity of the kernel) and `sq_opT_le` (polarization):
  `‖𝖬P𝖬 h‖ ≤ z₀ ‖h‖`;
* `key_ineq`: the weight condition holds for `z₀ = 1 + γ Var_p(u) E 𝗁_M(r L_γ)`;
* `mean_exp_le` (Bennett's lemma): `E_p e^{xu} ≤ 1 + Var_p(u) 𝗁_M(x)` for `x ≥ 0`.

## Status

The first bound of Lemma F.2 is proved; nothing in this file uses `sorry`. Bennett's lemma rests
on `exp_le_bennett`, from the exponential series. The key inequality expands each term in a
geometric series of exponentials, applies Bennett's bound term by term (`geom_bennett`), and
replaces the stochastic ordering of geometric laws by the closed-form inequality `geomA_anti`.
The second bound of Lemma F.2, through `b(γ)`, is not yet formalized.
-/

@[expose] public section

namespace BridgeBounds

open Finset

/-- The hypotheses of Lemma F.2 on a finite state space: `P` is reversible with respect to `p`
and `sup spec(P|_{L²₀(p)}) ≤ 1 - γ`. -/
structure GapChain (Θ : Type*) [Fintype Θ] where
  /-- The stationary law. -/
  p : Θ → ℝ
  /-- The transition matrix. -/
  P : Θ → Θ → ℝ
  /-- The spectral gap. -/
  γ : ℝ
  p_pos : ∀ θ, 0 < p θ
  p_sum : ∑ θ, p θ = 1
  P_nonneg : ∀ θ θ', 0 ≤ P θ θ'
  P_row : ∀ θ, ∑ θ', P θ θ' = 1
  reversible : ∀ θ θ', p θ * P θ θ' = p θ' * P θ' θ
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  gap_upper : ∀ v : Θ → ℝ, ∑ θ, p θ * v θ = 0 →
    ∑ θ, p θ * v θ * ∑ θ', P θ θ' * v θ' ≤ (1 - γ) * ∑ θ, p θ * v θ ^ 2

/-- `e^{r u/2}`, that is, multiplication by `e^{ru/2}` applied to `1`. -/
noncomputable def twr {Θ : Type*} (u : Θ → ℝ) (r : ℝ) (θ : Θ) : ℝ := Real.exp (r * u θ / 2)

/-- `𝗁_M(x) = (e^{xM} - 1 - xM)/M²`. -/
noncomputable def hBen (M x : ℝ) : ℝ := (Real.exp (x * M) - 1 - x * M) / M ^ 2

/-- `(V/M²)(γ² e^{rM}/(1 - (1-γ) e^{rM}) - γ - rM)`, which is `γ V E 𝗁_M(r L_γ)` for `L_γ`
geometric on `{1, 2, …}` with success probability `γ`. -/
noncomputable def bennettRate (γ M r V : ℝ) : ℝ :=
  V / M ^ 2 * (γ ^ 2 * Real.exp (r * M) / (1 - (1 - γ) * Real.exp (r * M)) - γ - r * M)

lemma twr_pos {Θ : Type*} (u : Θ → ℝ) (r : ℝ) (θ : Θ) : 0 < twr u r θ := Real.exp_pos _

lemma twr_sq {Θ : Type*} (u : Θ → ℝ) (r : ℝ) (θ : Θ) :
    twr u r θ ^ 2 = Real.exp (r * u θ) := by
  rw [twr, sq, ← Real.exp_add]; congr 1; ring

/-- Weighted Cauchy–Schwarz: `(∑ q a b)² ≤ (∑ q a²/A)(∑ q A b²)` for `q ≥ 0` and `A > 0`. -/
lemma weighted_cs {ι : Type*} (s : Finset ι) (q a b A : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hA : ∀ i, 0 < A i) :
    (∑ i ∈ s, q i * a i * b i) ^ 2 ≤
      (∑ i ∈ s, q i * a i ^ 2 / A i) * ∑ i ∈ s, q i * A i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (q i / A i) * a i)
    (fun i => Real.sqrt (q i * A i) * b i)
  have e1 : ∀ i, Real.sqrt (q i / A i) * a i * (Real.sqrt (q i * A i) * b i) =
      q i * a i * b i := fun i => by
    have hqa : q i / A i * (q i * A i) = q i ^ 2 := by
      rw [mul_comm (q i) (A i), ← mul_assoc, div_mul_cancel₀ _ (hA i).ne', sq]
    rw [show Real.sqrt (q i / A i) * a i * (Real.sqrt (q i * A i) * b i) =
        Real.sqrt (q i / A i) * Real.sqrt (q i * A i) * a i * b i by ring,
      ← Real.sqrt_mul (div_nonneg (hq i) (hA i).le), hqa, Real.sqrt_sq (hq i)]
  have e2 : ∀ i, (Real.sqrt (q i / A i) * a i) ^ 2 = q i * a i ^ 2 / A i := fun i => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hq i) (hA i).le)]; ring
  have e3 : ∀ i, (Real.sqrt (q i * A i) * b i) ^ 2 = q i * A i * b i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i) (hA i).le)]
  simp only [e1, e2, e3] at h
  exact h

/-- `V 𝗁_M(r) ≤ γ V E 𝗁_M(r L_γ)`: the difference of the two brackets is
`(1 - γ)(e^{rM} - 1)² / (1 - (1-γ) e^{rM})`. -/
lemma hBen_le_rate {γ M r V : ℝ} (hγ1 : γ ≤ 1) (hV : 0 ≤ V)
    (hrange : (1 - γ) * Real.exp (r * M) < 1) :
    V * hBen M r ≤ bennettRate γ M r V := by
  unfold hBen bennettRate
  have hD : 0 < 1 - (1 - γ) * Real.exp (r * M) := by linarith
  have hkey : Real.exp (r * M) - (1 - γ) ≤
      γ ^ 2 * Real.exp (r * M) / (1 - (1 - γ) * Real.exp (r * M)) := by
    rw [le_div_iff₀ hD]
    nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sq_nonneg (Real.exp (r * M) - 1))]
  have hkey' : Real.exp (r * M) - 1 - r * M ≤
      γ ^ 2 * Real.exp (r * M) / (1 - (1 - γ) * Real.exp (r * M)) - γ - r * M := by linarith
  calc V * ((Real.exp (r * M) - 1 - r * M) / M ^ 2)
      = V / M ^ 2 * (Real.exp (r * M) - 1 - r * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey' (div_nonneg hV (sq_nonneg M))

lemma hBen_nonneg (M x : ℝ) : 0 ≤ hBen M x :=
  div_nonneg (by linarith [Real.add_one_le_exp (x * M)]) (sq_nonneg M)

/-! ### Bennett's bound for one exponential -/

/-- `e^y ≤ 1 + y + y²/2` for `y ≤ 0`: with `s = -y`, `e^s ≥ 1 + s + s²/2` and
`(1 - s + s²/2)(1 + s + s²/2) = 1 + s⁴/4 ≥ 1`. -/
lemma exp_le_quadratic_of_nonpos {y : ℝ} (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have hs : 0 ≤ -y := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg hs
  have hA : 0 < 1 + y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y + 1)]
  have hprod : 1 ≤ (1 + y + y ^ 2 / 2) * Real.exp (-y) := by
    nlinarith [mul_le_mul_of_nonneg_left hq hA.le, pow_nonneg (sq_nonneg y) 2]
  have hexp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

/-- `e^{tY} - 1 - tY ≤ t² (e^Y - 1 - Y)` for `0 ≤ t ≤ 1` and `Y ≥ 0`, term by term on the
exponential series. -/
lemma exp_sub_le_sq_mul {t Y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hY : 0 ≤ Y) :
    Real.exp (t * Y) - 1 - t * Y ≤ t ^ 2 * (Real.exp Y - 1 - Y) := by
  have hser : ∀ x : ℝ, HasSum (fun n : ℕ => ((Nat.factorial n : ℝ))⁻¹ * x ^ n) (Real.exp x) := by
    intro x
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
    rw [← congrFun Real.exp_eq_exp_ℝ x] at h
    simpa only [smul_eq_mul] using h
  have hshift : ∀ x : ℝ, HasSum (fun n : ℕ => ((Nat.factorial (n + 2) : ℝ))⁻¹ * x ^ (n + 2))
      (Real.exp x - 1 - x) := by
    intro x
    have h := (hasSum_nat_add_iff' 2).2 (hser x)
    have e : Real.exp x - ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ))⁻¹ * x ^ i =
        Real.exp x - 1 - x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one]
      ring
    rw [e] at h
    exact h
  refine hasSum_le (fun n => ?_) (hshift (t * Y)) ((hshift Y).mul_left (t ^ 2))
  have hf : 0 ≤ ((Nat.factorial (n + 2) : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have htn : t ^ (n + 2) ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by omega)
  have hYn : 0 ≤ Y ^ (n + 2) := pow_nonneg hY _
  calc ((Nat.factorial (n + 2) : ℝ))⁻¹ * (t * Y) ^ (n + 2)
      = ((Nat.factorial (n + 2) : ℝ))⁻¹ * (t ^ (n + 2) * Y ^ (n + 2)) := by rw [mul_pow]
    _ ≤ ((Nat.factorial (n + 2) : ℝ))⁻¹ * (t ^ 2 * Y ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htn hYn) hf
    _ = t ^ 2 * (((Nat.factorial (n + 2) : ℝ))⁻¹ * Y ^ (n + 2)) := by ring

/-- `e^{xt} - 1 - xt ≤ t² 𝗁_M(x)` for `x > 0` and `t ≤ M`. -/
lemma exp_sub_le_hBen {t M x : ℝ} (hM : 0 < M) (hx : 0 < x) (ht : t ≤ M) :
    Real.exp (x * t) - 1 - x * t ≤ t ^ 2 * hBen M x := by
  have hY : 0 < x * M := mul_pos hx hM
  have hM2 : 0 < M ^ 2 := pow_pos hM 2
  unfold hBen
  rcases le_or_gt t 0 with ht0 | ht0
  · have h := exp_le_quadratic_of_nonpos (by nlinarith : x * t ≤ 0)
    have hq := Real.quadratic_le_exp_of_nonneg hY.le
    have hK : x ^ 2 / 2 ≤ (Real.exp (x * M) - 1 - x * M) / M ^ 2 := by
      rw [le_div_iff₀ hM2]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg t)]
  · have hs0 : 0 ≤ t / M := div_nonneg ht0.le hM.le
    have hs1 : t / M ≤ 1 := (div_le_one hM).2 ht
    have h := exp_sub_le_sq_mul hs0 hs1 hY.le
    have e1 : t / M * (x * M) = x * t := by
      rw [mul_comm x M, ← mul_assoc, div_mul_cancel₀ t hM.ne', mul_comm]
    rw [e1] at h
    calc Real.exp (x * t) - 1 - x * t ≤ (t / M) ^ 2 * (Real.exp (x * M) - 1 - x * M) := h
      _ = t ^ 2 * ((Real.exp (x * M) - 1 - x * M) / M ^ 2) := by rw [div_pow]; ring

/-- Bennett's pointwise bound: `e^{xt} ≤ 1 + xt + t² 𝗁_M(x)` for `x ≥ 0` and `t ≤ M`. -/
lemma exp_le_bennett {t M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) (ht : t ≤ M) :
    Real.exp (x * t) ≤ 1 + x * t + t ^ 2 * hBen M x := by
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · rw [← hx0]; simp [hBen]
  · have h := exp_sub_le_hBen hM hx0 ht
    linarith

/-! ### The geometric series -/

/-- The stochastic ordering of geometric laws, in closed form: for `γ ≤ q ≤ 1`, the function
`A(q) = q e^s/(1 - (1-q) e^s) - 1 - s/q = E[e^{s L_q}] - 1 - s E[L_q]` satisfies `A(q) ≤ A(γ)`.
Clearing denominators, this is `s D_γ D_q ≤ γ q e^s (e^s - 1)` with `D_q = 1 - (1-q) e^s`, which
follows from `s ≤ e^s - 1` and `e^s (1-γ)(1-q) < 1`. -/
lemma geomA_anti {γ q s : ℝ} (hγ0 : 0 < γ) (hγq : γ ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hrange : (1 - γ) * Real.exp s < 1) :
    q * Real.exp s / (1 - (1 - q) * Real.exp s) - 1 - s / q ≤
      γ * Real.exp s / (1 - (1 - γ) * Real.exp s) - 1 - s / γ := by
  have hE := Real.exp_pos s
  have hδ : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hq0 : 0 < q := lt_of_lt_of_le hγ0 hγq
  have hDγ : 0 < 1 - (1 - γ) * Real.exp s := by linarith
  have hDq : 0 < 1 - (1 - q) * Real.exp s := by
    have : (1 - q) * Real.exp s ≤ (1 - γ) * Real.exp s :=
      mul_le_mul_of_nonneg_right (by linarith) hE.le
    linarith
  have hA0 : 0 ≤ (1 - γ) * Real.exp s := mul_nonneg (by linarith) hE.le
  have haux : (1 - γ) * Real.exp s * (1 - q) ≤ (1 - γ) * Real.exp s :=
    mul_le_of_le_one_right hA0 (by linarith)
  have h1 : (1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s) ≤ γ * q * Real.exp s := by
    nlinarith [mul_nonneg (by linarith [Real.one_le_exp hs] : (0 : ℝ) ≤ Real.exp s - 1)
      (by linarith : (0 : ℝ) ≤ 1 - (1 - γ) * Real.exp s * (1 - q))]
  have hprod : s * ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) ≤
      Real.exp s * (Real.exp s - 1) * (γ * q) := by
    calc s * ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s))
        ≤ (Real.exp s - 1) * ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) :=
          mul_le_mul_of_nonneg_right hδ (mul_pos hDγ hDq).le
      _ ≤ (Real.exp s - 1) * (γ * q * Real.exp s) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [Real.one_le_exp hs])
      _ = Real.exp s * (Real.exp s - 1) * (γ * q) := by ring
  have e1 : γ * Real.exp s / (1 - (1 - γ) * Real.exp s) -
      q * Real.exp s / (1 - (1 - q) * Real.exp s) =
      Real.exp s * (q - γ) * (Real.exp s - 1) /
        ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) := by
    rw [div_sub_div _ _ hDγ.ne' hDq.ne']
    congr 1
    ring
  have e2 : s / γ - s / q = s * (q - γ) / (γ * q) := by
    rw [div_sub_div _ _ hγ0.ne' hq0.ne']
    congr 1
    ring
  have hcomp : s / (γ * q) ≤ Real.exp s * (Real.exp s - 1) /
      ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) := by
    rw [le_div_iff₀ (mul_pos hDγ hDq), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hγ0 hq0)]
    linarith
  have hdiff : 0 ≤ (γ * Real.exp s / (1 - (1 - γ) * Real.exp s) -
      q * Real.exp s / (1 - (1 - q) * Real.exp s)) - (s / γ - s / q) := by
    rw [e1, e2]
    have e3 : Real.exp s * (q - γ) * (Real.exp s - 1) /
        ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) - s * (q - γ) / (γ * q) =
        (q - γ) * (Real.exp s * (Real.exp s - 1) /
          ((1 - (1 - γ) * Real.exp s) * (1 - (1 - q) * Real.exp s)) - s / (γ * q)) := by ring
    rw [e3]
    exact mul_nonneg (by linarith) (sub_nonneg.2 hcomp)
  linarith

/-- Bennett's bound summed along the geometric series: with `ρ = (1 - γ) x₀`, for `y ≤ M`,
`γ x₀ e^{ry}/(1 - ρ e^{ry}) = ∑_n γ x₀ ρⁿ e^{r(n+1)y}` is at most
`γ x₀ ((1-ρ)⁻¹ + r y (1-ρ)⁻² + (y²/M²)(e^{rM}/(1 - ρ e^{rM}) - (1-ρ)⁻¹ - rM (1-ρ)⁻²))`. -/
lemma geom_bennett {γ x₀ r M y : ℝ} (hγ1 : γ ≤ 1) (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1)
    (hM : 0 < M) (hr : 0 ≤ r) (hy : y ≤ M) (hrange : (1 - γ) * Real.exp (r * M) < 1)
    (hγx : 0 ≤ γ * x₀) :
    γ * x₀ * Real.exp (r * y) / (1 - (1 - γ) * x₀ * Real.exp (r * y)) ≤
      γ * x₀ * ((1 - (1 - γ) * x₀)⁻¹ + r * y * ((1 - (1 - γ) * x₀)⁻¹) ^ 2 +
        y ^ 2 / M ^ 2 * (Real.exp (r * M) * (1 - (1 - γ) * x₀ * Real.exp (r * M))⁻¹ -
          (1 - (1 - γ) * x₀)⁻¹ - r * M * ((1 - (1 - γ) * x₀)⁻¹) ^ 2)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - γ) * x₀ := ⟨_, rfl⟩
  rw [← hρ]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg (by linarith) hx0.le
  have hρ1 : ρ ≤ 1 - γ := by rw [hρ]; exact mul_le_of_le_one_right (by linarith) hx1
  have hE0 := Real.exp_pos (r * M)
  have hρE : ρ * Real.exp (r * M) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ1 hE0.le) hrange
  have hρlt : ρ < 1 := by
    have : ρ ≤ ρ * Real.exp (r * M) :=
      le_mul_of_one_le_right hρ0 (Real.one_le_exp (mul_nonneg hr hM.le))
    linarith
  have hEy : Real.exp (r * y) ≤ Real.exp (r * M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy hr)
  have hρEy0 : 0 ≤ ρ * Real.exp (r * y) := mul_nonneg hρ0 (Real.exp_pos _).le
  have hρEy : ρ * Real.exp (r * y) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hEy hρ0) hρE
  have hq : 0 < 1 - ρ := by linarith
  have hf := (hasSum_geometric_of_lt_one hρEy0 hρEy).mul_left (γ * x₀ * Real.exp (r * y))
  have hP0 : HasSum (fun n : ℕ => ρ ^ n) (1 - ρ)⁻¹ := hasSum_geometric_of_lt_one hρ0 hρlt
  have hP1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρlt)).add hP0
  have hPE := (hasSum_geometric_of_lt_one (mul_nonneg hρ0 hE0.le) hρE).mul_left (Real.exp (r * M))
  have hg := (hP0.mul_left (γ * x₀)).add ((hP1.mul_left (γ * x₀ * r * y)).add
    ((hPE.sub (hP0.add (hP1.mul_left (r * M)))).mul_left (γ * x₀ * y ^ 2 / M ^ 2)))
  have hval : ρ / (1 - ρ) ^ 2 + (1 - ρ)⁻¹ = ((1 - ρ)⁻¹) ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination (-(1 - ρ)⁻¹) * mul_inv_cancel₀ hq.ne'
  rw [div_eq_mul_inv]
  refine (hasSum_le (fun n => ?_) hf hg).trans (le_of_eq ?_)
  · beta_reduce
    have h := mul_le_mul_of_nonneg_left
      (exp_le_bennett hM (mul_nonneg hr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)) hy)
      (mul_nonneg hγx (pow_nonneg hρ0 n))
    have hpow : Real.exp (r * ((n : ℝ) + 1) * M) = Real.exp (r * M) ^ (n + 1) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have heq : γ * x₀ * Real.exp (r * y) * (ρ * Real.exp (r * y)) ^ n =
        γ * x₀ * ρ ^ n * Real.exp (r * ((n : ℝ) + 1) * y) := by
      rw [mul_pow, ← Real.exp_natCast_mul,
        show r * ((n : ℝ) + 1) * y = (n : ℝ) * (r * y) + r * y by ring, Real.exp_add]
      ring
    unfold hBen at h
    rw [hpow] at h
    rw [heq]
    refine h.trans (le_of_eq ?_)
    ring
  · linear_combination (γ * x₀ * r * y - γ * x₀ * y ^ 2 / M ^ 2 * (r * M)) * hval

namespace GapChain

variable {Θ : Type*} [Fintype Θ] (c : GapChain Θ)

/-- The weight `P(x₀, x₁) ⋯ P(x_{k-1}, x_k)` of a path. -/
def pathWeight : (k : ℕ) → (Fin (k + 1) → Θ) → ℝ
  | 0, _ => 1
  | k + 1, x => c.P (x 0) (x 1) * pathWeight k (Fin.tail x)

/-- `E_p exp(r ∑_{j ≤ k} u(X_j))` for the stationary chain `X₀, …, X_k`. -/
noncomputable def mgf (u : Θ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin (k + 1) → Θ, c.p (x 0) * c.pathWeight k x * Real.exp (r * ∑ j, u (x j))

/-- `E_p v`. -/
def mean (v : Θ → ℝ) : ℝ := ∑ θ, c.p θ * v θ

/-- `Var_p(u) = E_p u² - (E_p u)²`. -/
def var (u : Θ → ℝ) : ℝ := ∑ θ, c.p θ * u θ ^ 2 - c.mean u ^ 2

/-- `⟨v, w⟩_p = E_p[v w]`. -/
def ip (v w : Θ → ℝ) : ℝ := ∑ θ, c.p θ * v θ * w θ

/-- `𝖬 P 𝖬`, with `𝖬` multiplication by `e^{ru/2}`. -/
noncomputable def opT (u : Θ → ℝ) (r : ℝ) (w : Θ → ℝ) : Θ → ℝ :=
  fun θ => twr u r θ * ∑ θ', c.P θ θ' * (twr u r θ' * w θ')

/-- `G_k(θ) = e^{r u(θ)} E[exp(r ∑_{1 ≤ j ≤ k} u(X_j)) | X₀ = θ]`. -/
noncomputable def pathFn (u : Θ → ℝ) (r : ℝ) : ℕ → Θ → ℝ
  | 0, θ => Real.exp (r * u θ)
  | k + 1, θ => Real.exp (r * u θ) * ∑ θ', c.P θ θ' * pathFn u r k θ'

lemma stationary (θ' : Θ) : ∑ θ, c.p θ * c.P θ θ' = c.p θ' := by
  calc ∑ θ, c.p θ * c.P θ θ' = ∑ θ, c.p θ' * c.P θ' θ :=
        Finset.sum_congr rfl fun θ _ => c.reversible θ θ'
    _ = c.p θ' * ∑ θ, c.P θ' θ := (Finset.mul_sum _ _ _).symm
    _ = c.p θ' := by rw [c.P_row, mul_one]

/-! ### The Markov property -/

lemma pathSum (u : Θ → ℝ) (r : ℝ) (k : ℕ) (g : Θ → ℝ) :
    ∑ x : Fin (k + 1) → Θ, g (x 0) * c.pathWeight k x * ∏ j, Real.exp (r * u (x j)) =
      ∑ θ, g θ * c.pathFn u r k θ := by
  induction k generalizing g with
  | zero =>
    rw [← (Fin.consEquiv fun _ => Θ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Fintype.sum_unique]
    simp [pathWeight, pathFn, Fin.consEquiv_apply]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => Θ).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    refine Finset.sum_congr rfl fun θ _ => ?_
    trans ∑ x' : Fin (k + 1) → Θ, (g θ * Real.exp (r * u θ)) *
        ((fun θ' => c.P θ θ') (x' 0) * c.pathWeight k x' * ∏ j, Real.exp (r * u (x' j)))
    · refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [pathWeight, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, Fin.cons_succ]
      ring
    · rw [← Finset.mul_sum, ih (fun θ' => c.P θ θ')]
      simp only [pathFn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ' _ => by ring

lemma pathFn_eq (u : Θ → ℝ) (r : ℝ) (k : ℕ) (θ : Θ) :
    c.pathFn u r k θ = twr u r θ * (c.opT u r)^[k] (twr u r) θ := by
  induction k generalizing θ with
  | zero =>
    simp only [pathFn, Function.iterate_zero, id_eq, twr, ← Real.exp_add]
    congr 1
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [pathFn, opT, ih]
    rw [show Real.exp (r * u θ) = twr u r θ * twr u r θ by
      rw [twr, ← Real.exp_add]; congr 1; ring]
    ring

/-- The Markov property: `E_p exp(r ∑_{j ≤ k} u(X_j)) = ⟨𝖬1, (𝖬P𝖬)^k 𝖬1⟩_p`. -/
theorem mgf_eq_ip (u : Θ → ℝ) (r : ℝ) (k : ℕ) :
    c.mgf u r k = c.ip (twr u r) ((c.opT u r)^[k] (twr u r)) := by
  unfold mgf
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [c.pathSum u r k c.p]
  unfold ip
  exact Finset.sum_congr rfl fun θ _ => by rw [c.pathFn_eq u r k θ]; ring

/-! ### The comparison with the lazy chain -/

/-- `⟨w, P w⟩ ≤ (1 - γ) ‖w‖² + γ (E_p w)²`: the quadratic form of `P` is at most that of the
lazy chain `(1 - γ) Id + γ Π`. -/
lemma quad_P_le (w : Θ → ℝ) :
    ∑ θ, c.p θ * w θ * ∑ θ', c.P θ θ' * w θ' ≤
      (1 - c.γ) * ∑ θ, c.p θ * w θ ^ 2 + c.γ * (∑ θ, c.p θ * w θ) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ θ, c.p θ * w θ := ⟨_, rfl⟩
  rw [← hm]
  have hcen : ∑ θ, c.p θ * (w θ - m) = 0 := by
    have e : ∑ θ, c.p θ * (w θ - m) = ∑ θ, c.p θ * w θ - m * ∑ θ, c.p θ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [e, c.p_sum, ← hm]; ring
  have hg := c.gap_upper (fun θ => w θ - m) hcen
  beta_reduce at hg
  have hPc : ∀ θ, ∑ θ', c.P θ θ' * (w θ' - m) = ∑ θ', c.P θ θ' * w θ' - m := by
    intro θ
    have e : ∑ θ', c.P θ θ' * (w θ' - m) = ∑ θ', c.P θ θ' * w θ' - m * ∑ θ', c.P θ θ' := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ' _ => by ring
    rw [e, c.P_row, mul_one]
  have hstat : ∑ θ, c.p θ * ∑ θ', c.P θ θ' * w θ' = m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, hm]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    rw [← c.stationary θ', Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have e1 : ∑ θ, c.p θ * (w θ - m) * ∑ θ', c.P θ θ' * (w θ' - m) =
      ∑ θ, c.p θ * w θ * ∑ θ', c.P θ θ' * w θ' - m ^ 2 := by
    simp_rw [hPc]
    have e : ∀ θ, c.p θ * (w θ - m) * (∑ θ', c.P θ θ' * w θ' - m) =
        c.p θ * w θ * ∑ θ', c.P θ θ' * w θ' - m * (c.p θ * ∑ θ', c.P θ θ' * w θ') -
          m * (c.p θ * w θ) + m ^ 2 * c.p θ := fun θ => by ring
    rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hstat,
      c.p_sum, ← hm]
    ring
  have e2 : ∑ θ, c.p θ * (w θ - m) ^ 2 = ∑ θ, c.p θ * w θ ^ 2 - m ^ 2 := by
    have e : ∀ θ, c.p θ * (w θ - m) ^ 2 =
        c.p θ * w θ ^ 2 - 2 * m * (c.p θ * w θ) + m ^ 2 * c.p θ := fun θ => by ring
    rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, c.p_sum, ← hm]
    ring
  rw [e1, e2] at hg
  linarith

lemma ip_opT_eq (u : Θ → ℝ) (r : ℝ) (h : Θ → ℝ) :
    c.ip h (c.opT u r h) =
      ∑ θ, c.p θ * (twr u r θ * h θ) * ∑ θ', c.P θ θ' * (twr u r θ' * h θ') := by
  unfold ip opT
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- `⟨h, 𝖬P𝖬 h⟩ ≤ z ‖h‖²` as soon as `(1 - γ) e^{ru} < z` and
`γ E_p[e^{ru}/(z - (1-γ) e^{ru})] ≤ 1`. -/
lemma ip_opT_le_z {u : Θ → ℝ} {r z : ℝ} (hz : ∀ θ, (1 - c.γ) * Real.exp (r * u θ) < z)
    (hkey : c.γ * ∑ θ, c.p θ * (Real.exp (r * u θ) / (z - (1 - c.γ) * Real.exp (r * u θ))) ≤ 1)
    (h : Θ → ℝ) : c.ip h (c.opT u r h) ≤ z * ∑ θ, c.p θ * h θ ^ 2 := by
  have hq := c.quad_P_le (fun θ => twr u r θ * h θ)
  beta_reduce at hq
  rw [c.ip_opT_eq]
  have hA : ∀ θ, 0 < z - (1 - c.γ) * Real.exp (r * u θ) := fun θ => sub_pos.2 (hz θ)
  have hcs := weighted_cs Finset.univ c.p (twr u r) h
    (fun θ => z - (1 - c.γ) * Real.exp (r * u θ)) (fun θ => (c.p_pos θ).le) hA
  beta_reduce at hcs
  have e1 : ∑ θ, c.p θ * (twr u r θ * h θ) = ∑ θ, c.p θ * twr u r θ * h θ :=
    Finset.sum_congr rfl fun θ _ => by ring
  have e2 : ∑ θ, c.p θ * (twr u r θ * h θ) ^ 2 = ∑ θ, c.p θ * Real.exp (r * u θ) * h θ ^ 2 :=
    Finset.sum_congr rfl fun θ _ => by rw [mul_pow, twr_sq]; ring
  have e3 : ∑ θ, c.p θ * twr u r θ ^ 2 / (z - (1 - c.γ) * Real.exp (r * u θ)) =
      ∑ θ, c.p θ * (Real.exp (r * u θ) / (z - (1 - c.γ) * Real.exp (r * u θ))) :=
    Finset.sum_congr rfl fun θ _ => by rw [twr_sq]; ring
  rw [e1, e2] at hq
  rw [e3] at hcs
  have hY : 0 ≤ ∑ θ, c.p θ * (z - (1 - c.γ) * Real.exp (r * u θ)) * h θ ^ 2 :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (mul_nonneg (c.p_pos θ).le (hA θ).le) (sq_nonneg _)
  have hX : 0 ≤ ∑ θ, c.p θ * (Real.exp (r * u θ) / (z - (1 - c.γ) * Real.exp (r * u θ))) :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le
      (div_nonneg (Real.exp_pos _).le (hA θ).le)
  have hsplit : z * ∑ θ, c.p θ * h θ ^ 2 =
      (1 - c.γ) * ∑ θ, c.p θ * Real.exp (r * u θ) * h θ ^ 2 +
        ∑ θ, c.p θ * (z - (1 - c.γ) * Real.exp (r * u θ)) * h θ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [hsplit]
  have h1 := mul_le_mul_of_nonneg_left hcs c.γ_pos.le
  have h2 := mul_le_mul_of_nonneg_right hkey hY
  linarith

lemma opT_add_smul (u : Θ → ℝ) (r : ℝ) (a b : Θ → ℝ) (t : ℝ) :
    c.opT u r (fun θ => a θ + t * b θ) = fun θ => c.opT u r a θ + t * c.opT u r b θ := by
  funext θ
  unfold opT
  beta_reduce
  rw [show (∑ θ', c.P θ θ' * (twr u r θ' * (a θ' + t * b θ'))) =
      ∑ θ', c.P θ θ' * (twr u r θ' * a θ') + t * ∑ θ', c.P θ θ' * (twr u r θ' * b θ') by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ' _ => by ring]
  ring

/-- `𝖬P𝖬` is self-adjoint in `L²(p)`. -/
lemma ip_opT_symm (u : Θ → ℝ) (r : ℝ) (x y : Θ → ℝ) :
    c.ip x (c.opT u r y) = c.ip (c.opT u r x) y := by
  unfold ip opT
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  linear_combination (x a * twr u r a * twr u r b * y b) * c.reversible a b

/-- `|⟨h, 𝖬P𝖬 h⟩| ≤ z ‖h‖²`, from the upper bound and the positivity of the kernel. -/
lemma abs_ip_opT_le {u : Θ → ℝ} {r z : ℝ}
    (hup : ∀ h : Θ → ℝ, c.ip h (c.opT u r h) ≤ z * ∑ θ, c.p θ * h θ ^ 2) (h : Θ → ℝ) :
    |c.ip h (c.opT u r h)| ≤ z * ∑ θ, c.p θ * h θ ^ 2 := by
  have hlow : -c.ip (fun θ => |h θ|) (c.opT u r fun θ => |h θ|) ≤ c.ip h (c.opT u r h) := by
    unfold ip opT
    beta_reduce
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun θ' _ => ?_
    have hK : 0 ≤ c.p θ * twr u r θ * c.P θ θ' * twr u r θ' :=
      mul_nonneg (mul_nonneg (mul_nonneg (c.p_pos θ).le (twr_pos u r θ).le) (c.P_nonneg θ θ'))
        (twr_pos u r θ').le
    have habs : -(|h θ| * |h θ'|) ≤ h θ * h θ' := by rw [← abs_mul]; exact neg_abs_le _
    nlinarith [mul_le_mul_of_nonneg_left habs hK]
  have hupa := hup (fun θ => |h θ|)
  beta_reduce at hupa
  simp only [sq_abs] at hupa
  rw [abs_le]
  constructor
  · linarith
  · exact hup h

/-- Polarization: if `|⟨x, 𝖬P𝖬 x⟩| ≤ z ‖x‖²` for every `x`, then `‖𝖬P𝖬 h‖² ≤ z² ‖h‖²`. -/
lemma sq_opT_le {u : Θ → ℝ} {r z : ℝ} (hz : 0 < z)
    (hQ : ∀ x : Θ → ℝ, |c.ip x (c.opT u r x)| ≤ z * ∑ θ, c.p θ * x θ ^ 2) (h : Θ → ℝ) :
    ∑ θ, c.p θ * c.opT u r h θ ^ 2 ≤ z ^ 2 * ∑ θ, c.p θ * h θ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = c.opT u r h := ⟨_, rfl⟩
  rw [← ha]
  have hA : c.ip a (c.opT u r h) = ∑ θ, c.p θ * a θ ^ 2 := by
    rw [← ha]; unfold ip; exact Finset.sum_congr rfl fun θ _ => by ring
  have hA' : c.ip h (c.opT u r a) = ∑ θ, c.p θ * a θ ^ 2 := by
    rw [c.ip_opT_symm, ← ha]; unfold ip; exact Finset.sum_congr rfl fun θ _ => by ring
  have hexpQ : ∀ t : ℝ, c.ip (fun θ => a θ + t * h θ) (c.opT u r fun θ => a θ + t * h θ) =
      c.ip a (c.opT u r a) + 2 * t * ∑ θ, c.p θ * a θ ^ 2 + t ^ 2 * c.ip h (c.opT u r h) := by
    intro t
    rw [c.opT_add_smul]
    have e : c.ip (fun θ => a θ + t * h θ) (fun θ => c.opT u r a θ + t * c.opT u r h θ) =
        c.ip a (c.opT u r a) + t * c.ip a (c.opT u r h) + t * c.ip h (c.opT u r a) +
          t ^ 2 * c.ip h (c.opT u r h) := by
      unfold ip
      beta_reduce
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [e, hA, hA']
    ring
  have hexpN : ∀ t : ℝ, ∑ θ, c.p θ * (a θ + t * h θ) ^ 2 =
      ∑ θ, c.p θ * a θ ^ 2 + 2 * t * ∑ θ, c.p θ * a θ * h θ + t ^ 2 * ∑ θ, c.p θ * h θ ^ 2 := by
    intro t
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have hp := hQ (fun θ => a θ + z * h θ)
  have hm := hQ (fun θ => a θ + (-z) * h θ)
  beta_reduce at hp hm
  rw [hexpQ, hexpN] at hp hm
  rw [abs_le] at hp hm
  obtain ⟨-, hp⟩ := hp
  obtain ⟨hm, -⟩ := hm
  have hB := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) => mul_nonneg (c.p_pos θ).le
    (sq_nonneg (h θ))
  nlinarith

/-- `⟨v, (𝖬P𝖬)^k v⟩ ≤ z^k ‖v‖²` when `‖𝖬P𝖬 w‖² ≤ z² ‖w‖²` for every `w`. -/
lemma ip_iter_le {u : Θ → ℝ} {r z : ℝ} (hz : 0 ≤ z)
    (hS : ∀ w : Θ → ℝ, ∑ θ, c.p θ * c.opT u r w θ ^ 2 ≤ z ^ 2 * ∑ θ, c.p θ * w θ ^ 2)
    (v : Θ → ℝ) (k : ℕ) :
    c.ip v ((c.opT u r)^[k] v) ≤ z ^ k * ∑ θ, c.p θ * v θ ^ 2 := by
  have hpow : ∀ k : ℕ, ∑ θ, c.p θ * (c.opT u r)^[k] v θ ^ 2 ≤
      (z ^ k) ^ 2 * ∑ θ, c.p θ * v θ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc ∑ θ, c.p θ * c.opT u r ((c.opT u r)^[k] v) θ ^ 2
          ≤ z ^ 2 * ∑ θ, c.p θ * (c.opT u r)^[k] v θ ^ 2 := hS _
        _ ≤ z ^ 2 * ((z ^ k) ^ 2 * ∑ θ, c.p θ * v θ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg z)
        _ = (z ^ (k + 1)) ^ 2 * ∑ θ, c.p θ * v θ ^ 2 := by ring
  have hcs := weighted_cs Finset.univ c.p v ((c.opT u r)^[k] v) (fun _ => 1)
    (fun θ => (c.p_pos θ).le) (fun _ => one_pos)
  simp only [div_one, mul_one] at hcs
  have hN := Finset.sum_nonneg fun θ (_ : θ ∈ Finset.univ) => mul_nonneg (c.p_pos θ).le
    (sq_nonneg (v θ))
  have h2 := mul_le_mul_of_nonneg_left (hpow k) hN
  have hzk := pow_nonneg hz k
  unfold ip
  nlinarith [mul_nonneg hzk hN]

/-! ### The analytic facts -/

lemma var_nonneg (u : Θ → ℝ) : 0 ≤ c.var u := by
  have hcs := weighted_cs Finset.univ c.p (fun _ => 1) u (fun _ => 1) (fun θ => (c.p_pos θ).le)
    (fun _ => one_pos)
  simp only [one_pow, mul_one, div_one] at hcs
  rw [c.p_sum, one_mul] at hcs
  unfold var mean
  linarith


/-- Bennett's lemma: `E_p e^{xu} ≤ 1 + Var_p(u) 𝗁_M(x)` for `x ≥ 0`, `E_p u = 0` and `u ≤ M`. -/
lemma mean_exp_le {u : Θ → ℝ} {M x : ℝ} (hM : 0 < M) (hu0 : c.mean u = 0)
    (huM : ∀ θ, u θ ≤ M) (hx : 0 ≤ x) :
    ∑ θ, c.p θ * Real.exp (x * u θ) ≤ 1 + c.var u * hBen M x := by
  have hpt : ∀ θ, c.p θ * Real.exp (x * u θ) ≤ c.p θ * (1 + x * u θ + u θ ^ 2 * hBen M x) :=
    fun θ => mul_le_mul_of_nonneg_left (exp_le_bennett hM hx (huM θ)) (c.p_pos θ).le
  refine (Finset.sum_le_sum fun θ _ => hpt θ).trans (le_of_eq ?_)
  have hsum : ∑ θ, c.p θ * (1 + x * u θ + u θ ^ 2 * hBen M x) =
      ∑ θ, c.p θ + x * ∑ θ, c.p θ * u θ + hBen M x * ∑ θ, c.p θ * u θ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [hsum, c.p_sum]
  unfold var
  unfold mean at hu0 ⊢
  rw [hu0]
  ring

/-- The key inequality: `γ E_p[e^{ru}/(z₀ - (1-γ) e^{ru})] ≤ 1` for
`z₀ = 1 + γ Var_p(u) E 𝗁_M(r L_γ)`. -/
lemma key_ineq {u : Θ → ℝ} {M r : ℝ} (hM : 0 < M) (hu0 : c.mean u = 0) (huM : ∀ θ, u θ ≤ M)
    (hr : 0 ≤ r) (hrange : (1 - c.γ) * Real.exp (r * M) < 1) :
    c.γ * ∑ θ, c.p θ * (Real.exp (r * u θ) /
      (1 + bennettRate c.γ M r (c.var u) - (1 - c.γ) * Real.exp (r * u θ))) ≤ 1 := by
  have hγ0 := c.γ_pos
  have hγ1 := c.γ_le_one
  have hvar := c.var_nonneg u
  have hB0 : 0 ≤ bennettRate c.γ M r (c.var u) :=
    le_trans (mul_nonneg hvar (hBen_nonneg M r)) (hBen_le_rate hγ1 hvar hrange)
  obtain ⟨B, hB⟩ : ∃ B, B = bennettRate c.γ M r (c.var u) := ⟨_, rfl⟩
  rw [← hB]
  rw [← hB] at hB0
  have hB1 : 0 < 1 + B := by linarith
  obtain ⟨x₀, hx⟩ : ∃ x₀, x₀ = (1 + B)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x₀ := by rw [hx]; exact inv_pos.2 hB1
  have hxB : x₀ * (1 + B) = 1 := by rw [hx]; exact inv_mul_cancel₀ hB1.ne'
  have hx1 : x₀ ≤ 1 := by nlinarith [mul_nonneg hx0.le hB0]
  -- each term in the form of `geom_bennett`
  have hterm : ∀ θ, c.γ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ))) =
      c.γ * x₀ * Real.exp (r * u θ) / (1 - (1 - c.γ) * x₀ * Real.exp (r * u θ)) := by
    intro θ
    rw [show 1 - (1 - c.γ) * x₀ * Real.exp (r * u θ) =
        x₀ * (1 + B - (1 - c.γ) * Real.exp (r * u θ)) by linear_combination (-1 : ℝ) * hxB,
      mul_assoc c.γ x₀, mul_div_assoc, mul_div_mul_left _ _ hx0.ne']
  have hbound := fun θ => geom_bennett hγ1 hx0 hx1 hM hr (huM θ) hrange
    (mul_nonneg hγ0.le hx0.le)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - (1 - c.γ) * x₀ := ⟨_, rfl⟩
  simp only [← hq] at hbound
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (r * M) * (1 - (1 - c.γ) * x₀ * Real.exp (r * M))⁻¹ -
      q⁻¹ - r * M * q⁻¹ ^ 2 := ⟨_, rfl⟩
  simp only [← hK] at hbound
  have hpt : ∀ θ, c.γ * (c.p θ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ))))
      ≤ c.p θ * (c.γ * x₀ * (q⁻¹ + r * u θ * q⁻¹ ^ 2 + u θ ^ 2 / M ^ 2 * K)) := by
    intro θ
    rw [show c.γ * (c.p θ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ)))) =
        c.p θ * (c.γ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ)))) by ring,
      hterm θ]
    exact mul_le_mul_of_nonneg_left (hbound θ) (c.p_pos θ).le
  have hu0' : ∑ θ, c.p θ * u θ = 0 := hu0
  have hV : ∑ θ, c.p θ * u θ ^ 2 = c.var u := by
    unfold var mean; rw [hu0']; ring
  have hsumR : ∑ θ, c.p θ * (c.γ * x₀ * (q⁻¹ + r * u θ * q⁻¹ ^ 2 + u θ ^ 2 / M ^ 2 * K)) =
      c.γ * x₀ * (q⁻¹ + c.var u / M ^ 2 * K) := by
    have e : ∀ θ, c.p θ * (c.γ * x₀ * (q⁻¹ + r * u θ * q⁻¹ ^ 2 + u θ ^ 2 / M ^ 2 * K)) =
        c.γ * x₀ * q⁻¹ * c.p θ + c.γ * x₀ * r * q⁻¹ ^ 2 * (c.p θ * u θ) +
          c.γ * x₀ * K / M ^ 2 * (c.p θ * u θ ^ 2) := fun θ => by ring
    rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, c.p_sum, hu0', hV]
    ring
  -- the closed-form inequality
  have hqpos : 0 < q := by rw [hq]; nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 hx1)]
  have hγq : c.γ ≤ q := by rw [hq]; nlinarith [mul_nonneg (sub_nonneg.2 hγ1) (sub_nonneg.2 hx1)]
  have hq1 : q ≤ 1 := by rw [hq]; nlinarith [mul_nonneg (sub_nonneg.2 hγ1) hx0.le]
  have hA := geomA_anti hγ0 hγq hq1 (mul_nonneg hr hM.le) hrange
  have h1q : 1 - q = (1 - c.γ) * x₀ := by rw [hq]; ring
  rw [h1q] at hA
  have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hqpos.ne'
  have hγinv : c.γ * c.γ⁻¹ = 1 := mul_inv_cancel₀ hγ0.ne'
  have hKA : K = q⁻¹ * (q * Real.exp (r * M) / (1 - (1 - c.γ) * x₀ * Real.exp (r * M)) - 1 -
      r * M / q) := by
    rw [hK]
    linear_combination
      (-(Real.exp (r * M) * (1 - (1 - c.γ) * x₀ * Real.exp (r * M))⁻¹)) * hqinv
  have hBA : B = c.var u / M ^ 2 * (c.γ * (c.γ * Real.exp (r * M) /
      (1 - (1 - c.γ) * Real.exp (r * M)) - 1 - r * M / c.γ)) := by
    rw [hB]
    unfold bennettRate
    linear_combination (c.var u / M ^ 2 * (r * M)) * hγinv
  have hw : 0 ≤ c.var u / M ^ 2 := div_nonneg hvar (pow_pos hM 2).le
  have hcoef : 0 ≤ c.γ * x₀ * q⁻¹ :=
    mul_nonneg (mul_nonneg hγ0.le hx0.le) (inv_nonneg.2 hqpos.le)
  have hfinal : c.γ * x₀ * (q⁻¹ + c.var u / M ^ 2 * K) ≤ 1 := by
    rw [hKA]
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hw) hcoef
    have hid : c.γ * x₀ * q⁻¹ * (1 + c.var u / M ^ 2 * (c.γ * Real.exp (r * M) /
        (1 - (1 - c.γ) * Real.exp (r * M)) - 1 - r * M / c.γ)) = 1 := by
      linear_combination q⁻¹ * hxB - q⁻¹ * hq + hqinv - x₀ * q⁻¹ * hBA
    linarith
  calc c.γ * ∑ θ, c.p θ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ)))
      = ∑ θ, c.γ * (c.p θ * (Real.exp (r * u θ) / (1 + B - (1 - c.γ) * Real.exp (r * u θ)))) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ θ, c.p θ * (c.γ * x₀ * (q⁻¹ + r * u θ * q⁻¹ ^ 2 + u θ ^ 2 / M ^ 2 * K)) :=
        Finset.sum_le_sum fun θ _ => hpt θ
    _ = c.γ * x₀ * (q⁻¹ + c.var u / M ^ 2 * K) := hsumR
    _ ≤ 1 := hfinal

/-! ### Lemma F.2 -/

/-- Lemma F.2, first bound: for `r ≥ 0` with `(1 - γ) e^{rM} < 1`,
`E_p exp(r ∑_{j ≤ k} u(X_j)) ≤ exp((k + 1) γ Var_p(u) E 𝗁_M(r L_γ))`. -/
theorem lemma_F2 {u : Θ → ℝ} {M r : ℝ} (hM : 0 < M) (hu0 : c.mean u = 0)
    (huM : ∀ θ, u θ ≤ M) (hr : 0 ≤ r) (hrange : (1 - c.γ) * Real.exp (r * M) < 1) (k : ℕ) :
    c.mgf u r k ≤ Real.exp ((k + 1) * bennettRate c.γ M r (c.var u)) := by
  have hvar := c.var_nonneg u
  have hrate := hBen_le_rate c.γ_le_one hvar hrange
  have hrate0 : 0 ≤ bennettRate c.γ M r (c.var u) :=
    le_trans (mul_nonneg hvar (hBen_nonneg M r)) hrate
  obtain ⟨z, hzdef⟩ : ∃ z, z = 1 + bennettRate c.γ M r (c.var u) := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := by rw [hzdef]; linarith
  have hz : ∀ θ, (1 - c.γ) * Real.exp (r * u θ) < z := fun θ => by
    have h1 : Real.exp (r * u θ) ≤ Real.exp (r * M) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (huM θ) hr)
    have h2 : (1 - c.γ) * Real.exp (r * u θ) ≤ (1 - c.γ) * Real.exp (r * M) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [c.γ_le_one])
    linarith
  have hkey := c.key_ineq hM hu0 huM hr hrange
  rw [← hzdef] at hkey
  have hup := c.ip_opT_le_z hz hkey
  have habs := c.abs_ip_opT_le hup
  have hS := c.sq_opT_le (by linarith) habs
  have hiter := c.ip_iter_le (by linarith) hS (twr u r) k
  have hmean := c.mean_exp_le hM hu0 huM hr
  have hN : ∑ θ, c.p θ * twr u r θ ^ 2 = ∑ θ, c.p θ * Real.exp (r * u θ) :=
    Finset.sum_congr rfl fun θ _ => by rw [twr_sq]
  rw [hN] at hiter
  have hN1 : ∑ θ, c.p θ * Real.exp (r * u θ) ≤ z := by rw [hzdef]; linarith
  have hzexp : z ≤ Real.exp (bennettRate c.γ M r (c.var u)) := by
    rw [hzdef]; linarith [Real.add_one_le_exp (bennettRate c.γ M r (c.var u))]
  rw [c.mgf_eq_ip]
  calc c.ip (twr u r) ((c.opT u r)^[k] (twr u r))
      ≤ z ^ k * ∑ θ, c.p θ * Real.exp (r * u θ) := hiter
    _ ≤ z ^ k * z := mul_le_mul_of_nonneg_left hN1 (pow_nonneg (by linarith) k)
    _ = z ^ (k + 1) := by ring
    _ ≤ Real.exp (bennettRate c.γ M r (c.var u)) ^ (k + 1) :=
        pow_le_pow_left₀ (by linarith) hzexp _
    _ = Real.exp ((k + 1) * bennettRate c.γ M r (c.var u)) := by
        rw [← Real.exp_natCast_mul]; norm_num

end GapChain

end BridgeBounds
