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

`key_ineq` and `mean_exp_le` are stated with `sorry`; the rest of the first bound is proved. The
second bound of Lemma F.2, through `b(γ)`, is not yet formalized.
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

/-- Bennett's lemma: `E_p e^{xu} ≤ 1 + Var_p(u) 𝗁_M(x)` for `x ≥ 0`, `E_p u = 0` and `u ≤ M`. -/
lemma mean_exp_le {u : Θ → ℝ} {M x : ℝ} (hM : 0 < M) (hu0 : c.mean u = 0)
    (huM : ∀ θ, u θ ≤ M) (hx : 0 ≤ x) :
    ∑ θ, c.p θ * Real.exp (x * u θ) ≤ 1 + c.var u * hBen M x := by
  sorry

/-- The key inequality: `γ E_p[e^{ru}/(z₀ - (1-γ) e^{ru})] ≤ 1` for
`z₀ = 1 + γ Var_p(u) E 𝗁_M(r L_γ)`. -/
lemma key_ineq {u : Θ → ℝ} {M r : ℝ} (hM : 0 < M) (hu0 : c.mean u = 0) (huM : ∀ θ, u θ ≤ M)
    (hr : 0 ≤ r) (hrange : (1 - c.γ) * Real.exp (r * M) < 1) :
    c.γ * ∑ θ, c.p θ * (Real.exp (r * u θ) /
      (1 + bennettRate c.γ M r (c.var u) - (1 - c.γ) * Real.exp (r * u θ))) ≤ 1 := by
  sorry

/-! ### Lemma F.2 -/

lemma var_nonneg (u : Θ → ℝ) : 0 ≤ c.var u := by
  have hcs := weighted_cs Finset.univ c.p (fun _ => 1) u (fun _ => 1) (fun θ => (c.p_pos θ).le)
    (fun _ => one_pos)
  simp only [one_pow, mul_one, div_one] at hcs
  rw [c.p_sum, one_mul] at hcs
  unfold var mean
  linarith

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
