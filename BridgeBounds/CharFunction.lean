/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib
public import BridgeBounds.Energy

/-!
# The characteristic function of a reversible chain (Lemma F.3)

Lemma F.3 of the paper on a finite state space `Θ`.

* `RevChain Θ` is Assumption 16 on `Θ`: a stationary law `p > 0`, a transition matrix `P` that is
  reversible with respect to `p`, and spectral gaps `γ ∈ (0, 1]` and `γ₋ > 0`, stated as
  `(-1 + γ₋) ‖v‖² ≤ ⟨v, P v⟩ ≤ (1 - γ) ‖v‖²` for every real `v` with `E_p v = 0`. For the
  `p`-self-adjoint operator `P` this is the paper's `spec(P|L²₀) ⊂ [-1 + γ₋, 1 - γ]`.
* `twist f r = e^{r f / 2}` and `opK f r = 𝖬 P 𝖬`, with `𝖬` multiplication by `twist f r`. The
  paper's `χ_ω` and `𝖪_ω` are `twist (center y) (ω * I)` and `opK (center y) (ω * I)`.
* `charFun f ω k = E_p exp{i ω ∑_{j=0}^{k} f(X_j)}` for the chain `X_0, X_1, …` started from `p`,
  defined as a sum over paths; it is the characteristic function of the sum over `n = k + 1`
  draws.
* `asympVar y = ⟨y°, (2𝔉 - Id) y°⟩` with `𝔉 = (Id - P + Π)⁻¹`. The paper writes `σ_y² = σ_P²(y)`
  for the asymptotic variance and uses this formula for it (Paulin 2015, Theorem 3.5 and
  Remark 3.6); that identification is not formalized here.

`lemma_F3` states Lemma F.3, with the `n`-th draw written as `k = n - 1`.

## Status

The definitions and the statement are complete. Proved: the Markov property (`charFun_eq_bil`),
`σ_P² ≥ 0` and `σ_P² + V ≤ 1/(2γ)`, the eigenvalue `λ_ω` near one with its eigenvector and its
uniqueness within `γ/2` (`eig_props`), and the deduction of `lemma_F3`. Not yet proved
(`sorry`): `eig_simple`, `eig_cubic` and `decomposition`. Their docstrings give the argument,
which needs no complex analysis on a finite space.
-/

@[expose] public section

namespace BridgeBounds

open Finset Complex ComplexConjugate

noncomputable section

/-- Assumption 16 on a finite state space `Θ`. -/
structure RevChain (Θ : Type*) [Fintype Θ] where
  /-- The stationary law. -/
  p : Θ → ℝ
  /-- The transition matrix: `P θ θ'` is the probability of a move from `θ` to `θ'`. -/
  P : Θ → Θ → ℝ
  /-- The spectral gap `γ`. -/
  γ : ℝ
  /-- The gap `γ₋` at the bottom of the spectrum. -/
  γm : ℝ
  p_pos : ∀ θ, 0 < p θ
  p_sum : ∑ θ, p θ = 1
  P_nonneg : ∀ θ θ', 0 ≤ P θ θ'
  P_row : ∀ θ, ∑ θ', P θ θ' = 1
  reversible : ∀ θ θ', p θ * P θ θ' = p θ' * P θ' θ
  γ_pos : 0 < γ
  γ_le_one : γ ≤ 1
  γm_pos : 0 < γm
  gap_upper : ∀ v : Θ → ℝ, ∑ θ, p θ * v θ = 0 →
    ∑ θ, p θ * v θ * ∑ θ', P θ θ' * v θ' ≤ (1 - γ) * ∑ θ, p θ * v θ ^ 2
  gap_lower : ∀ v : Θ → ℝ, ∑ θ, p θ * v θ = 0 →
    (-1 + γm) * ∑ θ, p θ * v θ ^ 2 ≤ ∑ θ, p θ * v θ * ∑ θ', P θ θ' * v θ'

namespace RevChain

variable {Θ : Type*} [Fintype Θ] (c : RevChain Θ)

/-! ## Definitions -/

/-- `γ* = min(γ, γ₋)`, the absolute spectral gap. -/
def γs : ℝ := min c.γ c.γm

/-- `E_p f` for a real function `f`. -/
def meanR (f : Θ → ℝ) : ℝ := ∑ θ, c.p θ * f θ

/-- The centred function `f° = f - E_p f`. -/
def center (f : Θ → ℝ) : Θ → ℝ := fun θ => f θ - c.meanR f

/-- `E_p f²`; for a centred `f` this is `Var_p f`. -/
def vr (f : Θ → ℝ) : ℝ := ∑ θ, c.p θ * f θ ^ 2

/-- `Var_p y = E_p (y°)²`. -/
def var (y : Θ → ℝ) : ℝ := c.vr (c.center y)

/-- `P` acting on complex functions. -/
def opP (u : Θ → ℂ) : Θ → ℂ := fun θ => ∑ θ', (c.P θ θ' : ℂ) * u θ'

/-- The bilinear form `E_p[u v]`, without complex conjugation. -/
def bil (u v : Θ → ℂ) : ℂ := ∑ θ, (c.p θ : ℂ) * (u θ * v θ)

/-- `χ(r) = e^{r f / 2}` for complex `r`; the paper's `χ_ω` is `χ(i ω)` with `f = y°`. -/
def twist (f : Θ → ℝ) (r : ℂ) (θ : Θ) : ℂ := Complex.exp (r * (f θ : ℂ) / 2)

/-- `𝖪(r) u = χ(r) · P (χ(r) · u)`, that is, `P` multiplied on both sides by `χ(r)`. -/
def opK (f : Θ → ℝ) (r : ℂ) (u : Θ → ℂ) : Θ → ℂ :=
  fun θ => twist f r θ * c.opP (fun θ' => twist f r θ' * u θ') θ

/-- `𝖪(r)` as a linear map on `Θ → ℂ`. -/
def opKLin (f : Θ → ℝ) (r : ℂ) : Module.End ℂ (Θ → ℂ) where
  toFun := c.opK f r
  map_add' u v := by
    funext θ
    simp only [opK, opP, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t u := by
    funext θ
    simp only [opK, opP, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun θ' _ => by ring)

/-- `∏_{j<k} P(x_j, x_{j+1})` for a path `x_0, …, x_k`. -/
def pathWeight : (k : ℕ) → (Fin (k + 1) → Θ) → ℝ
  | 0, _ => 1
  | k + 1, x => c.P (x 0) (x 1) * pathWeight k (Fin.tail x)

/-- `E_p exp{i ω ∑_{j=0}^{k} f(X_j)}` for the chain `X_0, X_1, …` started from `p`: the
characteristic function of the sum of `f` over `k + 1` draws. -/
def charFun (f : Θ → ℝ) (ω : ℝ) (k : ℕ) : ℂ :=
  ∑ x : Fin (k + 1) → Θ, ((c.p (x 0) * c.pathWeight k x : ℝ) : ℂ) *
    Complex.exp ((ω : ℂ) * I * ∑ j, (f (x j) : ℂ))

/-- The hypotheses on `f = y°` used in the proof: `|f| ≤ 1` and `E_p f = 0`. -/
def IsCenteredUnit (f : Θ → ℝ) : Prop := (∀ θ, |f θ| ≤ 1) ∧ c.meanR f = 0

/-! ## Infrastructure -/

/-- `P` acting on real functions. -/
def opPr (v : Θ → ℝ) : Θ → ℝ := fun θ => ∑ θ', c.P θ θ' * v θ'

/-- Stationarity: `∑_θ p θ P θ θ' = p θ'`. -/
lemma stationary (θ' : Θ) : ∑ θ, c.p θ * c.P θ θ' = c.p θ' := by
  calc ∑ θ, c.p θ * c.P θ θ' = ∑ θ, c.p θ' * c.P θ' θ :=
        Finset.sum_congr rfl fun θ _ => c.reversible θ θ'
    _ = c.p θ' := by rw [← Finset.mul_sum, c.P_row, mul_one]

/-- `E_p[P v] = E_p v`. -/
lemma meanR_opPr (v : Θ → ℝ) : c.meanR (c.opPr v) = c.meanR v := by
  unfold meanR opPr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  rw [← c.stationary θ', Finset.sum_mul]
  exact Finset.sum_congr rfl fun θ _ => by ring

/-- `P` is self-adjoint for `p`: `E_p[u · P v] = E_p[P u · v]`. -/
lemma sum_mul_opPr_symm (u v : Θ → ℝ) :
    ∑ θ, c.p θ * u θ * c.opPr v θ = ∑ θ, c.p θ * c.opPr u θ * v θ := by
  unfold opPr
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show c.p a * u a * (c.P a b * v b) = (c.p a * c.P a b) * u a * v b by ring,
    c.reversible a b]
  ring

/-- `P` is a contraction: `E_p (P v)² ≤ E_p v²`. -/
lemma sum_sq_opPr_le (v : Θ → ℝ) : ∑ θ, c.p θ * c.opPr v θ ^ 2 ≤ ∑ θ, c.p θ * v θ ^ 2 := by
  have hj : ∀ θ, c.opPr v θ ^ 2 ≤ ∑ θ', c.P θ θ' * v θ' ^ 2 := by
    intro θ
    have h := weighted_cauchy_schwarz Finset.univ (c.P θ) (fun _ => 1) v
      (fun θ' _ => c.P_nonneg θ θ')
    simp only [mul_one, one_pow, c.P_row, one_mul] at h
    simpa [opPr] using h
  calc ∑ θ, c.p θ * c.opPr v θ ^ 2 ≤ ∑ θ, c.p θ * ∑ θ', c.P θ θ' * v θ' ^ 2 :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hj θ) (c.p_pos θ).le
    _ = ∑ θ, c.p θ * v θ ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ' _ => ?_
        rw [← c.stationary θ', Finset.sum_mul]
        exact Finset.sum_congr rfl fun θ _ => by ring

/-- `E_p[v - P v + E_p v] = E_p v`. -/
lemma meanR_affine (v : Θ → ℝ) :
    c.meanR (fun θ => v θ - c.opPr v θ + c.meanR v) = c.meanR v := by
  have h1 := c.meanR_opPr v
  simp only [meanR] at h1 ⊢
  rw [show (∑ θ, c.p θ * (v θ - c.opPr v θ + ∑ θ', c.p θ' * v θ')) =
      ∑ θ, c.p θ * v θ - ∑ θ, c.p θ * c.opPr v θ + (∑ θ, c.p θ) * ∑ θ', c.p θ' * v θ' by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring]
  rw [c.p_sum, h1]
  ring

/-- `E_p y ∈ [0, 1]` when `y` takes values in `[0, 1]`. -/
lemma meanR_mem_Icc {y : Θ → ℝ} (hy : ∀ θ, 0 ≤ y θ ∧ y θ ≤ 1) :
    0 ≤ c.meanR y ∧ c.meanR y ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (hy θ).1
  · calc c.meanR y = ∑ θ, c.p θ * y θ := rfl
      _ ≤ ∑ θ, c.p θ * 1 :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hy θ).2 (c.p_pos θ).le
      _ = 1 := by simp [c.p_sum]

/-- `y°` takes values in `[-1, 1]` and has mean zero. -/
lemma center_isCenteredUnit {y : Θ → ℝ} (hy : ∀ θ, 0 ≤ y θ ∧ y θ ≤ 1) :
    c.IsCenteredUnit (c.center y) := by
  obtain ⟨h0, h1⟩ := c.meanR_mem_Icc hy
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [center, abs_le]
    constructor <;> linarith [(hy θ).1, (hy θ).2]
  · simp only [meanR, center, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c.p_sum, one_mul]
    simp

/-- `Var_p y ≤ 1/4` for `y` with values in `[0, 1]`. -/
lemma var_le_quarter {y : Θ → ℝ} (hy : ∀ θ, 0 ≤ y θ ∧ y θ ≤ 1) : c.var y ≤ 1 / 4 := by
  -- `E_p (y - m)² ≤ E_p (y - 2 m y + m²) = m - m² ≤ 1/4`, with `m = E_p y`, because `y² ≤ y`.
  obtain ⟨h0, h1⟩ := c.meanR_mem_Icc hy
  set m := c.meanR y with hm
  have hsq : ∀ θ, c.p θ * (y θ - m) ^ 2 ≤ c.p θ * (y θ - 2 * m * y θ + m ^ 2) := by
    intro θ
    apply mul_le_mul_of_nonneg_left _ (c.p_pos θ).le
    nlinarith [(hy θ).1, (hy θ).2]
  have hsum : ∑ θ, c.p θ * (y θ - 2 * m * y θ + m ^ 2) =
      (1 - 2 * m) * ∑ θ, c.p θ * y θ + m ^ 2 * ∑ θ, c.p θ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun θ _ => by ring)
  have hmy : ∑ θ, c.p θ * y θ = m := rfl
  calc c.var y = ∑ θ, c.p θ * (y θ - m) ^ 2 := rfl
    _ ≤ ∑ θ, c.p θ * (y θ - 2 * m * y θ + m ^ 2) := Finset.sum_le_sum fun θ _ => hsq θ
    _ = (1 - 2 * m) * m + m ^ 2 * 1 := by rw [hsum, hmy, c.p_sum]
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg (m - 1 / 2)]


/-! ## The weighted space `L²(p)` of complex functions -/

/-- `⟨u, v⟩ = E_p[ū v]`. -/
def ip (u v : Θ → ℂ) : ℂ := ∑ θ, (c.p θ : ℂ) * (conj (u θ) * v θ)

/-- `‖u‖² = E_p |u|²`. -/
def nsq (u : Θ → ℂ) : ℝ := ∑ θ, c.p θ * ‖u θ‖ ^ 2

/-- `‖u‖ = (E_p |u|²)^{1/2}`. -/
def nrm (u : Θ → ℂ) : ℝ := Real.sqrt (c.nsq u)

/-- `E_p u` for a complex function `u`. -/
def meanC (u : Θ → ℂ) : ℂ := ∑ θ, (c.p θ : ℂ) * u θ

/-- `Π^⊥ u = u - E_p u`. -/
def cen (u : Θ → ℂ) : Θ → ℂ := fun θ => u θ - c.meanC u

lemma nsq_nonneg (u : Θ → ℂ) : 0 ≤ c.nsq u :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)

lemma nrm_nonneg (u : Θ → ℂ) : 0 ≤ c.nrm u := Real.sqrt_nonneg _

lemma nrm_sq (u : Θ → ℂ) : c.nrm u ^ 2 = c.nsq u := Real.sq_sqrt (c.nsq_nonneg u)

lemma nrm_zero : c.nrm (0 : Θ → ℂ) = 0 := by simp [nrm, nsq]

lemma eq_zero_of_nrm_eq_zero {u : Θ → ℂ} (h : c.nrm u = 0) : u = 0 := by
  have h2 : c.nsq u = 0 := by rw [← c.nrm_sq, h]; ring
  funext θ
  have hnn : ∀ θ, 0 ≤ c.p θ * ‖u θ‖ ^ 2 := fun θ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have h1 : c.p θ * ‖u θ‖ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (fun θ _ => hnn θ) (Finset.mem_univ θ)) (le_of_eq h2)
  have hp := c.p_pos θ
  have h3 : ‖u θ‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u θ‖]) (sq_nonneg _)
  have h4 : ‖u θ‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 h3
  simpa using h4

lemma nrm_one : c.nrm (fun _ => (1 : ℂ)) = 1 := by
  have h : c.nsq (fun _ => (1 : ℂ)) = 1 := by simp [nsq, c.p_sum]
  rw [nrm, h, Real.sqrt_one]

/-- Cauchy–Schwarz: `E_p[|u| |v|] ≤ ‖u‖ ‖v‖`. -/
lemma sum_norm_mul_le (u v : Θ → ℂ) :
    ∑ θ, c.p θ * (‖u θ‖ * ‖v θ‖) ≤ c.nrm u * c.nrm v := by
  have hcs := weighted_cauchy_schwarz Finset.univ c.p (fun θ => ‖u θ‖) (fun θ => ‖v θ‖)
    (fun θ _ => (c.p_pos θ).le)
  have hS : 0 ≤ ∑ θ, c.p θ * (‖u θ‖ * ‖v θ‖) := Finset.sum_nonneg fun θ _ =>
    mul_nonneg (c.p_pos θ).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have e : ∑ θ, c.p θ * (‖u θ‖ * ‖v θ‖) = ∑ θ, c.p θ * ‖u θ‖ * ‖v θ‖ :=
    Finset.sum_congr rfl fun θ _ => by ring
  rw [← Real.sqrt_sq hS, nrm, nrm, ← Real.sqrt_mul (c.nsq_nonneg u)]
  apply Real.sqrt_le_sqrt
  rw [e]
  exact hcs

lemma norm_ip_le (u v : Θ → ℂ) : ‖c.ip u v‖ ≤ c.nrm u * c.nrm v := by
  unfold ip
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (c.sum_norm_mul_le u v))
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (c.p_pos θ)]

lemma norm_bil_le (u v : Θ → ℂ) : ‖c.bil u v‖ ≤ c.nrm u * c.nrm v := by
  unfold bil
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (c.sum_norm_mul_le u v))
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c.p_pos θ)]

lemma re_ip_le (u v : Θ → ℂ) : (c.ip u v).re ≤ c.nrm u * c.nrm v :=
  (Complex.re_le_norm _).trans (c.norm_ip_le u v)

lemma ip_self (u : Θ → ℂ) : c.ip u u = (c.nsq u : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Complex.conj_mul']

lemma ip_sub_right (x u v : Θ → ℂ) : c.ip x (u - v) = c.ip x u - c.ip x v := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.sub_apply]; ring

lemma ip_smul_right (x : Θ → ℂ) (a : ℂ) (u : Θ → ℂ) : c.ip x (a • u) = a * c.ip x u := by
  unfold ip
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma ip_const (w : Θ → ℂ) (m : ℂ) : c.ip w (fun _ => m) = conj (c.meanC w) * m := by
  unfold ip meanC
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun θ _ => by rw [map_mul, Complex.conj_ofReal]; ring

lemma meanC_add (u v : Θ → ℂ) : c.meanC (u + v) = c.meanC u + c.meanC v := by
  unfold meanC
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.add_apply]; ring

lemma meanC_sub (u v : Θ → ℂ) : c.meanC (u - v) = c.meanC u - c.meanC v := by
  unfold meanC
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.sub_apply]; ring

lemma meanC_smul (a : ℂ) (u : Θ → ℂ) : c.meanC (a • u) = a * c.meanC u := by
  unfold meanC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma meanC_const (m : ℂ) : c.meanC (fun _ => m) = m := by
  unfold meanC
  rw [← Finset.sum_mul, show (∑ θ, (c.p θ : ℂ)) = 1 by exact_mod_cast c.p_sum, one_mul]

lemma meanC_zero : c.meanC (0 : Θ → ℂ) = 0 := by simp [meanC]

lemma cen_eq (u : Θ → ℂ) : c.cen u = u - fun _ => c.meanC u := by
  funext θ; simp [cen]

lemma meanC_cen (u : Θ → ℂ) : c.meanC (c.cen u) = 0 := by
  rw [c.cen_eq, c.meanC_sub, c.meanC_const, sub_self]

lemma cen_add (u v : Θ → ℂ) : c.cen (u + v) = c.cen u + c.cen v := by
  funext θ; simp only [cen, Pi.add_apply, c.meanC_add]; ring

lemma cen_sub (u v : Θ → ℂ) : c.cen (u - v) = c.cen u - c.cen v := by
  funext θ; simp only [cen, Pi.sub_apply, c.meanC_sub]; ring

lemma cen_smul (a : ℂ) (u : Θ → ℂ) : c.cen (a • u) = a • c.cen u := by
  funext θ; simp only [cen, Pi.smul_apply, smul_eq_mul, c.meanC_smul]; ring

lemma cen_const (m : ℂ) : c.cen (fun _ => m) = 0 := by
  funext θ; simp [cen, c.meanC_const]

lemma cen_of_meanC_eq_zero {x : Θ → ℂ} (hx : c.meanC x = 0) : c.cen x = x := by
  funext θ; simp [cen, hx]

/-- `v = (E_p v) 1 + Π^⊥ v`. -/
lemma decomp (v : Θ → ℂ) : v = (fun _ => c.meanC v) + c.cen v := by
  funext θ; simp [cen]

lemma ip_cen_of_meanC_eq_zero {x : Θ → ℂ} (hx : c.meanC x = 0) (v : Θ → ℂ) :
    c.ip x (c.cen v) = c.ip x v := by
  rw [c.cen_eq, c.ip_sub_right, c.ip_const, hx, map_zero, zero_mul, sub_zero]

lemma meanC_eq_bil (u : Θ → ℂ) : c.meanC u = c.bil (fun _ => 1) u := by
  unfold meanC bil
  exact Finset.sum_congr rfl fun θ _ => by ring

lemma bil_add_left (u v w : Θ → ℂ) : c.bil (u + v) w = c.bil u w + c.bil v w := by
  unfold bil
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.add_apply]; ring

lemma bil_sub_right (u v w : Θ → ℂ) : c.bil u (v - w) = c.bil u v - c.bil u w := by
  unfold bil
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.sub_apply]; ring

lemma bil_const_left (a : ℂ) (w : Θ → ℂ) : c.bil (fun _ => a) w = a * c.meanC w := by
  unfold bil meanC
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by ring

lemma nsq_add (u v : Θ → ℂ) :
    c.nsq (u + v) = c.nsq u + c.nsq v + 2 * (c.ip u v).re := by
  unfold nsq ip
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have h := Complex.normSq_add (u θ) (v θ)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have hre : ((c.p θ : ℂ) * (conj (u θ) * v θ)).re = c.p θ * (u θ * conj (v θ)).re := by
    rw [Complex.re_ofReal_mul, show conj (u θ) * v θ = conj (u θ * conj (v θ)) by
      rw [map_mul, Complex.conj_conj], Complex.conj_re]
  simp only [Pi.add_apply]
  rw [h, hre]
  ring

lemma nrm_add_le (u v : Θ → ℂ) : c.nrm (u + v) ≤ c.nrm u + c.nrm v := by
  rw [nrm, Real.sqrt_le_left (add_nonneg (c.nrm_nonneg u) (c.nrm_nonneg v)), c.nsq_add]
  have h := c.re_ip_le u v
  have hu := c.nrm_sq u
  have hv := c.nrm_sq v
  nlinarith

lemma nrm_smul (a : ℂ) (u : Θ → ℂ) : c.nrm (a • u) = ‖a‖ * c.nrm u := by
  have h : c.nsq (a • u) = ‖a‖ ^ 2 * c.nsq u := by
    unfold nsq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by rw [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
  rw [nrm, nrm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `‖m · u‖ ≤ M ‖u‖` when `|m| ≤ M`. -/
lemma nrm_mul_le {m : Θ → ℂ} {M : ℝ} (hm : ∀ θ, ‖m θ‖ ≤ M) (hM : 0 ≤ M) (u : Θ → ℂ) :
    c.nrm (fun θ => m θ * u θ) ≤ M * c.nrm u := by
  rw [nrm, nrm, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  apply Real.sqrt_le_sqrt
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [norm_mul]
  have h1 : ‖m θ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm θ) 2
  have h2 : 0 ≤ c.p θ * ‖u θ‖ ^ 2 := mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  nlinarith

lemma nrm_mul_eq {m : Θ → ℂ} (hm : ∀ θ, ‖m θ‖ = 1) (u : Θ → ℂ) :
    c.nrm (fun θ => m θ * u θ) = c.nrm u := by
  unfold nrm nsq
  congr 1
  exact Finset.sum_congr rfl fun θ _ => by rw [norm_mul, hm θ, one_mul]

lemma nsq_cen_le (u : Θ → ℂ) : c.nsq (c.cen u) ≤ c.nsq u := by
  have h := c.nsq_add (c.cen u) (fun _ => c.meanC u)
  have hsum : c.cen u + (fun _ => c.meanC u) = u := by funext θ; simp [cen]
  have hcross : (c.ip (c.cen u) (fun _ => c.meanC u)).re = 0 := by
    rw [c.ip_const, c.meanC_cen, map_zero, zero_mul, Complex.zero_re]
  rw [hsum, hcross] at h
  have := c.nsq_nonneg (fun _ => c.meanC u)
  linarith

lemma nrm_cen_le (u : Θ → ℂ) : c.nrm (c.cen u) ≤ c.nrm u :=
  Real.sqrt_le_sqrt (c.nsq_cen_le u)

/-! ## `P` and `𝖪_ω` on complex functions -/

lemma opP_one : c.opP (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext θ
  simp only [opP, mul_one]
  exact_mod_cast c.P_row θ

lemma nsq_opP_le (u : Θ → ℂ) : c.nsq (c.opP u) ≤ c.nsq u := by
  have hj : ∀ θ, ‖c.opP u θ‖ ^ 2 ≤ ∑ θ', c.P θ θ' * ‖u θ'‖ ^ 2 := by
    intro θ
    have h1 : ‖c.opP u θ‖ ≤ ∑ θ', c.P θ θ' * ‖u θ'‖ := by
      unfold opP
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun θ' _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (c.P_nonneg θ θ')]
    have h2 : (∑ θ', c.P θ θ' * ‖u θ'‖) ^ 2 ≤ ∑ θ', c.P θ θ' * ‖u θ'‖ ^ 2 := by
      have h := weighted_cauchy_schwarz Finset.univ (c.P θ) (fun _ => 1) (fun θ' => ‖u θ'‖)
        (fun θ' _ => c.P_nonneg θ θ')
      simp only [mul_one, one_pow, c.P_row, one_mul] at h
      exact h
    have h3 : ‖c.opP u θ‖ ^ 2 ≤ (∑ θ', c.P θ θ' * ‖u θ'‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  calc c.nsq (c.opP u) ≤ ∑ θ, c.p θ * ∑ θ', c.P θ θ' * ‖u θ'‖ ^ 2 :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hj θ) (c.p_pos θ).le
    _ = c.nsq u := by
        unfold nsq
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ' _ => ?_
        rw [← c.stationary θ', Finset.sum_mul]
        exact Finset.sum_congr rfl fun θ _ => by ring

lemma nrm_opP_le (u : Θ → ℂ) : c.nrm (c.opP u) ≤ c.nrm u := Real.sqrt_le_sqrt (c.nsq_opP_le u)

/-- The spectral gap for complex centred functions: `Re⟨x, P x⟩ ≤ (1 - γ) ‖x‖²`. -/
lemma re_ip_opP_le {x : Θ → ℂ} (hx : c.meanC x = 0) :
    (c.ip x (c.opP x)).re ≤ (1 - c.γ) * c.nsq x := by
  have ha : ∑ θ, c.p θ * (x θ).re = 0 := by
    have h := congrArg Complex.re hx
    simp only [meanC, Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at h
    exact h
  have hb : ∑ θ, c.p θ * (x θ).im = 0 := by
    have h := congrArg Complex.im hx
    simp only [meanC, Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] at h
    exact h
  have hga := c.gap_upper (fun θ => (x θ).re) ha
  have hgb := c.gap_upper (fun θ => (x θ).im) hb
  have hre : (c.ip x (c.opP x)).re =
      ∑ θ, c.p θ * (x θ).re * ∑ θ', c.P θ θ' * (x θ').re +
        ∑ θ, c.p θ * (x θ).im * ∑ θ', c.P θ θ' * (x θ').im := by
    unfold ip opP
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hn : c.nsq x = ∑ θ, c.p θ * (x θ).re ^ 2 + ∑ θ, c.p θ * (x θ).im ^ 2 := by
    unfold nsq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hre, hn]
  linarith

/-- `P` is symmetric for the bilinear form: `E_p[u · P v] = E_p[P u · v]`. -/
lemma bil_opP_symm (u v : Θ → ℂ) : c.bil u (c.opP v) = c.bil (c.opP u) v := by
  unfold bil opP
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : (c.p a : ℂ) * (c.P a b : ℂ) = (c.p b : ℂ) * (c.P b a : ℂ) := by
    exact_mod_cast c.reversible a b
  calc (c.p a : ℂ) * (u a * ((c.P a b : ℂ) * v b))
      = ((c.p a : ℂ) * (c.P a b : ℂ)) * u a * v b := by ring
    _ = ((c.p b : ℂ) * (c.P b a : ℂ)) * u a * v b := by rw [h]
    _ = (c.p b : ℂ) * ((c.P b a : ℂ) * u a * v b) := by ring

/-- `𝖪(r)` is symmetric for the bilinear form. -/
lemma bil_opK_symm (f : Θ → ℝ) (r : ℂ) (u v : Θ → ℂ) :
    c.bil u (c.opK f r v) = c.bil (c.opK f r u) v := by
  have h1 : c.bil u (c.opK f r v) =
      c.bil (fun θ => twist f r θ * u θ) (c.opP (fun θ => twist f r θ * v θ)) := by
    unfold bil opK
    exact Finset.sum_congr rfl fun θ _ => by ring
  have h2 : c.bil (c.opK f r u) v =
      c.bil (c.opP (fun θ => twist f r θ * u θ)) (fun θ => twist f r θ * v θ) := by
    unfold bil opK
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [h1, h2, c.bil_opP_symm]

lemma opK_add (f : Θ → ℝ) (r : ℂ) (u v : Θ → ℂ) :
    c.opK f r (u + v) = c.opK f r u + c.opK f r v := by
  funext θ
  simp only [opK, opP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma opK_sub (f : Θ → ℝ) (r : ℂ) (u v : Θ → ℂ) :
    c.opK f r (u - v) = c.opK f r u - c.opK f r v := by
  funext θ
  simp only [opK, opP, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma opK_smul (f : Θ → ℝ) (r : ℂ) (a : ℂ) (u : Θ → ℂ) :
    c.opK f r (a • u) = a • c.opK f r u := by
  funext θ
  simp only [opK, opP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ' _ => by ring

/-- `|χ_ω| = 1`. -/
lemma norm_twist (f : Θ → ℝ) (ω : ℝ) (θ : Θ) : ‖twist f ((ω : ℂ) * I) θ‖ = 1 := by
  unfold twist
  rw [show (ω : ℂ) * I * (f θ : ℂ) / 2 = ((ω * f θ / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `|χ_ω - 1| ≤ |ω| |f|`. -/
lemma norm_twist_sub_one {f : Θ → ℝ} (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) (θ : Θ) :
    ‖twist f ((ω : ℂ) * I) θ - 1‖ ≤ |ω| * |f θ| := by
  unfold twist
  have hx : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ = |ω| * |f θ| / 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    norm_num
  have hf1 := hf θ
  have h0 := abs_nonneg (f θ)
  have hω0 := abs_nonneg ω
  have h1 : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ ≤ 1 := by rw [hx]; nlinarith
  calc ‖Complex.exp ((ω : ℂ) * I * (f θ : ℂ) / 2) - 1‖
      ≤ 2 * ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ := Complex.norm_exp_sub_one_le h1
    _ = |ω| * |f θ| := by rw [hx]; ring

/-- `‖(𝖪_ω - P) u‖ ≤ 2|ω| ‖u‖`. -/
lemma nrm_opK_sub_opP_le {f : Θ → ℝ} (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1)
    (u : Θ → ℂ) :
    c.nrm (c.opK f ((ω : ℂ) * I) u - c.opP u) ≤ 2 * |ω| * c.nrm u := by
  have hdec : c.opK f ((ω : ℂ) * I) u - c.opP u =
      (fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
          c.opP (fun θ' => twist f ((ω : ℂ) * I) θ' * u θ') θ) +
        c.opP (fun θ' => (twist f ((ω : ℂ) * I) θ' - 1) * u θ') := by
    funext θ
    simp only [opK, opP, Pi.add_apply, Pi.sub_apply]
    rw [show (∑ θ', (c.P θ θ' : ℂ) * ((twist f ((ω : ℂ) * I) θ' - 1) * u θ')) =
        (∑ θ', (c.P θ θ' : ℂ) * (twist f ((ω : ℂ) * I) θ' * u θ')) -
          ∑ θ', (c.P θ θ' : ℂ) * u θ' by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun θ' _ => by ring]
    ring
  have hb : ∀ θ, ‖twist f ((ω : ℂ) * I) θ - 1‖ ≤ |ω| := fun θ =>
    (c.norm_twist_sub_one hf hω θ).trans (mul_le_of_le_one_right (abs_nonneg ω) (hf θ))
  have h1 : c.nrm (fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
      c.opP (fun θ' => twist f ((ω : ℂ) * I) θ' * u θ') θ) ≤ |ω| * c.nrm u := by
    refine (c.nrm_mul_le hb (abs_nonneg ω) _).trans ?_
    exact mul_le_mul_of_nonneg_left ((c.nrm_opP_le _).trans
      (le_of_eq (c.nrm_mul_eq (fun θ => c.norm_twist f ω θ) u))) (abs_nonneg ω)
  have h2 : c.nrm (c.opP (fun θ' => (twist f ((ω : ℂ) * I) θ' - 1) * u θ')) ≤ |ω| * c.nrm u :=
    (c.nrm_opP_le _).trans (c.nrm_mul_le hb (abs_nonneg ω) u)
  rw [hdec]
  have h3 := c.nrm_add_le (fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
      c.opP (fun θ' => twist f ((ω : ℂ) * I) θ' * u θ') θ)
    (c.opP (fun θ' => (twist f ((ω : ℂ) * I) θ' - 1) * u θ'))
  linarith

/-- Coercivity of `μ - 𝖪_ω` on centred functions: for `E_p x = 0`,
`(γ - |μ - 1| - 2|ω|) ‖x‖ ≤ ‖Π^⊥(μ x - 𝖪_ω x)‖`. -/
lemma coercive {f : Θ → ℝ} (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) (μ : ℂ)
    {x : Θ → ℂ} (hx : c.meanC x = 0) :
    (c.γ - ‖μ - 1‖ - 2 * |ω|) * c.nrm x ≤
      c.nrm (c.cen (μ • x - c.opK f ((ω : ℂ) * I) x)) := by
  have h1 : c.ip x (c.cen (μ • x - c.opK f ((ω : ℂ) * I) x)) =
      μ * (c.nsq x : ℂ) - c.ip x (c.opP x) -
        c.ip x (c.opK f ((ω : ℂ) * I) x - c.opP x) := by
    rw [c.ip_cen_of_meanC_eq_zero hx, c.ip_sub_right x (μ • x), c.ip_smul_right, c.ip_self,
      c.ip_sub_right x (c.opK f ((ω : ℂ) * I) x) (c.opP x)]
    ring
  have hE : (c.ip x (c.opK f ((ω : ℂ) * I) x - c.opP x)).re ≤ 2 * |ω| * c.nsq x := by
    calc _ ≤ c.nrm x * c.nrm (c.opK f ((ω : ℂ) * I) x - c.opP x) := c.re_ip_le _ _
      _ ≤ c.nrm x * (2 * |ω| * c.nrm x) :=
          mul_le_mul_of_nonneg_left (c.nrm_opK_sub_opP_le hf hω x) (c.nrm_nonneg x)
      _ = 2 * |ω| * c.nsq x := by rw [← c.nrm_sq]; ring
  have hμre : 1 - ‖μ - 1‖ ≤ μ.re := by
    have h := Complex.re_le_norm (1 - μ)
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at h
    linarith
  have hre : (c.γ - ‖μ - 1‖ - 2 * |ω|) * c.nsq x ≤
      (c.ip x (c.cen (μ • x - c.opK f ((ω : ℂ) * I) x))).re := by
    rw [h1, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hP := c.re_ip_opP_le hx
    have hN := c.nsq_nonneg x
    nlinarith
  have hcs := c.re_ip_le x (c.cen (μ • x - c.opK f ((ω : ℂ) * I) x))
  rcases eq_or_lt_of_le (c.nrm_nonneg x) with h0 | hpos
  · rw [← h0, mul_zero]; exact c.nrm_nonneg _
  · rw [← c.nrm_sq] at hre
    nlinarith

/-! ## The proof, step by step -/

variable (f : Θ → ℝ)

/-- The weight of the paths from `θ`: `pathFn 0 θ = e^{iω f(θ)}` and
`pathFn (k+1) θ = e^{iω f(θ)} ∑_θ' P θ θ' pathFn k θ'`. -/
def pathFn (ω : ℝ) : ℕ → Θ → ℂ
  | 0, θ => Complex.exp ((ω : ℂ) * I * (f θ : ℂ))
  | k + 1, θ => Complex.exp ((ω : ℂ) * I * (f θ : ℂ)) * ∑ θ', (c.P θ θ' : ℂ) * pathFn ω k θ'

/-- Summing over the first state: for every initial weight `g`,
`∑_x g(x_0) ∏ P(x_j, x_{j+1}) ∏ e^{iω f(x_j)} = ∑_θ g θ pathFn k θ`. -/
lemma pathSum (ω : ℝ) (k : ℕ) (g : Θ → ℂ) :
    ∑ x : Fin (k + 1) → Θ, g (x 0) * (c.pathWeight k x : ℂ) *
        ∏ j, Complex.exp ((ω : ℂ) * I * (f (x j) : ℂ)) =
      ∑ θ, g θ * c.pathFn f ω k θ := by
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
    trans ∑ x' : Fin (k + 1) → Θ, (g θ * Complex.exp ((ω : ℂ) * I * (f θ : ℂ))) *
        ((fun θ' => (c.P θ θ' : ℂ)) (x' 0) * (c.pathWeight k x' : ℂ) *
          ∏ j, Complex.exp ((ω : ℂ) * I * (f (x' j) : ℂ)))
    · refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [pathWeight, Fin.cons_zero, Fin.cons_one, Fin.tail_cons, Fin.cons_succ]
      push_cast
      ring
    · rw [← Finset.mul_sum, ih (fun θ' => (c.P θ θ' : ℂ))]
      simp only [pathFn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ' _ => by ring

/-- `pathFn k θ = χ_ω(θ) (𝖪_ω^k χ_ω)(θ)`. -/
lemma pathFn_eq (ω : ℝ) (k : ℕ) (θ : Θ) :
    c.pathFn f ω k θ =
      twist f (ω * I) θ * (c.opK f (ω * I))^[k] (twist f (ω * I)) θ := by
  induction k generalizing θ with
  | zero =>
    simp only [pathFn, Function.iterate_zero, id_eq, twist, ← Complex.exp_add]
    congr 1
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [pathFn, opK, opP, ih]
    rw [show Complex.exp ((ω : ℂ) * I * (f θ : ℂ)) = twist f (ω * I) θ * twist f (ω * I) θ by
      simp only [twist, ← Complex.exp_add]; congr 1; ring]
    ring

/-- The Markov property: `charFun f ω k = E_p[χ_ω · 𝖪_ω^k χ_ω]`, which the paper writes as
`⟨χ̄_ω, 𝖪_ω^{n-1} χ_ω⟩` with `n = k + 1`.

Proof plan: for a start `θ`, the sum over paths `x` with `x 0 = θ` of
`∏ P(x_j, x_{j+1}) ∏ χ_ω(x_j)²` equals `χ_ω(θ) (𝖪_ω^k χ_ω)(θ)`, by induction on `k`, splitting
the path as `Fin.cons θ x'` (`Fin.consEquiv`); then sum against `p`. -/
theorem charFun_eq_bil (ω : ℝ) (k : ℕ) :
    c.charFun f ω k =
      c.bil (twist f (ω * I)) ((c.opK f (ω * I))^[k] (twist f (ω * I))) := by
  rw [charFun]
  simp_rw [Finset.mul_sum, Complex.exp_sum]
  have hcast : ∀ x : Fin (k + 1) → Θ,
      ((c.p (x 0) * c.pathWeight k x : ℝ) : ℂ) * ∏ j, Complex.exp ((ω : ℂ) * I * (f (x j) : ℂ)) =
        (c.p (x 0) : ℂ) * (c.pathWeight k x : ℂ) *
          ∏ j, Complex.exp ((ω : ℂ) * I * (f (x j) : ℂ)) := fun x => by push_cast; ring
  simp_rw [hcast]
  rw [c.pathSum f ω k (fun θ => (c.p θ : ℂ))]
  unfold bil
  exact Finset.sum_congr rfl fun θ _ => by rw [c.pathFn_eq f ω k θ]


/-! ### The eigenvalue near one -/

lemma opKLin_apply (r : ℂ) (u : Θ → ℂ) : c.opKLin f r u = c.opK f r u := by
  simp only [opKLin, LinearMap.coe_mk, AddHom.coe_mk]

/-- `Π^⊥` as a linear map. -/
def cenLin : Module.End ℂ (Θ → ℂ) where
  toFun := c.cen
  map_add' := c.cen_add
  map_smul' a u := by simp only [RingHom.id_apply]; exact c.cen_smul a u

/-- `u ↦ (E_p u) 1` as a linear map. -/
def meanConstLin : Module.End ℂ (Θ → ℂ) where
  toFun u := fun _ => c.meanC u
  map_add' u v := by funext θ; simp only [c.meanC_add, Pi.add_apply]
  map_smul' a u := by
    funext θ; simp only [c.meanC_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- `x ↦ Π x + Π^⊥(μ - 𝖪_ω) Π^⊥ x`. -/
def Amu (ω : ℝ) (μ : ℂ) : Module.End ℂ (Θ → ℂ) :=
  c.meanConstLin + c.cenLin ∘ₗ (μ • c.cenLin - c.opKLin f ((ω : ℂ) * I) ∘ₗ c.cenLin)

lemma Amu_apply (ω : ℝ) (μ : ℂ) (x : Θ → ℂ) :
    c.Amu f ω μ x = (fun _ => c.meanC x) +
      c.cen (μ • c.cen x - c.opK f ((ω : ℂ) * I) (c.cen x)) := by
  simp only [Amu, cenLin, meanConstLin, opKLin, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]

lemma Amu_injective (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) : Function.Injective (c.Amu f ω μ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [c.Amu_apply] at hx
  have hm : c.meanC x = 0 := by
    have h := congrArg c.meanC hx
    rw [c.meanC_add, c.meanC_cen, add_zero, c.meanC_const, c.meanC_zero] at h
    exact h
  rw [hm, c.cen_of_meanC_eq_zero hm] at hx
  have hc : c.cen (μ • x - c.opK f ((ω : ℂ) * I) x) = 0 := by
    funext θ
    have h := congrFun hx θ
    simpa using h
  have hco := c.coercive hf hω μ hm
  rw [hc, c.nrm_zero] at hco
  have hk : 0 < c.γ - ‖μ - 1‖ - 2 * |ω| := by linarith
  exact c.eq_zero_of_nrm_eq_zero
    (le_antisymm (by nlinarith [c.nrm_nonneg x]) (c.nrm_nonneg x))

lemma exists_solution (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) {w : Θ → ℂ} (hw : c.meanC w = 0) :
    ∃ x, c.meanC x = 0 ∧ c.cen (μ • x - c.opK f ((ω : ℂ) * I) x) = w := by
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 (c.Amu_injective f hf hω hμ) w
  rw [c.Amu_apply] at hx
  have hm : c.meanC x = 0 := by
    have h := congrArg c.meanC hx
    rw [c.meanC_add, c.meanC_cen, add_zero, c.meanC_const, hw] at h
    exact h
  refine ⟨x, hm, ?_⟩
  rw [hm, c.cen_of_meanC_eq_zero hm] at hx
  funext θ
  have h := congrFun hx θ
  simpa using h

/-- The solution `x` with `E_p x = 0` of `Π^⊥(μ x - 𝖪_ω x) = w`, when it exists. -/
def resolv (ω : ℝ) (μ : ℂ) (w : Θ → ℂ) : Θ → ℂ :=
  Classical.epsilon fun x => c.meanC x = 0 ∧ c.cen (μ • x - c.opK f ((ω : ℂ) * I) x) = w

lemma resolv_spec (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) {w : Θ → ℂ} (hw : c.meanC w = 0) :
    c.meanC (c.resolv f ω μ w) = 0 ∧
      c.cen (μ • c.resolv f ω μ w - c.opK f ((ω : ℂ) * I) (c.resolv f ω μ w)) = w :=
  Classical.epsilon_spec (c.exists_solution f hf hω hμ hw)

lemma eq_resolv (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) {w : Θ → ℂ} (hw : c.meanC w = 0) {x : Θ → ℂ}
    (hx : c.meanC x = 0) (hxs : c.cen (μ • x - c.opK f ((ω : ℂ) * I) x) = w) :
    x = c.resolv f ω μ w := by
  obtain ⟨hm, hs⟩ := c.resolv_spec f hf hω hμ hw
  generalize c.resolv f ω μ w = y at hm hs ⊢
  have hd : c.meanC (x - y) = 0 := by rw [c.meanC_sub, hx, hm, sub_zero]
  have hc : c.cen (μ • (x - y) - c.opK f ((ω : ℂ) * I) (x - y)) = 0 := by
    rw [c.opK_sub, show μ • (x - y) - (c.opK f ((ω : ℂ) * I) x - c.opK f ((ω : ℂ) * I) y) =
        (μ • x - c.opK f ((ω : ℂ) * I) x) - (μ • y - c.opK f ((ω : ℂ) * I) y) by
      rw [smul_sub]; abel, c.cen_sub, hxs, hs, sub_self]
  have hco := c.coercive hf hω μ hd
  rw [hc, c.nrm_zero] at hco
  have hk : 0 < c.γ - ‖μ - 1‖ - 2 * |ω| := by linarith
  have hn : c.nrm (x - y) = 0 :=
    le_antisymm (by nlinarith [c.nrm_nonneg (x - y)]) (c.nrm_nonneg _)
  exact sub_eq_zero.1 (c.eq_zero_of_nrm_eq_zero hn)

lemma nrm_resolv_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) {w : Θ → ℂ} (hw : c.meanC w = 0) :
    (c.γ - ‖μ - 1‖ - 2 * |ω|) * c.nrm (c.resolv f ω μ w) ≤ c.nrm w := by
  obtain ⟨hm, hs⟩ := c.resolv_spec f hf hω hμ hw
  have h := c.coercive hf hω μ hm
  rwa [hs] at h

/-- `E_p[𝖪_ω 1]`. -/
def ka (ω : ℝ) : ℂ := c.meanC (c.opK f ((ω : ℂ) * I) (fun _ => 1))

/-- `Π^⊥ 𝖪_ω 1`. -/
def kc (ω : ℝ) : Θ → ℂ := c.cen (c.opK f ((ω : ℂ) * I) (fun _ => 1))

lemma meanC_kc (ω : ℝ) : c.meanC (c.kc f ω) = 0 := c.meanC_cen _

lemma opK_one_eq (ω : ℝ) :
    c.opK f ((ω : ℂ) * I) (fun _ => 1) = (fun _ => c.ka f ω) + c.kc f ω := c.decomp _

lemma nrm_K1_sub_one_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    c.nrm (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) ≤ 2 * |ω| := by
  have h := c.nrm_opK_sub_opP_le hf hω (fun _ => (1 : ℂ))
  rwa [c.opP_one, c.nrm_one, mul_one] at h

lemma nrm_kc_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    c.nrm (c.kc f ω) ≤ 2 * |ω| := by
  have h1 : c.kc f ω = c.cen (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) := by
    rw [c.cen_sub, c.cen_const, sub_zero]; rfl
  rw [h1]
  exact (c.nrm_cen_le _).trans (c.nrm_K1_sub_one_le f hf hω)

lemma norm_ka_sub_one_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    ‖c.ka f ω - 1‖ ≤ 2 * |ω| := by
  have h1 : c.ka f ω - 1 =
      c.bil (fun _ => 1) (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) := by
    rw [← c.meanC_eq_bil, c.meanC_sub, c.meanC_const]; rfl
  rw [h1]
  refine (c.norm_bil_le _ _).trans ?_
  rw [c.nrm_one, one_mul]
  exact c.nrm_K1_sub_one_le f hf hω

/-- The fixed-point map `F(μ) = E_p[𝖪_ω 1] + E_p[č x_μ]`, with `x_μ = resolv μ č`. -/
def Fmap (ω : ℝ) (μ : ℂ) : ℂ := c.ka f ω + c.bil (c.kc f ω) (c.resolv f ω μ (c.kc f ω))

lemma nrm_resolv_kc_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) :
    c.nrm (c.resolv f ω μ (c.kc f ω)) ≤ 2 * |ω| / (c.γ - ‖μ - 1‖ - 2 * |ω|) := by
  have hk : 0 < c.γ - ‖μ - 1‖ - 2 * |ω| := by linarith
  have hx := c.nrm_resolv_le f hf hω hμ (c.meanC_kc f ω)
  have hc := c.nrm_kc_le f hf hω
  rw [le_div_iff₀ hk]
  nlinarith [c.nrm_nonneg (c.resolv f ω μ (c.kc f ω))]

lemma norm_Fmap_sub_one_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ : ℂ}
    (hμ : ‖μ - 1‖ + 2 * |ω| < c.γ) :
    ‖c.Fmap f ω μ - 1‖ ≤ 2 * |ω| + 2 * |ω| * (2 * |ω| / (c.γ - ‖μ - 1‖ - 2 * |ω|)) := by
  have h1 : c.Fmap f ω μ - 1 =
      (c.ka f ω - 1) + c.bil (c.kc f ω) (c.resolv f ω μ (c.kc f ω)) := by
    unfold Fmap; ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (c.norm_ka_sub_one_le f hf hω) ?_)
  refine (c.norm_bil_le _ _).trans ?_
  exact mul_le_mul (c.nrm_kc_le f hf hω) (c.nrm_resolv_kc_le f hf hω hμ) (c.nrm_nonneg _)
    (by positivity)

lemma norm_Fmap_sub_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) {μ₁ μ₂ : ℂ}
    (h₁ : ‖μ₁ - 1‖ + 2 * |ω| < c.γ) (h₂ : ‖μ₂ - 1‖ + 2 * |ω| < c.γ) :
    ‖c.Fmap f ω μ₁ - c.Fmap f ω μ₂‖ ≤ 2 * |ω| / (c.γ - ‖μ₁ - 1‖ - 2 * |ω|) *
      (2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) * ‖μ₁ - μ₂‖) := by
  obtain ⟨hm₁, hs₁⟩ := c.resolv_spec f hf hω h₁ (c.meanC_kc f ω)
  obtain ⟨hm₂, hs₂⟩ := c.resolv_spec f hf hω h₂ (c.meanC_kc f ω)
  have hx₂ := c.nrm_resolv_kc_le f hf hω h₂
  have hk₁ : 0 < c.γ - ‖μ₁ - 1‖ - 2 * |ω| := by linarith
  have hF : c.Fmap f ω μ₁ - c.Fmap f ω μ₂ =
      c.bil (c.kc f ω) (c.resolv f ω μ₁ (c.kc f ω) - c.resolv f ω μ₂ (c.kc f ω)) := by
    unfold Fmap; rw [c.bil_sub_right]; ring
  generalize c.resolv f ω μ₁ (c.kc f ω) = x₁ at hm₁ hs₁ hF
  generalize c.resolv f ω μ₂ (c.kc f ω) = x₂ at hm₂ hs₂ hx₂ hF
  have hd : c.meanC (x₁ - x₂) = 0 := by rw [c.meanC_sub, hm₁, hm₂, sub_zero]
  have hcd : c.cen (μ₁ • (x₁ - x₂) - c.opK f ((ω : ℂ) * I) (x₁ - x₂)) = (μ₂ - μ₁) • x₂ := by
    rw [c.opK_sub, show μ₁ • (x₁ - x₂) - (c.opK f ((ω : ℂ) * I) x₁ - c.opK f ((ω : ℂ) * I) x₂) =
        (μ₁ • x₁ - c.opK f ((ω : ℂ) * I) x₁) - (μ₂ • x₂ - c.opK f ((ω : ℂ) * I) x₂) +
          (μ₂ - μ₁) • x₂ by rw [smul_sub, sub_smul]; abel,
      c.cen_add, c.cen_sub, hs₁, hs₂, sub_self, zero_add, c.cen_smul,
      c.cen_of_meanC_eq_zero hm₂]
  have hco := c.coercive hf hω μ₁ hd
  rw [hcd, c.nrm_smul, norm_sub_rev μ₂ μ₁] at hco
  have hdiff : c.nrm (x₁ - x₂) ≤
      2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) * ‖μ₁ - μ₂‖ / (c.γ - ‖μ₁ - 1‖ - 2 * |ω|) := by
    rw [le_div_iff₀ hk₁]
    have h := mul_le_mul_of_nonneg_left hx₂ (norm_nonneg (μ₁ - μ₂))
    nlinarith [c.nrm_nonneg (x₁ - x₂)]
  rw [hF]
  refine (c.norm_bil_le _ _).trans ?_
  calc c.nrm (c.kc f ω) * c.nrm (x₁ - x₂)
      ≤ 2 * |ω| * (2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) * ‖μ₁ - μ₂‖ /
          (c.γ - ‖μ₁ - 1‖ - 2 * |ω|)) :=
        mul_le_mul (c.nrm_kc_le f hf hω) hdiff (c.nrm_nonneg _) (by positivity)
    _ = 2 * |ω| / (c.γ - ‖μ₁ - 1‖ - 2 * |ω|) *
          (2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) * ‖μ₁ - μ₂‖) := by ring

/-- For `|μ - 1| < γ/2` and `|ω| ≤ γ/16`, `|F(μ) - 1| ≤ γ/6`. -/
lemma Fmap_mem (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) {μ : ℂ}
    (hμ : ‖μ - 1‖ < c.γ / 2) : ‖c.Fmap f ω μ - 1‖ ≤ c.γ / 6 := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hμ' : ‖μ - 1‖ + 2 * |ω| < c.γ := by linarith
  have hk : 3 * c.γ / 8 ≤ c.γ - ‖μ - 1‖ - 2 * |ω| := by linarith
  have hq : 2 * |ω| / (c.γ - ‖μ - 1‖ - 2 * |ω|) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc ‖c.Fmap f ω μ - 1‖ ≤ 2 * |ω| + 2 * |ω| * (2 * |ω| / (c.γ - ‖μ - 1‖ - 2 * |ω|)) :=
        c.norm_Fmap_sub_one_le f hf hω1 hμ'
    _ ≤ 2 * |ω| + 2 * |ω| * (1 / 3) := by
        have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * |ω|)
        linarith
    _ ≤ c.γ / 6 := by linarith

/-- On the disk `|μ - 1| ≤ γ/4`, `F` is Lipschitz with constant `1/2`. -/
lemma Fmap_lipschitz (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) {μ₁ μ₂ : ℂ}
    (h₁ : ‖μ₁ - 1‖ ≤ c.γ / 4) (h₂ : ‖μ₂ - 1‖ ≤ c.γ / 4) :
    ‖c.Fmap f ω μ₁ - c.Fmap f ω μ₂‖ ≤ 1 / 2 * ‖μ₁ - μ₂‖ := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have h₁' : ‖μ₁ - 1‖ + 2 * |ω| < c.γ := by linarith
  have h₂' : ‖μ₂ - 1‖ + 2 * |ω| < c.γ := by linarith
  have hA : 2 * |ω| / (c.γ - ‖μ₁ - 1‖ - 2 * |ω|) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hB : 2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hB0 : 0 ≤ 2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) :=
    div_nonneg (by positivity) (by linarith)
  have hn := norm_nonneg (μ₁ - μ₂)
  calc ‖c.Fmap f ω μ₁ - c.Fmap f ω μ₂‖
      ≤ 2 * |ω| / (c.γ - ‖μ₁ - 1‖ - 2 * |ω|) *
          (2 * |ω| / (c.γ - ‖μ₂ - 1‖ - 2 * |ω|) * ‖μ₁ - μ₂‖) :=
        c.norm_Fmap_sub_le f hf hω1 h₁' h₂'
    _ ≤ 1 / 5 * (1 / 5 * ‖μ₁ - μ₂‖) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_right hB hn) (mul_nonneg hB0 hn) (by norm_num)
    _ ≤ 1 / 2 * ‖μ₁ - μ₂‖ := by nlinarith

lemma mem_disk_iff (μ : ℂ) : μ ∈ Metric.closedBall (1 : ℂ) (c.γ / 4) ↔ ‖μ - 1‖ ≤ c.γ / 4 := by
  rw [Metric.mem_closedBall, dist_eq_norm]

/-- `F` on the closed disk `|μ - 1| ≤ γ/4`. -/
def gmap (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    Metric.closedBall (1 : ℂ) (c.γ / 4) → Metric.closedBall (1 : ℂ) (c.γ / 4) :=
  fun μ => ⟨c.Fmap f ω μ, by
    rw [c.mem_disk_iff]
    have hμ : ‖(μ : ℂ) - 1‖ < c.γ / 2 := by
      have := (c.mem_disk_iff (μ : ℂ)).1 μ.2
      linarith [c.γ_pos]
    have := c.Fmap_mem f hf hω hμ
    linarith [c.γ_pos]⟩

lemma gmap_contracting (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    ContractingWith (1 / 2) (c.gmap f hf hω) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ => ?_⟩
  have h₁ := (c.mem_disk_iff (μ₁ : ℂ)).1 μ₁.2
  have h₂ := (c.mem_disk_iff (μ₂ : ℂ)).1 μ₂.2
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have h := c.Fmap_lipschitz f hf hω h₁ h₂
  have e : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [e]
  exact h

/-- The eigenvalue `λ_ω` of `𝖪_ω` near one: the fixed point of `F` on `|μ - 1| ≤ γ/4`. -/
def eig (hf : c.IsCenteredUnit f) (_hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) : ℂ :=
  haveI : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
  haveI : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
    ⟨⟨1, Metric.mem_closedBall_self (by linarith [c.γ_pos])⟩⟩
  ((ContractingWith.fixedPoint (c.gmap f hf.1 hω) (c.gmap_contracting f hf.1 hω) :
    Metric.closedBall (1 : ℂ) (c.γ / 4)) : ℂ)

lemma eig_mem (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    ‖c.eig f hf hV hω - 1‖ ≤ c.γ / 4 := by
  haveI : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
  haveI : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
    ⟨⟨1, Metric.mem_closedBall_self (by linarith [c.γ_pos])⟩⟩
  exact (c.mem_disk_iff _).1
    (ContractingWith.fixedPoint (c.gmap f hf.1 hω) (c.gmap_contracting f hf.1 hω)).2

lemma Fmap_eig (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.Fmap f ω (c.eig f hf hV hω) = c.eig f hf hV hω := by
  haveI : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
  haveI : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
    ⟨⟨1, Metric.mem_closedBall_self (by linarith [c.γ_pos])⟩⟩
  have h : c.gmap f hf.1 hω
      (ContractingWith.fixedPoint (c.gmap f hf.1 hω) (c.gmap_contracting f hf.1 hω)) =
      ContractingWith.fixedPoint (c.gmap f hf.1 hω) (c.gmap_contracting f hf.1 hω) :=
    ContractingWith.fixedPoint_isFixedPt (c.gmap_contracting f hf.1 hω)
  exact congrArg Subtype.val h

/-- From a solution `ψ` of the two block equations to an eigenvector `1 + ψ`. -/
lemma eigvec_of {ω : ℝ} {μ : ℂ} {ψ : Θ → ℂ} (hψ : c.meanC ψ = 0)
    (hs : c.cen (μ • ψ - c.opK f ((ω : ℂ) * I) ψ) = c.kc f ω)
    (hμ : μ = c.ka f ω + c.bil (c.kc f ω) ψ) :
    c.opK f ((ω : ℂ) * I) ((fun _ => 1) + ψ) = μ • ((fun _ => 1) + ψ) := by
  have hK := c.opK_add f ((ω : ℂ) * I) (fun _ => 1) ψ
  have e1 : c.meanC (c.opK f ((ω : ℂ) * I) ψ) = c.bil (c.kc f ω) ψ := by
    rw [c.meanC_eq_bil, c.bil_opK_symm, c.opK_one_eq f ω, c.bil_add_left, c.bil_const_left, hψ,
      mul_zero, zero_add]
  have hmean : c.meanC (c.opK f ((ω : ℂ) * I) ((fun _ => 1) + ψ)) = μ := by
    rw [hK, c.meanC_add, e1, hμ]
    rfl
  have h2 : c.cen (c.opK f ((ω : ℂ) * I) ψ) = μ • ψ - c.kc f ω := by
    have h := hs
    rw [c.cen_sub, c.cen_smul, c.cen_of_meanC_eq_zero hψ] at h
    rw [← h]
    abel
  have hcen : c.cen (c.opK f ((ω : ℂ) * I) ((fun _ => 1) + ψ)) = μ • ψ := by
    rw [hK, c.cen_add, h2]
    change c.kc f ω + (μ • ψ - c.kc f ω) = μ • ψ
    abel
  rw [c.decomp (c.opK f ((ω : ℂ) * I) ((fun _ => 1) + ψ)), hmean, hcen]
  funext θ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `λ_ω` is an eigenvalue of `𝖪_ω` with `|λ_ω - 1| ≤ γ/4`, and it is the only eigenvalue within
`γ/2` of one. -/
theorem eig_props (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    Module.End.HasEigenvalue (c.opKLin f (ω * I)) (c.eig f hf hV hω) ∧
      ‖c.eig f hf hV hω - 1‖ ≤ c.γ / 4 ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin f (ω * I)) μ → ‖μ - 1‖ < c.γ / 2 →
        μ = c.eig f hf hV hω := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hmem := c.eig_mem f hf hV hω
  have hadm : ‖c.eig f hf hV hω - 1‖ + 2 * |ω| < c.γ := by linarith
  refine ⟨?_, hmem, ?_⟩
  · -- the eigenvector `1 + ψ`
    obtain ⟨hψ, hs⟩ := c.resolv_spec f hf.1 hω1 hadm (c.meanC_kc f ω)
    have hvec := c.eigvec_of f hψ hs (c.Fmap_eig f hf hV hω).symm
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := (fun _ => 1) + c.resolv f ω (c.eig f hf hV hω) (c.kc f ω))
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, c.opKLin_apply]
      exact hvec
    · intro h0
      have h := congrArg c.meanC h0
      rw [c.meanC_add, c.meanC_const, hψ, c.meanC_zero] at h
      norm_num at h
  · -- uniqueness within `γ/2`
    intro μ hμ hμ1
    have hadmμ : ‖μ - 1‖ + 2 * |ω| < c.γ := by linarith
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have hKu : c.opK f ((ω : ℂ) * I) u = μ • u := by
      have h := Module.End.mem_eigenspace_iff.1 hu.1
      rwa [c.opKLin_apply] at h
    have hmu : c.meanC u ≠ 0 := by
      intro hm
      have hc : c.cen (μ • u - c.opK f ((ω : ℂ) * I) u) = 0 := by
        rw [hKu, sub_self, c.cen_of_meanC_eq_zero c.meanC_zero]
      have hco := c.coercive hf.1 hω1 μ hm
      rw [hc, c.nrm_zero] at hco
      have hk : 0 < c.γ - ‖μ - 1‖ - 2 * |ω| := by linarith
      exact hu.2 (c.eq_zero_of_nrm_eq_zero
        (le_antisymm (by nlinarith [c.nrm_nonneg u]) (c.nrm_nonneg u)))
    -- normalize: `v = u / E_p u` has `E_p v = 1`; write `v = 1 + ψ`
    have hmv : c.meanC ((c.meanC u)⁻¹ • u) = 1 := by
      rw [c.meanC_smul, inv_mul_cancel₀ hmu]
    have hKv : c.opK f ((ω : ℂ) * I) ((c.meanC u)⁻¹ • u) = μ • ((c.meanC u)⁻¹ • u) := by
      rw [c.opK_smul, hKu, smul_comm]
    generalize (c.meanC u)⁻¹ • u = v at hmv hKv
    have hψ : c.meanC (c.cen v) = 0 := c.meanC_cen v
    have hvψ : v = (fun _ => 1) + c.cen v := by
      have h := c.decomp v
      rwa [hmv] at h
    have hK : c.opK f ((ω : ℂ) * I) v =
        c.opK f ((ω : ℂ) * I) (fun _ => 1) + c.opK f ((ω : ℂ) * I) (c.cen v) := by
      conv_lhs => rw [hvψ]
      exact c.opK_add f _ _ _
    have hs : c.cen (μ • c.cen v - c.opK f ((ω : ℂ) * I) (c.cen v)) = c.kc f ω := by
      have h1 : c.cen (c.opK f ((ω : ℂ) * I) v) = μ • c.cen v := by rw [hKv, c.cen_smul]
      have h2 : c.cen (c.opK f ((ω : ℂ) * I) v) =
          c.kc f ω + c.cen (c.opK f ((ω : ℂ) * I) (c.cen v)) := by
        rw [hK, c.cen_add]; rfl
      rw [c.cen_sub, c.cen_smul, c.cen_of_meanC_eq_zero hψ]
      have h3 : c.kc f ω + c.cen (c.opK f ((ω : ℂ) * I) (c.cen v)) = μ • c.cen v :=
        h2.symm.trans h1
      rw [← h3]
      abel
    have hmean : μ = c.ka f ω + c.bil (c.kc f ω) (c.cen v) := by
      have h1 : c.meanC (c.opK f ((ω : ℂ) * I) v) = μ := by
        rw [hKv, c.meanC_smul, hmv, mul_one]
      have e1 : c.meanC (c.opK f ((ω : ℂ) * I) (c.cen v)) = c.bil (c.kc f ω) (c.cen v) := by
        rw [c.meanC_eq_bil, c.bil_opK_symm, c.opK_one_eq f ω, c.bil_add_left, c.bil_const_left,
          hψ, mul_zero, zero_add]
      rw [hK, c.meanC_add, e1] at h1
      rw [← h1]
      rfl
    have hres : c.cen v = c.resolv f ω μ (c.kc f ω) :=
      c.eq_resolv f hf.1 hω1 hadmμ (c.meanC_kc f ω) hψ hs
    have hfix : c.Fmap f ω μ = μ := by
      unfold Fmap
      rw [← hres]
      exact hmean.symm
    have hmemμ : ‖μ - 1‖ ≤ c.γ / 4 := by
      have h := c.Fmap_mem f hf.1 hω hμ1
      rw [hfix] at h
      linarith
    haveI : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
    haveI : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
      ⟨⟨1, Metric.mem_closedBall_self (by linarith)⟩⟩
    have hfp : Function.IsFixedPt (c.gmap f hf.1 hω) ⟨μ, (c.mem_disk_iff μ).2 hmemμ⟩ :=
      Subtype.ext hfix
    exact congrArg Subtype.val
      (ContractingWith.fixedPoint_unique (c.gmap_contracting f hf.1 hω) hfp)

/-! ### Steps that involve `σ_P²`, through the fundamental matrix -/

section Fundamental

variable [DecidableEq Θ]

/-- `Id - P + Π`, where `Π` maps a function to its mean. -/
def Amat : Matrix Θ Θ ℝ := 1 - Matrix.of c.P + Matrix.of (fun _ θ' => c.p θ')

/-- The fundamental matrix `𝔉 = (Id - P + Π)⁻¹`. -/
def fundamental : Matrix Θ Θ ℝ := c.Amat⁻¹

/-- `⟨f, (2𝔉 - Id) f⟩`; for a centred `f` this is the paper's `σ_P²(f)`. -/
def sigma2 (f : Θ → ℝ) : ℝ :=
  ∑ θ, c.p θ * f θ * Matrix.mulVec ((2 : ℝ) • c.fundamental - 1) f θ

/-- `σ_y² = σ_P²(y) = ⟨y°, (2𝔉 - Id) y°⟩`. -/
def asympVar (y : Θ → ℝ) : ℝ := c.sigma2 (c.center y)

/-- `(Id - P + Π) v = v - P v + E_p v`. -/
lemma Amat_mulVec (v : Θ → ℝ) (θ : Θ) :
    Matrix.mulVec c.Amat v θ = v θ - c.opPr v θ + c.meanR v := by
  simp [Amat, Matrix.mulVec, dotProduct, Matrix.one_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, opPr, meanR]

/-- `Id - P + Π` is injective: by the spectral gap, `v = P v` with `E_p v = 0` forces `v = 0`. -/
lemma Amat_injective {v : Θ → ℝ} (hv : Matrix.mulVec c.Amat v = 0) : v = 0 := by
  have h : ∀ θ, v θ - c.opPr v θ + c.meanR v = 0 := fun θ => by
    have hθ := congrFun hv θ
    rw [c.Amat_mulVec] at hθ
    simpa using hθ
  have hm : c.meanR v = 0 := by
    have e := c.meanR_affine v
    have e0 : c.meanR (fun θ => v θ - c.opPr v θ + c.meanR v) = 0 := by
      rw [show (fun θ => v θ - c.opPr v θ + c.meanR v) = fun _ => (0 : ℝ) from funext h]
      simp [meanR]
    linarith
  have hP : ∀ θ, c.opPr v θ = v θ := fun θ => by linarith [h θ]
  have hg := c.gap_upper v hm
  have hs : ∑ θ, c.p θ * v θ * ∑ θ', c.P θ θ' * v θ' = ∑ θ, c.p θ * v θ ^ 2 :=
    Finset.sum_congr rfl fun θ _ => by
      rw [show (∑ θ', c.P θ θ' * v θ') = c.opPr v θ from rfl, hP θ]
      ring
  rw [hs] at hg
  have hnn : ∀ θ, 0 ≤ c.p θ * v θ ^ 2 := fun θ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hS : 0 ≤ ∑ θ, c.p θ * v θ ^ 2 := Finset.sum_nonneg fun θ _ => hnn θ
  have hγ := c.γ_pos
  have h0 : ∑ θ, c.p θ * v θ ^ 2 ≤ 0 := by nlinarith
  funext θ
  have h1 : c.p θ * v θ ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (fun θ _ => hnn θ) (Finset.mem_univ θ)) h0
  have hp := c.p_pos θ
  have h2 : v θ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (v θ)]) (sq_nonneg _)
  change v θ = 0
  exact (pow_eq_zero_iff two_ne_zero).1 h2

lemma isUnit_det_Amat : IsUnit c.Amat.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv0 (c.Amat_injective hv)

lemma Amat_mulVec_fundamental (g : Θ → ℝ) :
    Matrix.mulVec c.Amat (Matrix.mulVec c.fundamental g) = g := by
  rw [Matrix.mulVec_mulVec, fundamental, Matrix.mul_nonsing_inv _ c.isUnit_det_Amat,
    Matrix.one_mulVec]

/-- For `E_p g = 0`, `h = 𝔉 g` has `E_p h = 0` and `h - P h = g`. -/
lemma fundamental_spec {g : Θ → ℝ} (hg : c.meanR g = 0) :
    c.meanR (Matrix.mulVec c.fundamental g) = 0 ∧
      ∀ θ, Matrix.mulVec c.fundamental g θ - c.opPr (Matrix.mulVec c.fundamental g) θ = g θ := by
  set h := Matrix.mulVec c.fundamental g with hh
  have hpt : ∀ θ, h θ - c.opPr h θ + c.meanR h = g θ := fun θ => by
    rw [← c.Amat_mulVec, hh, c.Amat_mulVec_fundamental]
  have hm : c.meanR h = 0 := by
    have e := c.meanR_affine h
    have e2 : c.meanR (fun θ => h θ - c.opPr h θ + c.meanR h) = c.meanR g :=
      congrArg c.meanR (funext hpt)
    linarith
  exact ⟨hm, fun θ => by linarith [hpt θ]⟩

/-- `σ_P²(f) = 2 E_p[f · 𝔉 f] - E_p f²`. -/
lemma sigma2_eq (f : Θ → ℝ) :
    c.sigma2 f = 2 * ∑ θ, c.p θ * f θ * Matrix.mulVec c.fundamental f θ - c.vr f := by
  unfold sigma2 vr
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun θ _ => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- For centred `f`, `σ_P²(f) = ‖h‖² - ‖P h‖²` with `h = 𝔉 f`. -/
lemma sigma2_eq_norm_sub {f : Θ → ℝ} (hf0 : c.meanR f = 0) :
    c.sigma2 f = c.vr (Matrix.mulVec c.fundamental f) -
      c.vr (c.opPr (Matrix.mulVec c.fundamental f)) := by
  obtain ⟨-, hfh⟩ := c.fundamental_spec hf0
  rw [c.sigma2_eq]
  set h := Matrix.mulVec c.fundamental f
  have hf' : ∀ θ, f θ = h θ - c.opPr h θ := fun θ => (hfh θ).symm
  have hsym := c.sum_mul_opPr_symm h h
  unfold vr
  simp only [hf']
  have e1 : ∑ θ, c.p θ * (h θ - c.opPr h θ) * h θ =
      ∑ θ, c.p θ * h θ ^ 2 - ∑ θ, c.p θ * c.opPr h θ * h θ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have e2 : ∑ θ, c.p θ * (h θ - c.opPr h θ) ^ 2 =
      ∑ θ, c.p θ * h θ ^ 2 - 2 * ∑ θ, c.p θ * h θ * c.opPr h θ +
        ∑ θ, c.p θ * c.opPr h θ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [e1, e2, hsym]
  ring

/-- `σ_P²(f) ≥ 0`.

Proof plan: on centred functions `𝔉 = (Id - P)⁻¹` and `2𝔉 - Id = (Id + P)(Id - P)⁻¹`, whose
quadratic form is nonnegative because `Id + P ≥ 0` and `Id - P > 0` commute. -/
theorem sigma2_nonneg (hf : c.IsCenteredUnit f) : 0 ≤ c.sigma2 f := by
  rw [c.sigma2_eq_norm_sub hf.2]
  have h := c.sum_sq_opPr_le (Matrix.mulVec c.fundamental f)
  unfold vr
  linarith

/-- `σ_P²(f) + E_p f² ≤ 1 / (2 γ)` (from `σ² ≤ c₊ V`, Lemma F.1(a), and `V ≤ 1/4`).

Proof plan: `𝔉 ≤ γ⁻¹` on centred functions gives `σ² ≤ (2/γ - 1) V`, and `V = E_p f² ≤ 1/4`
for `f = y°` with `y ∈ [0, 1]`; the hypothesis used is `|f| ≤ 1`, so the bound here is stated
with `E_p f² ≤ 1/4` as an extra hypothesis. -/
theorem sigma2_add_vr_le (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) :
    c.sigma2 f + c.vr f ≤ 1 / (2 * c.γ) := by
  obtain ⟨hm, hfh⟩ := c.fundamental_spec hf.2
  rw [c.sigma2_eq]
  set h := Matrix.mulVec c.fundamental f
  set S := ∑ θ, c.p θ * f θ * h θ with hS
  set H := ∑ θ, c.p θ * h θ ^ 2 with hH
  have hγ := c.γ_pos
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  -- `γ ‖h‖² ≤ ⟨f, h⟩`, from the spectral gap and `f = h - P h`
  have hlow : c.γ * H ≤ S := by
    have hgap := c.gap_upper h hm
    have e : S = H - ∑ θ, c.p θ * h θ * ∑ θ', c.P θ θ' * h θ' := by
      rw [hS, hH, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← hfh θ]
      simp only [opPr]
      ring
    rw [e]
    linarith
  -- Cauchy–Schwarz: `⟨f, h⟩² ≤ ‖f‖² ‖h‖²`
  have hcs : S ^ 2 ≤ c.vr f * H :=
    weighted_cauchy_schwarz Finset.univ c.p f h (fun θ _ => (c.p_pos θ).le)
  have key : c.γ * S ≤ c.vr f := by
    rcases le_or_gt S 0 with h0 | h0
    · nlinarith
    · have h1 : S * (c.γ * S) ≤ S * c.vr f := by
        calc S * (c.γ * S) = c.γ * S ^ 2 := by ring
          _ ≤ c.γ * (c.vr f * H) := mul_le_mul_of_nonneg_left hcs hγ.le
          _ = (c.γ * H) * c.vr f := by ring
          _ ≤ S * c.vr f := mul_le_mul_of_nonneg_right hlow hV0
      exact le_of_mul_le_mul_left h1 h0
  have h2 : 2 * S ≤ 1 / (2 * c.γ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Lemma F.3(i): `|λ_ω - 1 + σ² ω²/2| ≤ 1000 (σ² + V) |ω|³ / γ`.

Proof plan (a direct expansion of the fixed-point equation at `r = iω`):
`λ - 1 = (E_p[𝖪_ω 1] - 1) + E_p[c (λ - D)⁻¹ c]`.
* With `χ̃ = (iω/2) f + O(ω² f²)`, `E_p[𝖪_ω 1] - 1 = -(ω²/4)(V + ⟨f, P f⟩) + O(|ω|³ V)`, and
  `c = (iω/2)(Id + P) f + e` with `‖e‖ = O(ω² V^{1/2})`.
* With `R₀ = (Id - P)⁻¹` on centred functions (`𝔉` there) and `g = (Id + P) f`, the resolvent
  identity `(λ - D)⁻¹ - R₀ = (λ - D)⁻¹ E R₀`, with `‖E‖ ≤ |λ - 1| + ‖𝖪_ω - P‖ = O(|ω|)`, and the
  quadratic-form bound give `E_p[c (λ - D)⁻¹ c] = -(ω²/4) ⟨g, R₀ g⟩ + O((σ² + V) |ω|³ / γ)`;
  here `⟨g, R₀ g⟩ ≤ 2σ²`.
* `V + ⟨f, P f⟩ + ⟨g, R₀ g⟩ = 2σ²` exactly (with `h = 𝔉 f`: `R₀ g = 2h - f`). -/
theorem eig_cubic (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    ‖c.eig f hf hV hω - 1 + (c.sigma2 f : ℂ) * (ω : ℂ) ^ 2 / 2‖ ≤
      1000 * (c.sigma2 f + c.vr f) * |ω| ^ 3 / c.γ := by
  sorry

/-- `λ_ω` is a simple eigenvalue: its generalized eigenspace is one-dimensional.

Proof plan: the eigenvectors of `λ_ω` normalized by `E_p φ = 1` are unique (`eig_props`), the
bilinear complement `{v : E_p[φ v] = 0}` is invariant under `𝖪_ω` (bilinear symmetry of `𝖪_ω`),
does not contain `φ` (`E_p φ² ≠ 0`), and `𝖪_ω - λ_ω` is injective on it. -/
theorem eig_simple (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    Module.finrank ℂ
      (Module.End.maxGenEigenspace (c.opKLin f (ω * I)) (c.eig f hf hV hω)) = 1 := by
  sorry

/-- The decomposition of the characteristic function, with Lemma F.3(ii) and (iii).

Proof plan: with `φ` the eigenvector of `λ_ω` and `Π_ω v = (E_p[φ v] / E_p[φ²]) φ`, take
`a = E_p[χ_ω Π_ω χ_ω]` and `b_k = E_p[χ_ω 𝖪_ω^k (Id - Π_ω) χ_ω]`. Then (ii) follows from
`φ = 1 + ψ` with `‖ψ‖ ≤ C |ω| V^{1/2} / γ`, and (iii) from a similarity between `𝖪_ω` on
`range (Id - Π_ω)` and an operator on centred functions of norm at most `1 - γ*/2`
(`‖P|L²₀‖ ≤ 1 - γ*`, `‖𝖪_ω - P‖ ≤ |ω|` and `[P, Π_ω] = [P - 𝖪_ω, Π_ω]`). -/
theorem decomposition (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) (hωs : |ω| ≤ c.γs / 16) :
    ∃ (a : ℂ) (b : ℕ → ℂ),
      (∀ k : ℕ, c.bil (twist f (ω * I)) ((c.opK f (ω * I))^[k] (twist f (ω * I))) =
        c.eig f hf hV hω ^ k * a + b k) ∧
      ‖a - 1‖ ≤ 1000 * (|ω| / c.γ + ω ^ 2 * c.vr f) ∧
      ∀ k : ℕ, ‖b k‖ ≤ 1000 * Real.sqrt (c.vr f) * |ω| / c.γs ^ 2 * (1 - c.γs / 2) ^ (k + 1) := by
  sorry

end Fundamental

end RevChain

/-! ## The statement -/

open RevChain in
/-- **Lemma F.3** (characteristic function of a reversible chain), on a finite state space.

There is an absolute constant `C⋆ ≥ 1` such that: for every chain satisfying Assumption 16 and
every `y : Θ → [0, 1]` with `V_y = Var_p(y) > 0`, if `|ω| ≤ γ*/16`, then `𝖪_ω` has a single
eigenvalue `λ_ω` with `|λ_ω - 1| < γ/2`, it is simple, and for every `n = k + 1 ≥ 1`
`E_p exp{i ω ∑_{j=1}^n y°(X_j)} = λ_ω^{n-1} a + b_n`, where
(i) `|λ_ω - 1 + σ_y² ω²/2| ≤ C⋆ (σ_y² + V_y) |ω|³ / γ`,
(ii) `|a - 1| ≤ C⋆ (|ω|/γ + ω² V_y)`, and
(iii) `|b_n| ≤ C⋆ V_y^{1/2} |ω| γ*⁻² (1 - γ*/2)^n`. -/
theorem lemma_F3 :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧
    ∀ {Θ : Type} [Fintype Θ] [DecidableEq Θ] (c : RevChain Θ) (y : Θ → ℝ),
      (∀ θ, 0 ≤ y θ ∧ y θ ≤ 1) → 0 < c.var y →
      ∀ ω : ℝ, |ω| ≤ c.γs / 16 →
      ∃ lam : ℂ,
        Module.End.HasEigenvalue (c.opKLin (c.center y) (ω * I)) lam ∧
        ‖lam - 1‖ < c.γ / 2 ∧
        (∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin (c.center y) (ω * I)) μ →
          ‖μ - 1‖ < c.γ / 2 → μ = lam) ∧
        Module.finrank ℂ (Module.End.maxGenEigenspace (c.opKLin (c.center y) (ω * I)) lam) = 1 ∧
        ∃ (a : ℂ) (b : ℕ → ℂ),
          (∀ k : ℕ, c.charFun (c.center y) ω k = lam ^ k * a + b k) ∧
          ‖lam - 1 + (c.asympVar y : ℂ) * (ω : ℂ) ^ 2 / 2‖ ≤
            Cstar * (c.asympVar y + c.var y) * |ω| ^ 3 / c.γ ∧
          ‖a - 1‖ ≤ Cstar * (|ω| / c.γ + ω ^ 2 * c.var y) ∧
          ∀ k : ℕ, ‖b k‖ ≤
            Cstar * Real.sqrt (c.var y) * |ω| / c.γs ^ 2 * (1 - c.γs / 2) ^ (k + 1) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro Θ _ _ c y hy _ ω hω
  set f := c.center y with hf_def
  have hf : c.IsCenteredUnit f := c.center_isCenteredUnit hy
  have hV : c.vr f ≤ 1 / 4 := c.var_le_quarter hy
  have hγ := c.γ_pos
  have hγs : c.γs ≤ c.γ := min_le_left _ _
  have hω' : |ω| ≤ c.γ / 16 := le_trans hω (by linarith)
  obtain ⟨hev, hball, huniq⟩ := c.eig_props f hf hV hω'
  refine ⟨c.eig f hf hV hω', hev, by linarith, huniq, c.eig_simple f hf hV hω', ?_⟩
  · obtain ⟨a, b, hdec, ha, hb⟩ := c.decomposition f hf hV hω' hω
    refine ⟨a, b, fun k => ?_, c.eig_cubic f hf hV hω', ha, hb⟩
    rw [c.charFun_eq_bil f ω k]
    exact hdec k
end

end BridgeBounds

end
