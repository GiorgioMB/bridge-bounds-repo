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

The definitions, the statement and the proof are complete; nothing in this file uses `sorry`.
On a finite space the proof needs no complex analysis: the eigenvalue `λ_ω` is the fixed point
of a contraction (`eig_props`), its eigenvector spans the generalized eigenspace (`eig_simple`),
the decomposition follows from a contraction on the bilinear complement of the eigenvector
(`decomposition`), and part (i) from a direct second-order expansion (`eig_cubic`).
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

lemma nrm_sub_le (u v : Θ → ℂ) : c.nrm (u - v) ≤ c.nrm u + c.nrm v := by
  have h := c.nrm_add_le u ((-1 : ℂ) • v)
  rw [c.nrm_smul, norm_neg, norm_one, one_mul] at h
  rwa [show u + (-1 : ℂ) • v = u - v by rw [neg_one_smul, ← sub_eq_add_neg]] at h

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
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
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
  simp only [Finset.mul_sum, Finset.sum_mul]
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

omit [Fintype Θ] in
/-- `|χ_ω| = 1`. -/
lemma norm_twist (f : Θ → ℝ) (ω : ℝ) (θ : Θ) : ‖twist f ((ω : ℂ) * I) θ‖ = 1 := by
  unfold twist
  rw [show (ω : ℂ) * I * (f θ : ℂ) / 2 = ((ω * f θ / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [Fintype Θ] in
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
    (norm_twist_sub_one hf hω θ).trans (mul_le_of_le_one_right (abs_nonneg ω) (hf θ))
  have h1 : c.nrm (fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
      c.opP (fun θ' => twist f ((ω : ℂ) * I) θ' * u θ') θ) ≤ |ω| * c.nrm u := by
    refine (c.nrm_mul_le hb (abs_nonneg ω) _).trans ?_
    exact mul_le_mul_of_nonneg_left ((c.nrm_opP_le _).trans
      (le_of_eq (c.nrm_mul_eq (fun θ => norm_twist f ω θ) u))) (abs_nonneg ω)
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


/-! ### More algebra of the bilinear form and of `P` -/

lemma bil_comm (u v : Θ → ℂ) : c.bil u v = c.bil v u := by
  unfold bil
  exact Finset.sum_congr rfl fun θ _ => by ring

lemma bil_add_right (u v w : Θ → ℂ) : c.bil u (v + w) = c.bil u v + c.bil u w := by
  unfold bil
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.add_apply]; ring

lemma bil_smul_left (a : ℂ) (u v : Θ → ℂ) : c.bil (a • u) v = a * c.bil u v := by
  unfold bil
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma bil_smul_right (a : ℂ) (u v : Θ → ℂ) : c.bil u (a • v) = a * c.bil u v := by
  rw [c.bil_comm, c.bil_smul_left, c.bil_comm]

lemma bil_sub_left (u v w : Θ → ℂ) : c.bil (u - v) w = c.bil u w - c.bil v w := by
  rw [c.bil_comm, c.bil_sub_right, c.bil_comm w u, c.bil_comm w v]

lemma bil_const_right (u : Θ → ℂ) (a : ℂ) : c.bil u (fun _ => a) = a * c.meanC u := by
  rw [c.bil_comm, c.bil_const_left]

lemma norm_meanC_le (u : Θ → ℂ) : ‖c.meanC u‖ ≤ c.nrm u := by
  rw [c.meanC_eq_bil]
  exact (c.norm_bil_le _ _).trans (le_of_eq (by rw [c.nrm_one, one_mul]))

lemma nrm_const (m : ℂ) : c.nrm (fun _ => m) = ‖m‖ := by
  have h : (fun _ : Θ => m) = m • (fun _ => (1 : ℂ)) := by funext θ; simp
  rw [h, c.nrm_smul, c.nrm_one, mul_one]

lemma nrm_ofReal (f : Θ → ℝ) : c.nrm (fun θ => (f θ : ℂ)) = Real.sqrt (c.vr f) := by
  unfold nrm nsq vr
  congr 1
  exact Finset.sum_congr rfl fun θ _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma meanC_opP (u : Θ → ℂ) : c.meanC (c.opP u) = c.meanC u := by
  unfold meanC opP
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  have h : (∑ θ, (c.p θ : ℂ) * (c.P θ θ' : ℂ)) = (c.p θ' : ℂ) := by
    exact_mod_cast c.stationary θ'
  rw [← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun θ _ => by ring

lemma opP_add (u v : Θ → ℂ) : c.opP (u + v) = c.opP u + c.opP v := by
  funext θ
  simp only [opP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma opP_sub (u v : Θ → ℂ) : c.opP (u - v) = c.opP u - c.opP v := by
  funext θ
  simp only [opP, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma opP_smul (a : ℂ) (u : Θ → ℂ) : c.opP (a • u) = a • c.opP u := by
  funext θ
  simp only [opP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ' _ => by ring

lemma cen_opP_of_meanC_eq_zero {z : Θ → ℂ} (hz : c.meanC z = 0) :
    c.cen (c.opP z) = c.opP z :=
  c.cen_of_meanC_eq_zero (by rw [c.meanC_opP, hz])

/-- At `ω = 0` the twisted operator is `P`. -/
lemma opK_zero (f : Θ → ℝ) (u : Θ → ℂ) : c.opK f (((0 : ℝ) : ℂ) * I) u = c.opP u := by
  funext θ
  simp [opK, opP, twist]

lemma opPr_add_smul (a b : Θ → ℝ) (t : ℝ) :
    c.opPr (fun θ => a θ + t * b θ) = fun θ => c.opPr a θ + t * c.opPr b θ := by
  funext θ
  unfold opPr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun θ' _ => by ring

/-- The absolute spectral gap, for real centred `v`: `E_p (P v)² ≤ (1 - γ*)² E_p v²`. The proof
polarizes the two one-sided bounds of Assumption 16 at `P v ± t v`. -/
lemma sum_sq_opPr_le_gap {v : Θ → ℝ} (hv : c.meanR v = 0) :
    ∑ θ, c.p θ * c.opPr v θ ^ 2 ≤ (1 - c.γs) ^ 2 * ∑ θ, c.p θ * v θ ^ 2 := by
  have hγs1 : c.γs ≤ c.γ := min_le_left _ _
  have hγs2 : c.γs ≤ c.γm := min_le_right _ _
  have hγ1 := c.γ_le_one
  have hcg0 : 0 ≤ 1 - c.γs := by linarith
  have hPv : c.meanR (c.opPr v) = 0 := by rw [c.meanR_opPr, hv]
  have hsymA : ∑ θ, c.p θ * v θ * c.opPr (c.opPr v) θ = ∑ θ, c.p θ * c.opPr v θ ^ 2 := by
    rw [c.sum_mul_opPr_symm]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have hsymQ : ∑ θ, c.p θ * c.opPr v θ * v θ = ∑ θ, c.p θ * v θ * c.opPr v θ :=
    Finset.sum_congr rfl fun θ _ => by ring
  have hQ : ∀ s : ℝ, ∑ θ, c.p θ * (c.opPr v θ + s * v θ) *
        ∑ θ', c.P θ θ' * (c.opPr v θ' + s * v θ') =
      ∑ θ, c.p θ * c.opPr v θ * c.opPr (c.opPr v) θ +
        2 * s * ∑ θ, c.p θ * c.opPr v θ ^ 2 + s ^ 2 * ∑ θ, c.p θ * v θ * c.opPr v θ := by
    intro s
    have e : ∀ θ, c.p θ * (c.opPr v θ + s * v θ) * ∑ θ', c.P θ θ' * (c.opPr v θ' + s * v θ') =
        c.p θ * c.opPr v θ * c.opPr (c.opPr v) θ + s * (c.p θ * c.opPr v θ ^ 2) +
          s * (c.p θ * v θ * c.opPr (c.opPr v) θ) + s ^ 2 * (c.p θ * c.opPr v θ * v θ) := by
      intro θ
      have h : ∑ θ', c.P θ θ' * (c.opPr v θ' + s * v θ') =
          c.opPr (c.opPr v) θ + s * c.opPr v θ := congrFun (c.opPr_add_smul (c.opPr v) v s) θ
      rw [h]
      ring
    rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsymA,
      hsymQ]
    ring
  have hN : ∀ s : ℝ, ∑ θ, c.p θ * (c.opPr v θ + s * v θ) ^ 2 =
      ∑ θ, c.p θ * c.opPr v θ ^ 2 + 2 * s * ∑ θ, c.p θ * v θ * c.opPr v θ +
        s ^ 2 * ∑ θ, c.p θ * v θ ^ 2 := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  have hmx : ∀ s : ℝ, ∑ θ, c.p θ * (c.opPr v θ + s * v θ) = 0 := by
    intro s
    have e : ∑ θ, c.p θ * (c.opPr v θ + s * v θ) = c.meanR (c.opPr v) + s * c.meanR v := by
      unfold meanR
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [e, hPv, hv]
    ring
  have hNn : ∀ s : ℝ, 0 ≤ ∑ θ, c.p θ * (c.opPr v θ + s * v θ) ^ 2 := fun s =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have key : ∀ t : ℝ, 4 * t * ∑ θ, c.p θ * c.opPr v θ ^ 2 ≤
      2 * (1 - c.γs) * (∑ θ, c.p θ * c.opPr v θ ^ 2 + t ^ 2 * ∑ θ, c.p θ * v θ ^ 2) := by
    intro t
    have hup := c.gap_upper (fun θ => c.opPr v θ + t * v θ) (hmx t)
    have hlo := c.gap_lower (fun θ => c.opPr v θ + (-t) * v θ) (hmx (-t))
    beta_reduce at hup hlo
    have hp := hNn t
    have hm := hNn (-t)
    rw [hQ t, hN t] at hup
    rw [hQ (-t), hN (-t)] at hlo
    rw [hN t] at hp
    rw [hN (-t)] at hm
    nlinarith [mul_nonneg (sub_nonneg.2 hγs1) hp, mul_nonneg (sub_nonneg.2 hγs2) hm]
  rcases eq_or_lt_of_le hcg0 with h0 | hpos
  · have h1 := key 1
    rw [← h0] at h1 ⊢
    nlinarith
  · have h1 := key (1 - c.γs)
    nlinarith

/-- The absolute spectral gap for complex centred `z`: `‖P z‖ ≤ (1 - γ*) ‖z‖`. -/
lemma nrm_opP_le_gap {z : Θ → ℂ} (hz : c.meanC z = 0) :
    c.nrm (c.opP z) ≤ (1 - c.γs) * c.nrm z := by
  have ha : c.meanR (fun θ => (z θ).re) = 0 := by
    have h := congrArg Complex.re hz
    simp only [meanC, Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at h
    exact h
  have hb : c.meanR (fun θ => (z θ).im) = 0 := by
    have h := congrArg Complex.im hz
    simp only [meanC, Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] at h
    exact h
  have h1 := c.sum_sq_opPr_le_gap ha
  have h2 := c.sum_sq_opPr_le_gap hb
  beta_reduce at h1 h2
  have hre : ∀ θ, (c.opP z θ).re = c.opPr (fun θ => (z θ).re) θ := by
    intro θ
    simp [opP, opPr, Complex.re_sum]
  have him : ∀ θ, (c.opP z θ).im = c.opPr (fun θ => (z θ).im) θ := by
    intro θ
    simp [opP, opPr, Complex.im_sum]
  have hn1 : c.nsq (c.opP z) = ∑ θ, c.p θ * c.opPr (fun θ => (z θ).re) θ ^ 2 +
      ∑ θ, c.p θ * c.opPr (fun θ => (z θ).im) θ ^ 2 := by
    unfold nsq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre θ, him θ]
    ring
  have hn2 : c.nsq z = ∑ θ, c.p θ * (z θ).re ^ 2 + ∑ θ, c.p θ * (z θ).im ^ 2 := by
    unfold nsq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsq : c.nsq (c.opP z) ≤ (1 - c.γs) ^ 2 * c.nsq z := by
    rw [hn1, hn2]
    nlinarith
  have hcg0 : 0 ≤ 1 - c.γs := by
    have := c.γ_le_one
    have : c.γs ≤ c.γ := min_le_left _ _
    linarith
  rw [nrm, nrm, ← Real.sqrt_sq hcg0, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- `‖χ_ω - 1‖ ≤ |ω| (E_p f²)^{1/2}`. -/
lemma nrm_twist_sub_one_le {f : Θ → ℝ} (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    c.nrm (fun θ => twist f ((ω : ℂ) * I) θ - 1) ≤ |ω| * Real.sqrt (c.vr f) := by
  rw [nrm, ← Real.sqrt_sq (abs_nonneg ω), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold nsq vr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  have h := norm_twist_sub_one hf hω θ
  have h0 := norm_nonneg (twist f ((ω : ℂ) * I) θ - 1)
  have h1 : ‖twist f ((ω : ℂ) * I) θ - 1‖ ^ 2 ≤ (|ω| * |f θ|) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (|ω| * |f θ|) ^ 2 = |ω| ^ 2 * f θ ^ 2 := by rw [mul_pow, sq_abs (f θ)]
  have hp := (c.p_pos θ).le
  nlinarith

/-- `𝖪_ω 1 - 1 = χ̃ + P χ̃ + χ̃ · P χ̃`, with `χ̃ = χ_ω - 1`. -/
lemma opK_one_sub_one (f : Θ → ℝ) (ω : ℝ) :
    c.opK f ((ω : ℂ) * I) (fun _ => 1) - (fun _ => 1) =
      (fun θ => twist f ((ω : ℂ) * I) θ - 1) + c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1) +
        fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
          c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1) θ := by
  have hP : c.opP (fun θ => twist f ((ω : ℂ) * I) θ * 1) =
      (fun _ => (1 : ℂ)) + c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1) := by
    rw [← c.opP_one, ← c.opP_add]
    congr 1
    funext θ
    simp
  funext θ
  have h := congrFun hP θ
  simp only [opK, Pi.add_apply, Pi.sub_apply] at h ⊢
  rw [h]
  ring

/-- `‖𝖪_ω 1 - 1‖ ≤ 3 |ω| (E_p f²)^{1/2}`. -/
lemma nrm_K1_sub_one_le_sqrt {f : Θ → ℝ} (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    c.nrm (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) ≤
      3 * |ω| * Real.sqrt (c.vr f) := by
  rw [c.opK_one_sub_one f ω]
  have hχ := c.nrm_twist_sub_one_le hf hω
  have hb : ∀ θ, ‖twist f ((ω : ℂ) * I) θ - 1‖ ≤ |ω| := fun θ =>
    (norm_twist_sub_one hf hω θ).trans (mul_le_of_le_one_right (abs_nonneg ω) (hf θ))
  have h1 := c.nrm_opP_le (fun θ => twist f ((ω : ℂ) * I) θ - 1)
  have h2 := c.nrm_mul_le hb (abs_nonneg ω) (c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1))
  beta_reduce at h2
  have h3 := c.nrm_add_le ((fun θ => twist f ((ω : ℂ) * I) θ - 1) +
      c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1))
    (fun θ => (twist f ((ω : ℂ) * I) θ - 1) * c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1) θ)
  have h4 := c.nrm_add_le (fun θ => twist f ((ω : ℂ) * I) θ - 1)
    (c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1))
  have hv := Real.sqrt_nonneg (c.vr f)
  have hω0 := abs_nonneg ω
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans hχ) hω0,
    mul_nonneg (mul_nonneg hω0 hv) (sub_nonneg.2 hω)]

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
      have := (c.mem_disk_iff (μ : ℂ)).1 μ.property
      linarith [c.γ_pos]
    have := c.Fmap_mem f hf hω hμ
    linarith [c.γ_pos]⟩

lemma gmap_contracting (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    ContractingWith (1 / 2) (c.gmap f hf hω) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ => ?_⟩
  have h₁ := (c.mem_disk_iff (μ₁ : ℂ)).1 μ₁.property
  have h₂ := (c.mem_disk_iff (μ₂ : ℂ)).1 μ₂.property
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
  have : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
  have : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
    ⟨⟨1, Metric.mem_closedBall_self (by linarith [c.γ_pos])⟩⟩
  exact (c.mem_disk_iff _).1
    (ContractingWith.fixedPoint (c.gmap f hf.1 hω) (c.gmap_contracting f hf.1 hω)).property

lemma Fmap_eig (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.Fmap f ω (c.eig f hf hV hω) = c.eig f hf hV hω := by
  have : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
  have : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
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
    have : IsClosed (Metric.closedBall (1 : ℂ) (c.γ / 4)) := Metric.isClosed_closedBall
    have : Nonempty (Metric.closedBall (1 : ℂ) (c.γ / 4)) :=
      ⟨⟨1, Metric.mem_closedBall_self (by linarith)⟩⟩
    have hfp : Function.IsFixedPt (c.gmap f hf.1 hω) ⟨μ, (c.mem_disk_iff μ).2 hmemμ⟩ :=
      Subtype.ext hfix
    exact congrArg Subtype.val
      (ContractingWith.fixedPoint_unique (c.gmap_contracting f hf.1 hω) hfp)


/-! ### The eigenvector `φ_ω = 1 + ψ_ω` -/

/-- `ψ_ω`, the centred part of the eigenvector of `λ_ω`. -/
def psi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    Θ → ℂ :=
  c.resolv f ω (c.eig f hf hV hω) (c.kc f ω)

/-- `φ_ω = 1 + ψ_ω`. -/
def phi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    Θ → ℂ :=
  (fun _ => 1) + c.psi f hf hV hω

lemma eig_adm (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    ‖c.eig f hf hV hω - 1‖ + 2 * |ω| < c.γ := by
  have hmem := c.eig_mem f hf hV hω
  have hγ := c.γ_pos
  have hω0 := abs_nonneg ω
  linarith

lemma psi_spec (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.meanC (c.psi f hf hV hω) = 0 ∧
      c.cen (c.eig f hf hV hω • c.psi f hf hV hω -
        c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω)) = c.kc f ω :=
  c.resolv_spec f hf.1 (by linarith [c.γ_le_one, abs_nonneg ω]) (c.eig_adm f hf hV hω)
    (c.meanC_kc f ω)

lemma phi_eigen (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.opK f ((ω : ℂ) * I) (c.phi f hf hV hω) = c.eig f hf hV hω • c.phi f hf hV hω :=
  c.eigvec_of f (c.psi_spec f hf hV hω).1 (c.psi_spec f hf hV hω).2
    (c.Fmap_eig f hf hV hω).symm

lemma meanC_phi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.meanC (c.phi f hf hV hω) = 1 := by
  unfold phi
  rw [c.meanC_add, c.meanC_const, (c.psi_spec f hf hV hω).1, add_zero]

lemma cen_phi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    c.cen (c.phi f hf hV hω) = c.psi f hf hV hω := by
  unfold phi
  rw [c.cen_add, c.cen_const, zero_add, c.cen_of_meanC_eq_zero (c.psi_spec f hf hV hω).1]

lemma phi_ne_zero (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) : c.phi f hf hV hω ≠ 0 := by
  intro h0
  have h := c.meanC_phi f hf hV hω
  rw [h0, c.meanC_zero] at h
  exact zero_ne_one h

lemma nrm_psi_le (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) : c.nrm (c.psi f hf hV hω) ≤ 1 / 5 := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hadm := c.eig_adm f hf hV hω
  have hmem := c.eig_mem f hf hV hω
  have h : c.nrm (c.psi f hf hV hω) ≤
      2 * |ω| / (c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω|) := c.nrm_resolv_kc_le f hf.1 hω1 hadm
  have hq : 2 * |ω| / (c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω|) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact h.trans hq

lemma nrm_kc_le_sqrt (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) :
    c.nrm (c.kc f ω) ≤ 3 * |ω| * Real.sqrt (c.vr f) := by
  have h1 : c.kc f ω = c.cen (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) := by
    rw [c.cen_sub, c.cen_const, sub_zero]; rfl
  rw [h1]
  exact (c.nrm_cen_le _).trans (c.nrm_K1_sub_one_le_sqrt hf hω)

lemma nrm_psi_le_sqrt (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    c.nrm (c.psi f hf hV hω) ≤ 5 * |ω| * Real.sqrt (c.vr f) / c.γ := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hadm := c.eig_adm f hf hV hω
  have hmem := c.eig_mem f hf hV hω
  have h : (c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω|) * c.nrm (c.psi f hf hV hω) ≤
      c.nrm (c.kc f ω) := c.nrm_resolv_le f hf.1 hω1 hadm (c.meanC_kc f ω)
  have hc := c.nrm_kc_le_sqrt f hf.1 hω1
  have hk : 5 * c.γ / 8 ≤ c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω| := by linarith
  have hv := Real.sqrt_nonneg (c.vr f)
  have hn := c.nrm_nonneg (c.psi f hf hV hω)
  have h' : 5 * c.γ / 8 * c.nrm (c.psi f hf hV hω) ≤ 3 * |ω| * Real.sqrt (c.vr f) := by
    have := mul_le_mul_of_nonneg_right hk hn
    linarith
  rw [le_div_iff₀ hγ]
  nlinarith [mul_nonneg hω0 hv]

lemma bil_phi_phi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) =
      1 + c.bil (c.psi f hf hV hω) (c.psi f hf hV hω) := by
  have hψ := (c.psi_spec f hf hV hω).1
  unfold phi
  rw [c.bil_add_left, c.bil_add_right, c.bil_add_right, c.bil_const_left, c.bil_const_left,
    c.bil_const_right, c.meanC_const, hψ]
  ring

lemma norm_bil_phi_phi_sub_one (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    ‖c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) - 1‖ ≤ 1 / 25 := by
  rw [c.bil_phi_phi f hf hV hω, show (1 : ℂ) + c.bil (c.psi f hf hV hω) (c.psi f hf hV hω) - 1 =
    c.bil (c.psi f hf hV hω) (c.psi f hf hV hω) by ring]
  have h := c.norm_bil_le (c.psi f hf hV hω) (c.psi f hf hV hω)
  have hp := c.nrm_psi_le f hf hV hω
  have hn := c.nrm_nonneg (c.psi f hf hV hω)
  nlinarith

lemma norm_bil_phi_phi_sub_one_le_sqrt (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4)
    {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    ‖c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) - 1‖ ≤ |ω| * Real.sqrt (c.vr f) / c.γ := by
  rw [c.bil_phi_phi f hf hV hω, show (1 : ℂ) + c.bil (c.psi f hf hV hω) (c.psi f hf hV hω) - 1 =
    c.bil (c.psi f hf hV hω) (c.psi f hf hV hω) by ring]
  have h := c.norm_bil_le (c.psi f hf hV hω) (c.psi f hf hV hω)
  have h1 := c.nrm_psi_le f hf hV hω
  have h2 := c.nrm_psi_le_sqrt f hf hV hω
  have hn := c.nrm_nonneg (c.psi f hf hV hω)
  have h3 : c.nrm (c.psi f hf hV hω) * c.nrm (c.psi f hf hV hω) ≤
      1 / 5 * (5 * |ω| * Real.sqrt (c.vr f) / c.γ) := mul_le_mul h1 h2 hn (by norm_num)
  have e : 1 / 5 * (5 * |ω| * Real.sqrt (c.vr f) / c.γ) = |ω| * Real.sqrt (c.vr f) / c.γ := by
    ring
  linarith

lemma bil_phi_phi_ne_zero (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) : c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) ≠ 0 := by
  intro h0
  have h := c.norm_bil_phi_phi_sub_one f hf hV hω
  rw [h0, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- From an eigenvector `v` of `μ` with `E_p v = 1` to the block equation for `Π^⊥ v`. -/
lemma solves_of_eigvec {ω : ℝ} {μ : ℂ} {v : Θ → ℂ}
    (hKv : c.opK f ((ω : ℂ) * I) v = μ • v) (hmv : c.meanC v = 1) :
    c.cen (μ • c.cen v - c.opK f ((ω : ℂ) * I) (c.cen v)) = c.kc f ω := by
  have hψ : c.meanC (c.cen v) = 0 := c.meanC_cen v
  have hvψ : v = (fun _ => 1) + c.cen v := by
    have h := c.decomp v
    rwa [hmv] at h
  have hK : c.opK f ((ω : ℂ) * I) v =
      c.opK f ((ω : ℂ) * I) (fun _ => 1) + c.opK f ((ω : ℂ) * I) (c.cen v) := by
    conv_lhs => rw [hvψ]
    exact c.opK_add f _ _ _
  have h1 : c.cen (c.opK f ((ω : ℂ) * I) v) = μ • c.cen v := by rw [hKv, c.cen_smul]
  have h2 : c.cen (c.opK f ((ω : ℂ) * I) v) =
      c.kc f ω + c.cen (c.opK f ((ω : ℂ) * I) (c.cen v)) := by
    rw [hK, c.cen_add]; rfl
  rw [c.cen_sub, c.cen_smul, c.cen_of_meanC_eq_zero hψ]
  have h3 : c.kc f ω + c.cen (c.opK f ((ω : ℂ) * I) (c.cen v)) = μ • c.cen v :=
    h2.symm.trans h1
  rw [← h3]
  abel

/-- Every eigenvector of `λ_ω` is a multiple of `φ_ω`. -/
lemma eigvec_multiple (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) {u : Θ → ℂ}
    (hu : c.opK f ((ω : ℂ) * I) u = c.eig f hf hV hω • u) :
    u = c.meanC u • c.phi f hf hV hω := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hadm := c.eig_adm f hf hV hω
  by_cases hm : c.meanC u = 0
  · have hc : c.cen (c.eig f hf hV hω • u - c.opK f ((ω : ℂ) * I) u) = 0 := by
      rw [hu, sub_self, c.cen_of_meanC_eq_zero c.meanC_zero]
    have hco := c.coercive hf.1 hω1 (c.eig f hf hV hω) hm
    rw [hc, c.nrm_zero] at hco
    have hk : 0 < c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω| := by linarith
    have hu0 : u = 0 := c.eq_zero_of_nrm_eq_zero
      (le_antisymm (by nlinarith [c.nrm_nonneg u]) (c.nrm_nonneg u))
    rw [hm, zero_smul]
    exact hu0
  · have hmv : c.meanC ((c.meanC u)⁻¹ • u) = 1 := by rw [c.meanC_smul, inv_mul_cancel₀ hm]
    have hKv : c.opK f ((ω : ℂ) * I) ((c.meanC u)⁻¹ • u) =
        c.eig f hf hV hω • ((c.meanC u)⁻¹ • u) := by
      rw [c.opK_smul, hu, smul_comm]
    have hs := c.solves_of_eigvec f hKv hmv
    have hres : c.cen ((c.meanC u)⁻¹ • u) = c.psi f hf hV hω :=
      c.eq_resolv f hf.1 hω1 hadm (c.meanC_kc f ω) (c.meanC_cen _) hs
    have hv : (c.meanC u)⁻¹ • u = c.phi f hf hV hω := by
      have h := c.decomp ((c.meanC u)⁻¹ • u)
      rw [hmv, hres] at h
      exact h
    calc u = c.meanC u • ((c.meanC u)⁻¹ • u) := by
          rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
      _ = c.meanC u • c.phi f hf hV hω := by rw [hv]

lemma bil_phi_opK (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) (w : Θ → ℂ) :
    c.bil (c.phi f hf hV hω) (c.opK f ((ω : ℂ) * I) w) =
      c.eig f hf hV hω * c.bil (c.phi f hf hV hω) w := by
  rw [c.bil_opK_symm, c.phi_eigen f hf hV hω, c.bil_smul_left]

/-- `λ_ω` is a simple eigenvalue: its generalized eigenspace is the line through `φ_ω`.

The bilinear complement `W = {w : E_p[φ w] = 0}` is invariant under `𝖪_ω - λ_ω`, which is
injective on it because every eigenvector of `λ_ω` is a multiple of `φ_ω`. -/
theorem eig_simple (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    Module.finrank ℂ
      (Module.End.maxGenEigenspace (c.opKLin f (ω * I)) (c.eig f hf hV hω)) = 1 := by
  have hT : ∀ v, (c.opKLin f (ω * I) - c.eig f hf hV hω • 1) v =
      c.opK f ((ω : ℂ) * I) v - c.eig f hf hV hω • v := by
    intro v
    simp [c.opKLin_apply]
  have hTφ : (c.opKLin f (ω * I) - c.eig f hf hV hω • 1) (c.phi f hf hV hω) = 0 := by
    rw [hT, c.phi_eigen, sub_self]
  have hTW : ∀ w, c.bil (c.phi f hf hV hω) w = 0 →
      c.bil (c.phi f hf hV hω) ((c.opKLin f (ω * I) - c.eig f hf hV hω • 1) w) = 0 := by
    intro w hw
    rw [hT, c.bil_sub_right, c.bil_phi_opK, c.bil_smul_right, hw]
    ring
  have hTinj : ∀ w, c.bil (c.phi f hf hV hω) w = 0 →
      (c.opKLin f (ω * I) - c.eig f hf hV hω • 1) w = 0 → w = 0 := by
    intro w hw h0
    rw [hT, sub_eq_zero] at h0
    have h := c.eigvec_multiple f hf hV hω h0
    rw [h, c.bil_smul_right] at hw
    have hm : c.meanC w = 0 := by
      rcases mul_eq_zero.1 hw with h1 | h1
      · exact h1
      · exact absurd h1 (c.bil_phi_phi_ne_zero f hf hV hω)
    rw [h, hm, zero_smul]
  have hpow : ∀ k : ℕ, ∀ w, c.bil (c.phi f hf hV hω) w = 0 →
      ((c.opKLin f (ω * I) - c.eig f hf hV hω • 1) ^ k) w = 0 → w = 0 := by
    intro k
    induction k with
    | zero =>
      intro w _ h
      simpa using h
    | succ k ih =>
      intro w hw h
      rw [pow_succ, mul_apply_eq_comp] at h
      exact hTinj w hw (ih _ (hTW w hw) h)
  have hpowφ : ∀ k : ℕ, 0 < k →
      ((c.opKLin f (ω * I) - c.eig f hf hV hω • 1) ^ k) (c.phi f hf hV hω) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, mul_apply_eq_comp, hTφ, map_zero]
  have hspan : Module.End.maxGenEigenspace (c.opKLin f (ω * I)) (c.eig f hf hV hω) =
      ℂ ∙ c.phi f hf hV hω := by
    apply le_antisymm
    · intro m hm
      rw [Module.End.mem_maxGenEigenspace] at hm
      obtain ⟨k, hk⟩ := hm
      rw [Submodule.mem_span_singleton]
      have hne := c.bil_phi_phi_ne_zero f hf hV hω
      have hw : c.bil (c.phi f hf hV hω) (m - (c.bil (c.phi f hf hV hω) m /
          c.bil (c.phi f hf hV hω) (c.phi f hf hV hω)) • c.phi f hf hV hω) = 0 := by
        rw [c.bil_sub_right, c.bil_smul_right, div_mul_cancel₀ _ hne, sub_self]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, pow_zero, one_apply_eq_self] at hk
        exact ⟨0, by rw [hk, zero_smul]⟩
      · refine ⟨c.bil (c.phi f hf hV hω) m / c.bil (c.phi f hf hV hω) (c.phi f hf hV hω), ?_⟩
        have hmw : ((c.opKLin f (ω * I) - c.eig f hf hV hω • 1) ^ k)
            (m - (c.bil (c.phi f hf hV hω) m / c.bil (c.phi f hf hV hω) (c.phi f hf hV hω)) •
              c.phi f hf hV hω) = 0 := by
          rw [map_sub, map_smul, hpowφ k hpos, smul_zero, sub_zero, hk]
        have h := hpow k _ hw hmw
        rw [sub_eq_zero] at h
        exact h.symm
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_maxGenEigenspace]
      exact ⟨1, by rw [pow_one, hTφ]⟩
  rw [hspan]
  exact finrank_span_singleton (c.phi_ne_zero f hf hV hω)

/-! ### The decomposition of the characteristic function -/

lemma iterate_opK_add (r : ℂ) (k : ℕ) (u v : Θ → ℂ) :
    (c.opK f r)^[k] (u + v) = (c.opK f r)^[k] u + (c.opK f r)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, c.opK_add]

lemma iterate_opK_smul (r : ℂ) (k : ℕ) (a : ℂ) (u : Θ → ℂ) :
    (c.opK f r)^[k] (a • u) = a • (c.opK f r)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, c.opK_smul]

lemma iterate_phi (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) (k : ℕ) :
    (c.opK f ((ω : ℂ) * I))^[k] (c.phi f hf hV hω) =
      c.eig f hf hV hω ^ k • c.phi f hf hV hω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, c.opK_smul, c.phi_eigen f hf hV hω, smul_smul,
      pow_succ]

lemma nrm_twist (f : Θ → ℝ) (ω : ℝ) : c.nrm (twist f ((ω : ℂ) * I)) = 1 := by
  calc c.nrm (twist f ((ω : ℂ) * I))
      = c.nrm (fun θ => twist f ((ω : ℂ) * I) θ * (fun _ => (1 : ℂ)) θ) := by
        congr 1; funext θ; simp
    _ = 1 := by rw [c.nrm_mul_eq (fun θ => norm_twist f ω θ), c.nrm_one]

/-- For `w` in the bilinear complement of `φ_ω`, `|E_p w| ≤ ‖ψ_ω‖ ‖Π^⊥ w‖`. -/
lemma norm_meanC_le_of_W (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) {w : Θ → ℂ} (hw : c.bil (c.phi f hf hV hω) w = 0) :
    ‖c.meanC w‖ ≤ c.nrm (c.psi f hf hV hω) * c.nrm (c.cen w) := by
  have hψ := (c.psi_spec f hf hV hω).1
  have h1 : c.bil (c.phi f hf hV hω) w =
      c.meanC w + c.bil (c.psi f hf hV hω) (c.cen w) := by
    have e : c.bil (c.psi f hf hV hω) w = c.bil (c.psi f hf hV hω) (c.cen w) := by
      conv_lhs => rw [c.decomp w]
      rw [c.bil_add_right, c.bil_const_right, hψ, mul_zero, zero_add]
    unfold phi
    rw [c.bil_add_left, ← c.meanC_eq_bil, e]
  rw [h1] at hw
  have h2 : c.meanC w = -c.bil (c.psi f hf hV hω) (c.cen w) := by linear_combination hw
  rw [h2, norm_neg]
  exact c.norm_bil_le _ _

lemma nrm_le_of_W (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) {w : Θ → ℂ} (hw : c.bil (c.phi f hf hV hω) w = 0) :
    c.nrm w ≤ (1 + c.nrm (c.psi f hf hV hω)) * c.nrm (c.cen w) := by
  have h1 := c.nrm_add_le (fun _ => c.meanC w) (c.cen w)
  rw [← c.decomp w, c.nrm_const] at h1
  have h2 := c.norm_meanC_le_of_W f hf hV hω hw
  nlinarith

/-- On the bilinear complement of `φ_ω`, the centred part contracts by `1 - γ*/2`. -/
lemma W_step (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16)
    (hωs : |ω| ≤ c.γs / 16) {w : Θ → ℂ} (hw : c.bil (c.phi f hf hV hω) w = 0) :
    c.bil (c.phi f hf hV hω) (c.opK f ((ω : ℂ) * I) w) = 0 ∧
      c.nrm (c.cen (c.opK f ((ω : ℂ) * I) w)) ≤ (1 - c.γs / 2) * c.nrm (c.cen w) := by
  have hγ1 := c.γ_le_one
  have hγs : c.γs ≤ c.γ := min_le_left _ _
  have hγs0 : 0 < c.γs := lt_min c.γ_pos c.γm_pos
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  refine ⟨by rw [c.bil_phi_opK, hw, mul_zero], ?_⟩
  have hdec : c.cen (c.opK f ((ω : ℂ) * I) w) =
      c.meanC w • c.kc f ω + c.cen (c.opK f ((ω : ℂ) * I) (c.cen w)) := by
    conv_lhs => rw [c.decomp w]
    rw [show (fun _ => c.meanC w) = c.meanC w • (fun _ => (1 : ℂ)) by funext θ; simp,
      c.opK_add, c.opK_smul, c.cen_add, c.cen_smul]
    rfl
  have hz : c.nrm (c.cen (c.opK f ((ω : ℂ) * I) (c.cen w))) ≤
      (1 - c.γs + 2 * |ω|) * c.nrm (c.cen w) := by
    have hm : c.meanC (c.cen w) = 0 := c.meanC_cen w
    have e : c.cen (c.opK f ((ω : ℂ) * I) (c.cen w)) =
        c.opP (c.cen w) + c.cen (c.opK f ((ω : ℂ) * I) (c.cen w) - c.opP (c.cen w)) := by
      rw [c.cen_sub, c.cen_opP_of_meanC_eq_zero hm]
      abel
    rw [e]
    have h1 := c.nrm_add_le (c.opP (c.cen w))
      (c.cen (c.opK f ((ω : ℂ) * I) (c.cen w) - c.opP (c.cen w)))
    have h2 := c.nrm_opP_le_gap hm
    have h3 := (c.nrm_cen_le _).trans (c.nrm_opK_sub_opP_le hf.1 hω1 (c.cen w))
    nlinarith
  rw [hdec]
  have h1 := c.nrm_add_le (c.meanC w • c.kc f ω) (c.cen (c.opK f ((ω : ℂ) * I) (c.cen w)))
  rw [c.nrm_smul] at h1
  have h2 := c.norm_meanC_le_of_W f hf hV hω hw
  have h3 := c.nrm_kc_le f hf.1 hω1
  have h4 := c.nrm_psi_le f hf hV hω
  have hn := c.nrm_nonneg (c.cen w)
  have hnψ := c.nrm_nonneg (c.psi f hf hV hω)
  have hnk := c.nrm_nonneg (c.kc f ω)
  have h5 : ‖c.meanC w‖ * c.nrm (c.kc f ω) ≤ 1 / 5 * c.nrm (c.cen w) * (2 * |ω|) := by
    calc ‖c.meanC w‖ * c.nrm (c.kc f ω)
        ≤ (c.nrm (c.psi f hf hV hω) * c.nrm (c.cen w)) * (2 * |ω|) :=
          mul_le_mul h2 h3 hnk (mul_nonneg hnψ hn)
      _ ≤ 1 / 5 * c.nrm (c.cen w) * (2 * |ω|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hn) (by positivity)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c.γs / 2 - 12 / 5 * |ω|) hn]

lemma W_iterate (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16)
    (hωs : |ω| ≤ c.γs / 16) (k : ℕ) {w : Θ → ℂ} (hw : c.bil (c.phi f hf hV hω) w = 0) :
    c.bil (c.phi f hf hV hω) ((c.opK f ((ω : ℂ) * I))^[k] w) = 0 ∧
      c.nrm (c.cen ((c.opK f ((ω : ℂ) * I))^[k] w)) ≤
        (1 - c.γs / 2) ^ k * c.nrm (c.cen w) := by
  induction k with
  | zero => simp [hw]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := c.W_step f hf hV hω hωs h1
    rw [Function.iterate_succ_apply']
    refine ⟨h3, h4.trans ?_⟩
    have hγs : c.γs ≤ c.γ := min_le_left _ _
    have hc : 0 ≤ 1 - c.γs / 2 := by linarith [c.γ_le_one]
    calc (1 - c.γs / 2) * c.nrm (c.cen ((c.opK f ((ω : ℂ) * I))^[k] w))
        ≤ (1 - c.γs / 2) * ((1 - c.γs / 2) ^ k * c.nrm (c.cen w)) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = (1 - c.γs / 2) ^ (k + 1) * c.nrm (c.cen w) := by ring

/-- `c₀ = E_p[φ χ_ω] / E_p[φ²]`. -/
def cc0 (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) : ℂ :=
  c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) /
    c.bil (c.phi f hf hV hω) (c.phi f hf hV hω)

/-- `u₀ = χ_ω - c₀ φ_ω`, the component of `χ_ω` in the bilinear complement of `φ_ω`. -/
def u0 (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    Θ → ℂ :=
  twist f ((ω : ℂ) * I) - c.cc0 f hf hV hω • c.phi f hf hV hω

lemma bil_phi_u0 (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) : c.bil (c.phi f hf hV hω) (c.u0 f hf hV hω) = 0 := by
  unfold u0 cc0
  rw [c.bil_sub_right, c.bil_smul_right, div_mul_cancel₀ _ (c.bil_phi_phi_ne_zero f hf hV hω),
    sub_self]

lemma bil_phi_twist_sub_one (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) - 1 =
      c.meanC (fun θ => twist f ((ω : ℂ) * I) θ - 1) +
        c.bil (c.psi f hf hV hω) (fun θ => twist f ((ω : ℂ) * I) θ - 1) := by
  have hψ := (c.psi_spec f hf hV hω).1
  have hχ : twist f ((ω : ℂ) * I) = (fun _ => 1) + fun θ => twist f ((ω : ℂ) * I) θ - 1 := by
    funext θ; simp
  unfold phi
  conv_lhs => rw [hχ]
  rw [c.bil_add_left, c.bil_add_right, c.bil_add_right, c.bil_const_left, c.bil_const_left,
    c.bil_const_right, c.meanC_const, hψ]
  ring

lemma norm_bil_phi_twist_sub_one_le (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    ‖c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) - 1‖ ≤
      6 / 5 * (|ω| * Real.sqrt (c.vr f)) := by
  have hω1 : |ω| ≤ 1 := by linarith [c.γ_le_one, abs_nonneg ω]
  rw [c.bil_phi_twist_sub_one f hf hV hω]
  have h1 := c.norm_meanC_le (fun θ => twist f ((ω : ℂ) * I) θ - 1)
  have h2 := c.norm_bil_le (c.psi f hf hV hω) (fun θ => twist f ((ω : ℂ) * I) θ - 1)
  have h3 := c.nrm_twist_sub_one_le hf.1 hω1
  have h4 := c.nrm_psi_le f hf hV hω
  have hn := c.nrm_nonneg (fun θ => twist f ((ω : ℂ) * I) θ - 1)
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_le_mul h4 h3 hn (by norm_num : (0 : ℝ) ≤ 1 / 5)]

/-- The decomposition of the characteristic function, with Lemma F.3(ii) and (iii).

With `c₀ = E_p[φ χ] / E_p[φ²]` and `u₀ = χ - c₀ φ`, take `a = c₀ E_p[χ φ]` and
`b_k = E_p[χ 𝖪^k u₀]`. Then (ii) follows from `E_p[φ χ] = 1 + O(|ω| V^{1/2})` and
`E_p[φ²] = 1 + O(|ω| V^{1/2} / γ)`, and (iii) from the contraction of the centred part on the
bilinear complement of `φ` (`W_iterate`). -/
theorem decomposition (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) (hωs : |ω| ≤ c.γs / 16) :
    ∃ (a : ℂ) (b : ℕ → ℂ),
      (∀ k : ℕ, c.bil (twist f (ω * I)) ((c.opK f (ω * I))^[k] (twist f (ω * I))) =
        c.eig f hf hV hω ^ k * a + b k) ∧
      ‖a - 1‖ ≤ 1000 * (|ω| / c.γ + ω ^ 2 * c.vr f) ∧
      ∀ k : ℕ, ‖b k‖ ≤
        1000 * Real.sqrt (c.vr f) * |ω| / c.γs ^ 2 * (1 - c.γs / 2) ^ (k + 1) := by
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hγs : c.γs ≤ c.γ := min_le_left _ _
  have hγs0 : 0 < c.γs := lt_min c.γ_pos c.γm_pos
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hv0 := Real.sqrt_nonneg (c.vr f)
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hv1 : Real.sqrt (c.vr f) ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hV
    rwa [show Real.sqrt (1 / 4) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  have hs : |ω| * Real.sqrt (c.vr f) ≤ |ω| / 2 := by nlinarith
  have hωγ : |ω| ≤ |ω| / c.γ := by rw [le_div_iff₀ hγ]; nlinarith
  have hsγ : |ω| * Real.sqrt (c.vr f) ≤ |ω| * Real.sqrt (c.vr f) / c.γ := by
    rw [le_div_iff₀ hγ]; nlinarith [mul_nonneg hω0 hv0]
  have hYlow : 24 / 25 ≤ ‖c.bil (c.phi f hf hV hω) (c.phi f hf hV hω)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - c.bil (c.phi f hf hV hω) (c.phi f hf hV hω))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h
    linarith [c.norm_bil_phi_phi_sub_one f hf hV hω]
  have hX := c.norm_bil_phi_twist_sub_one_le f hf hV hω
  have hY' := c.norm_bil_phi_phi_sub_one_le_sqrt f hf hV hω
  refine ⟨c.cc0 f hf hV hω * c.bil (twist f ((ω : ℂ) * I)) (c.phi f hf hV hω),
    fun k => c.bil (twist f ((ω : ℂ) * I)) ((c.opK f ((ω : ℂ) * I))^[k] (c.u0 f hf hV hω)),
    ?_, ?_, ?_⟩
  · -- the decomposition
    intro k
    beta_reduce
    have hsplit : twist f ((ω : ℂ) * I) =
        c.cc0 f hf hV hω • c.phi f hf hV hω + c.u0 f hf hV hω := by
      unfold u0; abel
    rw [show (c.opK f ((ω : ℂ) * I))^[k] (twist f ((ω : ℂ) * I)) =
        (c.opK f ((ω : ℂ) * I))^[k] (c.cc0 f hf hV hω • c.phi f hf hV hω + c.u0 f hf hV hω) by
      rw [← hsplit],
      c.iterate_opK_add, c.iterate_opK_smul, c.iterate_phi, c.bil_add_right, c.bil_smul_right,
      c.bil_smul_right]
    ring
  · -- (ii): `a - 1 = ((X - 1)² + 2 (X - 1) - (Y - 1)) / Y`
    have hcc : c.cc0 f hf hV hω * c.bil (twist f ((ω : ℂ) * I)) (c.phi f hf hV hω) - 1 =
        ((c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) - 1) ^ 2 +
          2 * (c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) - 1) -
          (c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) - 1)) /
          c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) := by
      have hne := c.bil_phi_phi_ne_zero f hf hV hω
      unfold cc0
      rw [c.bil_comm (twist f ((ω : ℂ) * I))]
      field_simp
      ring
    rw [hcc]
    generalize c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I)) = X at hX ⊢
    generalize c.bil (c.phi f hf hV hω) (c.phi f hf hV hω) = Y at hYlow hY' ⊢
    rw [norm_div]
    have hnum : ‖(X - 1) ^ 2 + 2 * (X - 1) - (Y - 1)‖ ≤ ‖X - 1‖ ^ 2 + 2 * ‖X - 1‖ + ‖Y - 1‖ := by
      calc ‖(X - 1) ^ 2 + 2 * (X - 1) - (Y - 1)‖
          ≤ ‖(X - 1) ^ 2 + 2 * (X - 1)‖ + ‖Y - 1‖ := norm_sub_le _ _
        _ ≤ ‖(X - 1) ^ 2‖ + ‖2 * (X - 1)‖ + ‖Y - 1‖ := by
            have := norm_add_le ((X - 1) ^ 2) (2 * (X - 1)); linarith
        _ = ‖X - 1‖ ^ 2 + 2 * ‖X - 1‖ + ‖Y - 1‖ := by rw [norm_pow, norm_mul]; norm_num
    have hx1 : ‖X - 1‖ ≤ 3 / 5 * |ω| := by linarith
    have hx0 := norm_nonneg (X - 1)
    have hx2 : ‖X - 1‖ ^ 2 ≤ ‖X - 1‖ := by nlinarith
    have hy1 : ‖Y - 1‖ ≤ 1 / 2 * (|ω| / c.γ) := by
      calc ‖Y - 1‖ ≤ |ω| * Real.sqrt (c.vr f) / c.γ := hY'
        _ ≤ (|ω| / 2) / c.γ := div_le_div_of_nonneg_right hs hγ.le
        _ = 1 / 2 * (|ω| / c.γ) := by ring
    have hnum' : ‖(X - 1) ^ 2 + 2 * (X - 1) - (Y - 1)‖ ≤ 23 / 10 * (|ω| / c.γ) := by linarith
    have hωγ0 : 0 ≤ |ω| / c.γ := div_nonneg hω0 hγ.le
    calc ‖(X - 1) ^ 2 + 2 * (X - 1) - (Y - 1)‖ / ‖Y‖
        ≤ ‖(X - 1) ^ 2 + 2 * (X - 1) - (Y - 1)‖ / (24 / 25) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hYlow
      _ ≤ 23 / 10 * (|ω| / c.γ) / (24 / 25) := div_le_div_of_nonneg_right hnum' (by norm_num)
      _ ≤ 1000 * (|ω| / c.γ + ω ^ 2 * c.vr f) := by
          have h1 : 0 ≤ ω ^ 2 * c.vr f := mul_nonneg (sq_nonneg _) hV0
          linarith
  · -- (iii)
    intro k
    beta_reduce
    have hW := c.W_iterate f hf hV hω hωs k (c.bil_phi_u0 f hf hV hω)
    have hnW := c.nrm_le_of_W f hf hV hω hW.1
    have hb := c.norm_bil_le (twist f ((ω : ℂ) * I))
      ((c.opK f ((ω : ℂ) * I))^[k] (c.u0 f hf hV hω))
    rw [c.nrm_twist f ω, one_mul] at hb
    have hc0 : ‖c.cc0 f hf hV hω‖ ≤ 2 := by
      unfold cc0
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hYlow)]
      have h := norm_sub_norm_le (c.bil (c.phi f hf hV hω) (twist f ((ω : ℂ) * I))) 1
      rw [norm_one] at h
      linarith
    have hcu : c.nrm (c.cen (c.u0 f hf hV hω)) ≤ 11 * (|ω| * Real.sqrt (c.vr f)) / c.γ := by
      have e : c.cen (c.u0 f hf hV hω) =
          c.cen (fun θ => twist f ((ω : ℂ) * I) θ - 1) - c.cc0 f hf hV hω • c.psi f hf hV hω := by
        unfold u0
        rw [c.cen_sub, c.cen_smul, c.cen_phi f hf hV hω]
        congr 1
        have h1 : (fun θ => twist f ((ω : ℂ) * I) θ - 1) =
            twist f ((ω : ℂ) * I) - fun _ => (1 : ℂ) := by
          funext θ; simp
        rw [h1, c.cen_sub, c.cen_const, sub_zero]
      rw [e]
      have h1 := c.nrm_sub_le (c.cen (fun θ => twist f ((ω : ℂ) * I) θ - 1))
        (c.cc0 f hf hV hω • c.psi f hf hV hω)
      rw [c.nrm_smul] at h1
      have h2 := (c.nrm_cen_le _).trans (c.nrm_twist_sub_one_le hf.1 hω1)
      have h4 := c.nrm_psi_le_sqrt f hf hV hω
      have h5 : ‖c.cc0 f hf hV hω‖ * c.nrm (c.psi f hf hV hω) ≤
          2 * (5 * |ω| * Real.sqrt (c.vr f) / c.γ) :=
        mul_le_mul hc0 h4 (c.nrm_nonneg _) (by norm_num)
      have e2 : 2 * (5 * |ω| * Real.sqrt (c.vr f) / c.γ) =
          10 * (|ω| * Real.sqrt (c.vr f) / c.γ) := by ring
      have e3 : 11 * (|ω| * Real.sqrt (c.vr f)) / c.γ =
          11 * (|ω| * Real.sqrt (c.vr f) / c.γ) := by ring
      rw [e3]
      linarith
    have hq0 : 0 ≤ 1 - c.γs / 2 := by linarith
    have hq1 : 1 / 2 ≤ 1 - c.γs / 2 := by linarith
    have hpk := pow_nonneg hq0 k
    have hnψ := c.nrm_psi_le f hf hV hω
    have hbk : ‖c.bil (twist f ((ω : ℂ) * I)) ((c.opK f ((ω : ℂ) * I))^[k] (c.u0 f hf hV hω))‖ ≤
        66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k * (1 / c.γ) := by
      calc _ ≤ c.nrm ((c.opK f ((ω : ℂ) * I))^[k] (c.u0 f hf hV hω)) := hb
        _ ≤ (1 + c.nrm (c.psi f hf hV hω)) *
              c.nrm (c.cen ((c.opK f ((ω : ℂ) * I))^[k] (c.u0 f hf hV hω))) := hnW
        _ ≤ 6 / 5 * ((1 - c.γs / 2) ^ k * c.nrm (c.cen (c.u0 f hf hV hω))) :=
            mul_le_mul (by linarith) hW.2 (c.nrm_nonneg _) (by norm_num)
        _ ≤ 6 / 5 * ((1 - c.γs / 2) ^ k * (11 * (|ω| * Real.sqrt (c.vr f)) / c.γ)) := by
            have := mul_le_mul_of_nonneg_left hcu hpk
            linarith
        _ = 66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k * (1 / c.γ) := by ring
    have hγs2 : c.γs ^ 2 ≤ c.γ := by nlinarith
    have hinv : 1 / c.γ ≤ 1 / c.γs ^ 2 := one_div_le_one_div_of_le (pow_pos hγs0 2) hγs2
    have hA : 0 ≤ 66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hω0 hv0)) hpk
    calc _ ≤ 66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k * (1 / c.γ) := hbk
      _ ≤ 66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k * (1 / c.γs ^ 2) :=
          mul_le_mul_of_nonneg_left hinv hA
      _ ≤ 1000 * Real.sqrt (c.vr f) * |ω| / c.γs ^ 2 * (1 - c.γs / 2) ^ (k + 1) := by
          rw [pow_succ (1 - c.γs / 2) k]
          have h1 : 0 ≤ |ω| * Real.sqrt (c.vr f) * (1 - c.γs / 2) ^ k / c.γs ^ 2 :=
            div_nonneg (mul_nonneg (mul_nonneg hω0 hv0) hpk) (pow_pos hγs0 2).le
          have e1 : 66 / 5 * (|ω| * Real.sqrt (c.vr f)) * (1 - c.γs / 2) ^ k * (1 / c.γs ^ 2) =
              66 / 5 * (|ω| * Real.sqrt (c.vr f) * (1 - c.γs / 2) ^ k / c.γs ^ 2) := by ring
          have e2 : 1000 * Real.sqrt (c.vr f) * |ω| / c.γs ^ 2 *
              ((1 - c.γs / 2) ^ k * (1 - c.γs / 2)) =
              1000 * (1 - c.γs / 2) *
                (|ω| * Real.sqrt (c.vr f) * (1 - c.γs / 2) ^ k / c.γs ^ 2) := by
            ring
          rw [e1, e2]
          nlinarith only [mul_nonneg (sub_nonneg.2 hq1) h1, h1]


/-! ### Part (i): the second-order expansion of `λ_ω` -/

/-- `χ̃ = χ_ω - 1`. -/
def chit (ω : ℝ) : Θ → ℂ := fun θ => twist f ((ω : ℂ) * I) θ - 1

/-- `j = (iω/2) f`, the first-order term of `χ̃`. -/
def jf (ω : ℝ) : Θ → ℂ := fun θ => (ω : ℂ) * I / 2 * (f θ : ℂ)

/-- `r₂ = χ̃ - j`. -/
def r2 (ω : ℝ) : Θ → ℂ := fun θ => chit f ω θ - jf f ω θ

/-- `g = f + P f`, as a complex function. -/
def gc : Θ → ℂ := fun θ => ((f θ + c.opPr f θ : ℝ) : ℂ)

omit [Fintype Θ] in
lemma jf_eq_smul (ω : ℝ) : jf f ω = ((ω : ℂ) * I / 2) • fun θ => (f θ : ℂ) := by
  funext θ; simp [jf]

omit [Fintype Θ] in
lemma chit_eq (ω : ℝ) : chit f ω = jf f ω + r2 f ω := by
  funext θ; simp [r2]

omit [Fintype Θ] in
lemma norm_omegaI_half (ω : ℝ) : ‖(ω : ℂ) * I / 2‖ = |ω| / 2 := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one]
  norm_num

lemma meanC_ofReal (u : Θ → ℝ) : c.meanC (fun θ => (u θ : ℂ)) = (c.meanR u : ℂ) := by
  simp [meanC, meanR]

lemma opP_ofReal (u : Θ → ℝ) : c.opP (fun θ => (u θ : ℂ)) = fun θ => (c.opPr u θ : ℂ) := by
  funext θ; simp [opP, opPr]

lemma bil_ofReal (u v : Θ → ℝ) :
    c.bil (fun θ => (u θ : ℂ)) (fun θ => (v θ : ℂ)) = ((∑ θ, c.p θ * u θ * v θ : ℝ) : ℂ) := by
  simp only [bil]
  push_cast
  exact Finset.sum_congr rfl fun θ _ => by ring

lemma meanC_jf (hf0 : c.meanR f = 0) (ω : ℝ) : c.meanC (jf f ω) = 0 := by
  rw [jf_eq_smul, c.meanC_smul, c.meanC_ofReal, hf0, Complex.ofReal_zero, mul_zero]

lemma nrm_jf (ω : ℝ) : c.nrm (jf f ω) = |ω| / 2 * Real.sqrt (c.vr f) := by
  rw [jf_eq_smul, c.nrm_smul, c.nrm_ofReal, norm_omegaI_half]

lemma norm_meanC_le_sum (u : Θ → ℂ) : ‖c.meanC u‖ ≤ ∑ θ, c.p θ * ‖u θ‖ := by
  unfold meanC
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun θ _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c.p_pos θ)]

lemma nrm_le_of_le_abs {u : Θ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ θ, ‖u θ‖ ≤ M * |f θ|) :
    c.nrm u ≤ M * Real.sqrt (c.vr f) := by
  rw [nrm, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  apply Real.sqrt_le_sqrt
  unfold nsq vr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  have h0 := norm_nonneg (u θ)
  have h1 : ‖u θ‖ ^ 2 ≤ (M * |f θ|) ^ 2 := pow_le_pow_left₀ h0 (hu θ) 2
  have h2 : (M * |f θ|) ^ 2 = M ^ 2 * f θ ^ 2 := by rw [mul_pow, sq_abs]
  have hp := (c.p_pos θ).le
  nlinarith

omit [Fintype Θ] in
/-- `|r₂| ≤ (ω²/4) |f|`. -/
lemma norm_r2_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) (θ : Θ) :
    ‖r2 f ω θ‖ ≤ ω ^ 2 / 4 * |f θ| := by
  have hx : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ = |ω| * |f θ| / 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    norm_num
  have hf1 := hf θ
  have h0 := abs_nonneg (f θ)
  have hω0 := abs_nonneg ω
  have h1 : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ ≤ 1 := by rw [hx]; nlinarith
  have h := Complex.norm_exp_sub_one_sub_id_le h1
  have e : r2 f ω θ =
      Complex.exp ((ω : ℂ) * I * (f θ : ℂ) / 2) - 1 - (ω : ℂ) * I * (f θ : ℂ) / 2 := by
    simp only [r2, chit, jf, twist]
    ring
  rw [e]
  refine h.trans ?_
  rw [hx]
  have hsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  have e2 : (|ω| * |f θ| / 2) ^ 2 = ω ^ 2 / 4 * (|f θ| * |f θ|) := by rw [← hsq]; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

omit [Fintype Θ] in
/-- `|r₂ + ω² f²/8| ≤ |ω|³ f² / 36`: the third-order remainder of the exponential. -/
lemma norm_r3_le (hf : ∀ θ, |f θ| ≤ 1) {ω : ℝ} (hω : |ω| ≤ 1) (θ : Θ) :
    ‖r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ)‖ ≤ |ω| ^ 3 / 36 * f θ ^ 2 := by
  have hx : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ = |ω| * |f θ| / 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    norm_num
  have hf1 := hf θ
  have h0 := abs_nonneg (f θ)
  have hω0 := abs_nonneg ω
  have h1 : ‖(ω : ℂ) * I * (f θ : ℂ) / 2‖ ≤ 1 := by rw [hx]; nlinarith
  have h := Complex.exp_bound h1 (by norm_num : 0 < 3)
  have hsum : (∑ m ∈ Finset.range 3, ((ω : ℂ) * I * (f θ : ℂ) / 2) ^ m / (m.factorial : ℂ)) =
      1 + (ω : ℂ) * I * (f θ : ℂ) / 2 + ((ω : ℂ) * I * (f θ : ℂ) / 2) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one]
  rw [hsum] at h
  have h2 : ‖Complex.exp ((ω : ℂ) * I * (f θ : ℂ) / 2) - (1 + (ω : ℂ) * I * (f θ : ℂ) / 2 +
      ((ω : ℂ) * I * (f θ : ℂ) / 2) ^ 2 / 2)‖ ≤ (|ω| * |f θ| / 2) ^ 3 * (2 / 9) := by
    refine h.trans (le_of_eq ?_)
    rw [hx]
    norm_num [Nat.factorial]
  have e : r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ) =
      Complex.exp ((ω : ℂ) * I * (f θ : ℂ) / 2) - (1 + (ω : ℂ) * I * (f θ : ℂ) / 2 +
        ((ω : ℂ) * I * (f θ : ℂ) / 2) ^ 2 / 2) := by
    simp only [r2, chit, jf, twist]
    push_cast
    linear_combination ((ω : ℂ) ^ 2 * (f θ : ℂ) ^ 2 / 8) * Complex.I_sq
  rw [e]
  refine h2.trans ?_
  have hf3 : |f θ| ^ 3 ≤ f θ ^ 2 := by
    rw [← sq_abs (f θ)]
    nlinarith [pow_nonneg h0 2]
  have hω3 := pow_nonneg hω0 3
  nlinarith [mul_le_mul_of_nonneg_left hf3 hω3]

/-- `E_p[𝖪_ω 1] - 1 = 2 E_p χ̃ + E_p[χ̃ P χ̃]`. -/
lemma ka_sub_one_eq (ω : ℝ) :
    c.ka f ω - 1 = 2 * c.meanC (chit f ω) + c.bil (chit f ω) (c.opP (chit f ω)) := by
  have h1 := congrArg c.meanC (c.opK_one_sub_one f ω)
  rw [c.meanC_sub, c.meanC_const, c.meanC_add, c.meanC_add, c.meanC_opP] at h1
  have h2 : c.meanC (fun θ => (twist f ((ω : ℂ) * I) θ - 1) *
      c.opP (fun θ => twist f ((ω : ℂ) * I) θ - 1) θ) =
      c.bil (chit f ω) (c.opP (chit f ω)) := rfl
  rw [h2] at h1
  have h3 : c.meanC (fun θ => twist f ((ω : ℂ) * I) θ - 1) = c.meanC (chit f ω) := rfl
  rw [h3] at h1
  unfold ka
  rw [h1]
  ring

/-- `č = (iω/2) g + e` with `e = Π^⊥ r₂ + Π^⊥ P r₂ + Π^⊥(χ̃ P χ̃)`. -/
lemma kc_decomp (hf0 : c.meanR f = 0) (ω : ℝ) :
    c.kc f ω = ((ω : ℂ) * I / 2) • c.gc f +
      (c.cen (r2 f ω) + c.cen (c.opP (r2 f ω)) +
        c.cen (fun θ => chit f ω θ * c.opP (chit f ω) θ)) := by
  have hj := c.meanC_jf f hf0 ω
  have hcχ : c.cen (chit f ω) = jf f ω + c.cen (r2 f ω) := by
    rw [chit_eq, c.cen_add, c.cen_of_meanC_eq_zero hj]
  have hcPχ : c.cen (c.opP (chit f ω)) = c.opP (jf f ω) + c.cen (c.opP (r2 f ω)) := by
    rw [chit_eq, c.opP_add, c.cen_add,
      c.cen_of_meanC_eq_zero (show c.meanC (c.opP (jf f ω)) = 0 by rw [c.meanC_opP, hj])]
  have hjg : jf f ω + c.opP (jf f ω) = ((ω : ℂ) * I / 2) • c.gc f := by
    rw [jf_eq_smul, c.opP_smul, c.opP_ofReal, ← smul_add]
    congr 1
    funext θ
    simp [gc]
  have h1 : c.kc f ω = c.cen (c.opK f ((ω : ℂ) * I) (fun _ => 1) - fun _ => 1) := by
    rw [c.cen_sub, c.cen_const, sub_zero]; rfl
  rw [h1, c.opK_one_sub_one f ω]
  change c.cen (chit f ω + c.opP (chit f ω) + fun θ => chit f ω θ * c.opP (chit f ω) θ) = _
  rw [c.cen_add, c.cen_add, hcχ, hcPχ, ← hjg]
  abel

/-- The expansion of `E_p[𝖪_ω 1]`: `E_p[𝖪_ω 1] - 1 + (ω²/4)(V + ⟨f, P f⟩)` is of order
`|ω|³ V`. -/
lemma norm_ka_expansion_le (hf : c.IsCenteredUnit f) {ω : ℝ} (hω116 : |ω| ≤ 1 / 16) :
    ‖c.ka f ω - 1 + (((ω ^ 2 / 4) * (c.vr f + ∑ θ, c.p θ * f θ * c.opPr f θ) : ℝ) : ℂ)‖ ≤
      1 / 2 * (|ω| ^ 3 * c.vr f) := by
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hvsq : Real.sqrt (c.vr f) ^ 2 = c.vr f := Real.sq_sqrt hV0
  have hωsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  have hr2 : c.nrm (r2 f ω) ≤ ω ^ 2 / 4 * Real.sqrt (c.vr f) :=
    c.nrm_le_of_le_abs f (by positivity) (fun θ => norm_r2_le f hf.1 hω1 θ)
  have hmeanχ : 2 * c.meanC (chit f ω) + ((ω ^ 2 / 4 * c.vr f : ℝ) : ℂ) =
      2 * c.meanC (fun θ => r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ)) := by
    have e1 : c.meanC (fun θ => r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ)) =
        c.meanC (r2 f ω) + ((ω ^ 2 / 8 * c.vr f : ℝ) : ℂ) := by
      unfold meanC vr
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [chit_eq, c.meanC_add, c.meanC_jf f hf.2, zero_add, e1]
    push_cast
    ring
  have hjj : c.bil (jf f ω) (c.opP (jf f ω)) =
      -((ω ^ 2 / 4 * ∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ) := by
    rw [jf_eq_smul, c.opP_smul, c.bil_smul_left, c.bil_smul_right, c.opP_ofReal, c.bil_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination
      ((ω : ℂ) ^ 2 / 4 * ((∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ)) * Complex.I_sq
  have hbilχ : c.bil (chit f ω) (c.opP (chit f ω)) +
      ((ω ^ 2 / 4 * ∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ) =
      c.bil (jf f ω) (c.opP (r2 f ω)) + c.bil (r2 f ω) (c.opP (jf f ω)) +
        c.bil (r2 f ω) (c.opP (r2 f ω)) := by
    rw [chit_eq, c.opP_add, c.bil_add_left, c.bil_add_right, c.bil_add_right, hjj]
    ring
  have hsplit : (((ω ^ 2 / 4) * (c.vr f + ∑ θ, c.p θ * f θ * c.opPr f θ) : ℝ) : ℂ) =
      ((ω ^ 2 / 4 * c.vr f : ℝ) : ℂ) + ((ω ^ 2 / 4 * ∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]; congr 1; ring
  rw [c.ka_sub_one_eq f ω, hsplit,
    show 2 * c.meanC (chit f ω) + c.bil (chit f ω) (c.opP (chit f ω)) +
        (((ω ^ 2 / 4 * c.vr f : ℝ) : ℂ) + ((ω ^ 2 / 4 * ∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ)) =
        (2 * c.meanC (chit f ω) + ((ω ^ 2 / 4 * c.vr f : ℝ) : ℂ)) +
          (c.bil (chit f ω) (c.opP (chit f ω)) +
            ((ω ^ 2 / 4 * ∑ θ, c.p θ * f θ * c.opPr f θ : ℝ) : ℂ)) by ring,
    hmeanχ, hbilχ]
  -- the four remainders
  have hm3 : ‖c.meanC (fun θ => r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ))‖ ≤
      |ω| ^ 3 / 36 * c.vr f := by
    refine (c.norm_meanC_le_sum _).trans ?_
    unfold vr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun θ _ => by
      have := norm_r3_le f hf.1 hω1 θ
      have hp := (c.p_pos θ).le
      linarith only [mul_le_mul_of_nonneg_left this hp]
  have hnj := c.nrm_jf f ω
  have hA := (c.norm_bil_le (jf f ω) (c.opP (r2 f ω))).trans
    (mul_le_mul_of_nonneg_left (c.nrm_opP_le _) (c.nrm_nonneg _))
  have hB := (c.norm_bil_le (r2 f ω) (c.opP (jf f ω))).trans
    (mul_le_mul_of_nonneg_left (c.nrm_opP_le _) (c.nrm_nonneg _))
  have hC := (c.norm_bil_le (r2 f ω) (c.opP (r2 f ω))).trans
    (mul_le_mul_of_nonneg_left (c.nrm_opP_le _) (c.nrm_nonneg _))
  have hnr0 := c.nrm_nonneg (r2 f ω)
  have hjr : c.nrm (jf f ω) * c.nrm (r2 f ω) ≤ |ω| / 2 * Real.sqrt (c.vr f) *
      (ω ^ 2 / 4 * Real.sqrt (c.vr f)) := by
    rw [hnj]; exact mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hrr : c.nrm (r2 f ω) * c.nrm (r2 f ω) ≤ (ω ^ 2 / 4 * Real.sqrt (c.vr f)) *
      (ω ^ 2 / 4 * Real.sqrt (c.vr f)) := mul_le_mul hr2 hr2 hnr0 (by positivity)
  have hω3 : |ω| ^ 3 = |ω| * ω ^ 2 := by rw [← hωsq]; ring
  have hω4 : ω ^ 2 * ω ^ 2 ≤ |ω| ^ 3 / 16 := by
    rw [← hωsq]
    nlinarith only [mul_nonneg (pow_nonneg hω0 3) (sub_nonneg.2 hω116), hω0]
  calc ‖2 * c.meanC (fun θ => r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ)) +
        (c.bil (jf f ω) (c.opP (r2 f ω)) + c.bil (r2 f ω) (c.opP (jf f ω)) +
          c.bil (r2 f ω) (c.opP (r2 f ω)))‖
      ≤ 2 * ‖c.meanC (fun θ => r2 f ω θ + ((ω ^ 2 / 8 * f θ ^ 2 : ℝ) : ℂ))‖ +
          (‖c.bil (jf f ω) (c.opP (r2 f ω))‖ + ‖c.bil (r2 f ω) (c.opP (jf f ω))‖ +
            ‖c.bil (r2 f ω) (c.opP (r2 f ω))‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := norm_add_le (c.bil (jf f ω) (c.opP (r2 f ω)) + c.bil (r2 f ω) (c.opP (jf f ω)))
          (c.bil (r2 f ω) (c.opP (r2 f ω)))
        have := norm_add_le (c.bil (jf f ω) (c.opP (r2 f ω))) (c.bil (r2 f ω) (c.opP (jf f ω)))
        linarith
    _ ≤ 1 / 2 * (|ω| ^ 3 * c.vr f) := by
        have hjr' : c.nrm (jf f ω) * c.nrm (r2 f ω) ≤ |ω| ^ 3 / 8 * c.vr f := by
          calc c.nrm (jf f ω) * c.nrm (r2 f ω)
              ≤ |ω| / 2 * Real.sqrt (c.vr f) * (ω ^ 2 / 4 * Real.sqrt (c.vr f)) := hjr
            _ = |ω| * ω ^ 2 / 8 * Real.sqrt (c.vr f) ^ 2 := by ring
            _ = |ω| ^ 3 / 8 * c.vr f := by rw [hvsq, hω3]
        have hrr' : c.nrm (r2 f ω) * c.nrm (r2 f ω) ≤ |ω| ^ 3 / 256 * c.vr f := by
          calc c.nrm (r2 f ω) * c.nrm (r2 f ω)
              ≤ (ω ^ 2 / 4 * Real.sqrt (c.vr f)) * (ω ^ 2 / 4 * Real.sqrt (c.vr f)) := hrr
            _ = ω ^ 2 * ω ^ 2 / 16 * Real.sqrt (c.vr f) ^ 2 := by ring
            _ = ω ^ 2 * ω ^ 2 / 16 * c.vr f := by rw [hvsq]
            _ ≤ |ω| ^ 3 / 256 * c.vr f := by
                linarith only [mul_le_mul_of_nonneg_right hω4 hV0]
        have hrj : c.nrm (r2 f ω) * c.nrm (jf f ω) ≤ |ω| ^ 3 / 8 * c.vr f := by
          rw [mul_comm]; exact hjr'
        linarith only [hm3, hA, hB, hC, hjr', hrj, hrr', mul_nonneg (pow_nonneg hω0 3) hV0]

/-- `‖č - (iω/2) g‖ ≤ (3/2) ω² V^{1/2}`. -/
lemma nrm_kc_sub_gc_le (hf : c.IsCenteredUnit f) {ω : ℝ} (hω1 : |ω| ≤ 1) :
    c.nrm (c.kc f ω - ((ω : ℂ) * I / 2) • c.gc f) ≤ 3 / 2 * (ω ^ 2 * Real.sqrt (c.vr f)) := by
  have hω0 := abs_nonneg ω
  have hωsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  have hχb : ∀ θ, ‖chit f ω θ‖ ≤ |ω| := fun θ =>
    (norm_twist_sub_one hf.1 hω1 θ).trans (mul_le_of_le_one_right hω0 (hf.1 θ))
  have hr2 : c.nrm (r2 f ω) ≤ ω ^ 2 / 4 * Real.sqrt (c.vr f) :=
    c.nrm_le_of_le_abs f (by positivity) (fun θ => norm_r2_le f hf.1 hω1 θ)
  have hnχ : c.nrm (chit f ω) ≤ |ω| * Real.sqrt (c.vr f) := c.nrm_twist_sub_one_le hf.1 hω1
  have he' : c.kc f ω - ((ω : ℂ) * I / 2) • c.gc f = c.cen (r2 f ω) + c.cen (c.opP (r2 f ω)) +
      c.cen (fun θ => chit f ω θ * c.opP (chit f ω) θ) := by
    rw [c.kc_decomp f hf.2 ω]; abel
  rw [he']
  have h1 := c.nrm_add_le (c.cen (r2 f ω) + c.cen (c.opP (r2 f ω)))
    (c.cen (fun θ => chit f ω θ * c.opP (chit f ω) θ))
  have h2 := c.nrm_add_le (c.cen (r2 f ω)) (c.cen (c.opP (r2 f ω)))
  have h3 := (c.nrm_cen_le (r2 f ω)).trans hr2
  have h4 := ((c.nrm_cen_le _).trans (c.nrm_opP_le (r2 f ω))).trans hr2
  have h5 : c.nrm (c.cen (fun θ => chit f ω θ * c.opP (chit f ω) θ)) ≤
      |ω| * (|ω| * Real.sqrt (c.vr f)) := by
    refine (c.nrm_cen_le _).trans ((c.nrm_mul_le hχb hω0 _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((c.nrm_opP_le _).trans hnχ) hω0
  have hω2 : |ω| * (|ω| * Real.sqrt (c.vr f)) = ω ^ 2 * Real.sqrt (c.vr f) := by
    rw [← mul_assoc, ← sq, hωsq]
  linarith

/-- The arithmetic at the end of the proof of part (i), with `a = |ω|`, `v = V^{1/2}`,
`X = ‖x₀‖`, and the norms `Ne`, `N0`, `Nz`, `Nr`, `Np` of `e`, `ψ₀`, `z`, `r`, `ψ`. -/
lemma cubic_arith {γ a ω V v S X Ne N0 Nz Nr Np A Be Bz : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ γ / 16) (hV0 : 0 ≤ V) (hv0 : 0 ≤ v)
    (hvsq : v ^ 2 = V) (hS0 : 0 ≤ S) (hX0 : 0 ≤ X) (_hNe0 : 0 ≤ Ne) (hNr0 : 0 ≤ Nr)
    (hA : A ≤ 1 / 2 * (a ^ 3 * V)) (hBe : Be ≤ Ne * N0) (hBz : Bz ≤ Nz * Nr)
    (hN0 : N0 = a / 2 * X) (hNz : Nz ≤ N0 + Ne / γ) (hNp : Np ≤ 2 * N0 + 2 * (Ne / γ))
    (hNr : Nr ≤ 22 / 5 * a * Np + Ne) (hne : Ne ≤ 3 / 2 * (ω ^ 2 * v))
    (hX2 : γ * X ^ 2 ≤ 2 * S) (hωsq : a ^ 2 = ω ^ 2) :
    A + Be + Bz ≤ 1000 * (S + V) * a ^ 3 / γ := by
  have hu0 : 0 ≤ a / γ := div_nonneg ha0 hγ.le
  have hu1 : a / γ ≤ 1 / 16 := by rw [div_le_iff₀ hγ]; linarith
  have hωu : ω ^ 2 = a * (a / γ * γ) := by rw [div_mul_cancel₀ _ hγ.ne', ← hωsq]; ring
  have hEγ : Ne / γ ≤ 3 / 2 * (a * v * (a / γ)) := by
    rw [div_le_iff₀ hγ]
    have h := hne
    rw [hωu] at h
    have e1 : 3 / 2 * (a * v * (a / γ)) * γ = 3 / 2 * (a * (a / γ * γ) * v) := by ring
    rw [e1]
    exact h
  have hT0 : 0 ≤ S / γ := div_nonneg hS0 hγ.le
  have hXT : X ^ 2 ≤ 2 * (S / γ) := by
    rw [show 2 * (S / γ) = 2 * S / γ by ring, le_div_iff₀ hγ]
    linarith
  have htarget : 1000 * a ^ 3 * (S / γ + V) ≤ 1000 * (S + V) * a ^ 3 / γ := by
    have e1 : 1000 * (S + V) * a ^ 3 / γ = 1000 * a ^ 3 * (S / γ + V / γ) := by ring
    have hVγ : V ≤ V / γ := by
      rw [le_div_iff₀ hγ]; linarith only [mul_nonneg hV0 (sub_nonneg.2 hγ1)]
    rw [e1]
    linarith only [mul_le_mul_of_nonneg_left hVγ (pow_nonneg ha0 3)]
  refine le_trans ?_ htarget
  have hQ : Nz ≤ a / 2 * X + 3 / 2 * (a * v * (a / γ)) := by
    rw [hN0] at hNz; linarith only [hNz, hEγ]
  have hP : Np ≤ a * X + 3 * (a * v * (a / γ)) := by
    rw [hN0] at hNp; linarith only [hNp, hEγ]
  have hR : Nr ≤ 22 / 5 * a * (a * X + 3 * (a * v * (a / γ))) + 3 / 2 * (a ^ 2 * v) := by
    have h3 := mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22 / 5) ha0)
    rw [hωsq]
    linarith only [hNr, h3, hne]
  have hQ0 : 0 ≤ a / 2 * X + 3 / 2 * (a * v * (a / γ)) :=
    add_nonneg (mul_nonneg (div_nonneg ha0 (by norm_num)) hX0)
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha0 hv0) hu0))
  have hzr := mul_le_mul hQ hR hNr0 hQ0
  have hep : Ne * N0 ≤ 3 / 2 * (a ^ 2 * v) * (a / 2 * X) := by
    rw [hN0, hωsq]
    exact mul_le_mul_of_nonneg_right hne (mul_nonneg (div_nonneg ha0 (by norm_num)) hX0)
  have hvX : v * X ≤ (V + 2 * (S / γ)) / 2 := by
    linarith only [sq_nonneg (v - X), hvsq, hXT]
  have ha3 := pow_nonneg ha0 3
  have hS : 0 ≤ V + 2 * (S / γ) := by linarith
  have hu2 : (a / γ) ^ 2 ≤ 1 / 256 := by nlinarith only [hu0, hu1]
  have B1 := mul_le_mul_of_nonneg_left hXT ha3
  have B2 := mul_le_mul_of_nonneg_left hvX ha3
  have B3 := mul_le_mul_of_nonneg_left hvX (mul_nonneg ha3 hu0)
  have B3' := mul_le_mul_of_nonneg_left hu1 (mul_nonneg ha3 hS)
  have B4 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg ha3 hV0)
  have B5 := mul_le_mul_of_nonneg_left hu1 (mul_nonneg ha3 hV0)
  have hexp : (a / 2 * X + 3 / 2 * (a * v * (a / γ))) *
      (22 / 5 * a * (a * X + 3 * (a * v * (a / γ))) + 3 / 2 * (a ^ 2 * v)) =
      11 / 5 * (a ^ 3 * X ^ 2) + 66 / 5 * (a ^ 3 * (a / γ) * (v * X)) +
        3 / 4 * (a ^ 3 * (v * X)) + 99 / 5 * (a ^ 3 * v ^ 2 * (a / γ) ^ 2) +
        9 / 4 * (a ^ 3 * v ^ 2 * (a / γ)) := by ring
  rw [hvsq] at hexp
  have hepx : 3 / 2 * (a ^ 2 * v) * (a / 2 * X) = 3 / 4 * (a ^ 3 * (v * X)) := by ring
  linarith only [hA, hBe, hep, hepx, hBz, hzr, hexp, B1, B2, B3, B3', B4, B5,
    mul_nonneg ha3 hT0, mul_nonneg ha3 hV0]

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

/-- The real side of part (i): with `h = 𝔉 f` and `x₀ = 2h - f`, `x₀ - P x₀ = f + P f`,
`E_p x₀ = 0`, `E_p[(f + P f) x₀] = 2σ² - V - ⟨f, P f⟩`, `⟨f, P f⟩ ≥ -V` and
`γ ‖x₀‖² ≤ E_p[(f + P f) x₀]`. -/
lemma x0_facts (hf : c.IsCenteredUnit f) {h : Θ → ℝ} (hmh : c.meanR h = 0)
    (hhf : ∀ θ, h θ - c.opPr h θ = f θ)
    (hσ : c.sigma2 f = 2 * ∑ θ, c.p θ * f θ * h θ - c.vr f) :
    (∀ θ, (2 * h θ - f θ) - c.opPr (fun θ => 2 * h θ - f θ) θ = f θ + c.opPr f θ) ∧
      ∑ θ, c.p θ * (2 * h θ - f θ) = 0 ∧
      ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) =
        2 * c.sigma2 f - c.vr f - ∑ θ, c.p θ * f θ * c.opPr f θ ∧
      -c.vr f ≤ ∑ θ, c.p θ * f θ * c.opPr f θ ∧
      c.γ * ∑ θ, c.p θ * (2 * h θ - f θ) ^ 2 ≤
        ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) := by
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hPh : ∀ θ, c.opPr h θ = h θ - f θ := fun θ => by linarith [hhf θ]
  have hx0P : ∀ θ, c.opPr (fun θ => 2 * h θ - f θ) θ = 2 * c.opPr h θ - c.opPr f θ := by
    intro θ
    unfold opPr
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ' _ => by ring
  have hx0g : ∀ θ, (2 * h θ - f θ) - c.opPr (fun θ => 2 * h θ - f θ) θ = f θ + c.opPr f θ := by
    intro θ; rw [hx0P, hPh]; ring
  have hmx0 : ∑ θ, c.p θ * (2 * h θ - f θ) = 0 := by
    have e : ∑ θ, c.p θ * (2 * h θ - f θ) = 2 * c.meanR h - c.meanR f := by
      unfold meanR
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [e, hmh, hf.2]; ring
  have hsymfh : ∑ θ, c.p θ * f θ * c.opPr h θ = ∑ θ, c.p θ * c.opPr f θ * h θ :=
    c.sum_mul_opPr_symm f h
  have hG : ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) =
      2 * c.sigma2 f - c.vr f - ∑ θ, c.p θ * f θ * c.opPr f θ := by
    have e1 : ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) =
        2 * ∑ θ, c.p θ * f θ * h θ - ∑ θ, c.p θ * f θ ^ 2 +
          2 * ∑ θ, c.p θ * c.opPr f θ * h θ - ∑ θ, c.p θ * f θ * c.opPr f θ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    have e2 : ∑ θ, c.p θ * c.opPr f θ * h θ = ∑ θ, c.p θ * f θ * h θ - ∑ θ, c.p θ * f θ ^ 2 := by
      rw [← hsymfh, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ _ => by rw [hPh θ]; ring
    rw [e1, e2, hσ]
    unfold vr
    ring
  have hSpf : -c.vr f ≤ ∑ θ, c.p θ * f θ * c.opPr f θ := by
    have h1 := c.gap_lower f hf.2
    have hγm := c.γm_pos
    have h2 : (-1 + c.γm) * c.vr f ≤ ∑ θ, c.p θ * f θ * c.opPr f θ := h1
    linarith only [h2, mul_nonneg c.γm_pos.le hV0]
  have hx0n : c.γ * ∑ θ, c.p θ * (2 * h θ - f θ) ^ 2 ≤
      ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) := by
    have hg := c.gap_upper (fun θ => 2 * h θ - f θ) hmx0
    beta_reduce at hg
    have e : ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) =
        ∑ θ, c.p θ * (2 * h θ - f θ) ^ 2 -
          ∑ θ, c.p θ * (2 * h θ - f θ) * ∑ θ', c.P θ θ' * (2 * h θ' - f θ') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← hx0g θ]
      simp only [opPr]
      ring
    rw [e]
    linarith
  exact ⟨hx0g, hmx0, hG, hSpf, hx0n⟩

set_option maxHeartbeats 800000 in
-- The proof of part (i) is long; it needs more than the default heartbeats.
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
  have hγ := c.γ_pos
  have hγ1 := c.γ_le_one
  have hω0 := abs_nonneg ω
  have hω1 : |ω| ≤ 1 := by linarith
  have hω116 : |ω| ≤ 1 / 16 := by linarith
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hv0 := Real.sqrt_nonneg (c.vr f)
  have hvsq : Real.sqrt (c.vr f) ^ 2 = c.vr f := Real.sq_sqrt hV0
  have hσ0 := c.sigma2_nonneg f hf
  have hωsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  -- Step 1: the real functions `h = 𝔉 f` and `x₀ = 2h - f`
  obtain ⟨hmh, hhf⟩ := c.fundamental_spec hf.2
  have hσ := c.sigma2_eq f
  generalize Matrix.mulVec c.fundamental f = h at hmh hhf hσ
  obtain ⟨hx0g, hmx0, hG, hSpf, hx0n⟩ := c.x0_facts f hf hmh hhf hσ
  -- Step 2: the complex comparison vector `ψ₀ = (iω/2) x₀`
  obtain ⟨x0c, hx0c⟩ : ∃ u : Θ → ℂ, u = fun θ => ((2 * h θ - f θ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hmx0c : c.meanC x0c = 0 := by
    rw [hx0c, c.meanC_ofReal]
    have : c.meanR (fun θ => 2 * h θ - f θ) = 0 := hmx0
    rw [this, Complex.ofReal_zero]
  have hPx0c : x0c - c.opP x0c = c.gc f := by
    rw [hx0c, c.opP_ofReal]
    funext θ
    simp only [Pi.sub_apply, gc]
    rw [← Complex.ofReal_sub, hx0g θ]
  have hX : c.nrm x0c ^ 2 = ∑ θ, c.p θ * (2 * h θ - f θ) ^ 2 := by
    rw [c.nrm_sq, hx0c]
    simp only [nsq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hX2 : c.γ * c.nrm x0c ^ 2 ≤ 2 * c.sigma2 f := by rw [hX]; linarith
  obtain ⟨ψ0, hψ0⟩ : ∃ u : Θ → ℂ, u = ((ω : ℂ) * I / 2) • x0c := ⟨_, rfl⟩
  have hmψ0 : c.meanC ψ0 = 0 := by rw [hψ0, c.meanC_smul, hmx0c, mul_zero]
  have hPψ0 : ψ0 - c.opP ψ0 = ((ω : ℂ) * I / 2) • c.gc f := by
    rw [hψ0, c.opP_smul, ← smul_sub, hPx0c]
  have hnψ0 : c.nrm ψ0 = |ω| / 2 * c.nrm x0c := by rw [hψ0, c.nrm_smul, norm_omegaI_half]
  -- Step 3: `e = č - (iω/2) g` and its size
  obtain ⟨e, he⟩ : ∃ u : Θ → ℂ, u = c.kc f ω - ((ω : ℂ) * I / 2) • c.gc f := ⟨_, rfl⟩
  have hmg : c.meanC (c.gc f) = 0 := by
    unfold gc
    rw [c.meanC_ofReal]
    have e1 : c.meanR (fun θ => f θ + c.opPr f θ) = c.meanR f + c.meanR (c.opPr f) := by
      unfold meanR
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ => by ring
    rw [e1, c.meanR_opPr, hf.2, add_zero, Complex.ofReal_zero]
  have hme : c.meanC e = 0 := by
    rw [he, c.meanC_sub, c.meanC_kc, c.meanC_smul, hmg, mul_zero, sub_zero]
  have hne : c.nrm e ≤ 3 / 2 * (ω ^ 2 * Real.sqrt (c.vr f)) := by
    rw [he]; exact c.nrm_kc_sub_gc_le f hf hω1
  -- Step 4: `E_p[𝖪 1] - 1 + (ω²/4)(V + ⟨f, P f⟩)` is of order `|ω|³ V`
  have hEA := c.norm_ka_expansion_le f hf hω116
  -- Step 5: the solution `z_e` of `(Id - P) z_e = e`, from the solver at `ω = 0`
  have h00 : |(0 : ℝ)| ≤ 1 := by simp
  have hadm0 : ‖(1 : ℂ) - 1‖ + 2 * |(0 : ℝ)| < c.γ := by simpa using hγ
  obtain ⟨hmze, hsze⟩ := c.resolv_spec f hf.1 h00 hadm0 hme
  have hnze := c.nrm_resolv_le f hf.1 h00 hadm0 hme
  generalize c.resolv f 0 1 e = ze at hmze hsze hnze
  have hmz : c.meanC (ze - c.opP ze) = 0 := by
    rw [c.meanC_sub, hmze, c.meanC_opP, hmze, sub_zero]
  rw [c.opK_zero, one_smul, c.cen_of_meanC_eq_zero hmz] at hsze
  rw [sub_self, norm_zero, abs_zero, mul_zero, sub_zero, sub_zero] at hnze
  -- Step 6: `d = ψ - ψ₀` solves `(Id - P) d = r`, with `r` small
  obtain ⟨hmψ, hsψ⟩ := c.psi_spec f hf hV hω
  have hmd : c.meanC (c.psi f hf hV hω - ψ0) = 0 := by rw [c.meanC_sub, hmψ, hmψ0, sub_zero]
  have hr : (c.psi f hf hV hω - ψ0) - c.opP (c.psi f hf hV hω - ψ0) =
      (1 - c.eig f hf hV hω) • c.psi f hf hV hω + e +
        c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω) - c.opP (c.psi f hf hV hω)) := by
    have h1 : c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω)) =
        c.eig f hf hV hω • c.psi f hf hV hω - c.kc f ω := by
      have h := hsψ
      rw [c.cen_sub, c.cen_smul, c.cen_of_meanC_eq_zero hmψ] at h
      rw [← h]; abel
    have h2 : c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω)) =
        c.opP (c.psi f hf hV hω) + c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω) -
          c.opP (c.psi f hf hV hω)) := by
      rw [c.cen_sub, c.cen_opP_of_meanC_eq_zero hmψ]; abel
    have h3 : c.opP (c.psi f hf hV hω) = c.eig f hf hV hω • c.psi f hf hV hω - c.kc f ω -
        c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω) - c.opP (c.psi f hf hV hω)) := by
      rw [← h1, h2]; abel
    rw [c.opP_sub]
    conv_lhs => rw [h3]
    rw [he]
    conv_rhs => rw [← hPψ0]
    rw [sub_smul, one_smul]
    abel
  have hmdd : c.meanC ((c.psi f hf hV hω - ψ0) - c.opP (c.psi f hf hV hω - ψ0)) = 0 := by
    rw [c.meanC_sub, hmd, c.meanC_opP, hmd, sub_zero]
  have hcd := c.coercive hf.1 h00 1 hmd
  rw [c.opK_zero, one_smul, c.cen_of_meanC_eq_zero hmdd, sub_self, norm_zero, abs_zero,
    mul_zero, sub_zero, sub_zero] at hcd
  -- Step 7: the identity `λ - 1 + σ² ω²/2 = EA + E_p[e ψ₀] + E_p[z r]`, with `z = ψ₀ + z_e`
  have hkcz : c.kc f ω = (ψ0 + ze) - c.opP (ψ0 + ze) := by
    rw [c.opP_add, show ψ0 + ze - (c.opP ψ0 + c.opP ze) = (ψ0 - c.opP ψ0) + (ze - c.opP ze) by
      abel, hPψ0, hsze, he]
    abel
  have hbil_d : c.bil (c.kc f ω) (c.psi f hf hV hω - ψ0) =
      c.bil (ψ0 + ze) ((c.psi f hf hV hω - ψ0) - c.opP (c.psi f hf hV hω - ψ0)) := by
    rw [hkcz, c.bil_sub_left, c.bil_sub_right, ← c.bil_opP_symm,
      c.bil_sub_right (ψ0 + ze) (c.psi f hf hV hω - ψ0) (c.opP (c.psi f hf hV hω - ψ0)),
      c.bil_sub_right (ψ0 + ze) (c.psi f hf hV hω) ψ0]
  have hbil_0 : c.bil (c.kc f ω) ψ0 =
      -((ω ^ 2 / 4 * ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) : ℝ) : ℂ) +
        c.bil e ψ0 := by
    have hkc' : c.kc f ω = ((ω : ℂ) * I / 2) • c.gc f + e := by rw [he]; abel
    rw [hkc', c.bil_add_left, c.bil_smul_left, hψ0, c.bil_smul_right, hx0c]
    unfold gc
    rw [c.bil_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination ((ω : ℂ) ^ 2 / 4 *
      ((∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) : ℝ) : ℂ)) * Complex.I_sq
  have hAB : (((ω ^ 2 / 4) * (c.vr f + ∑ θ, c.p θ * f θ * c.opPr f θ) : ℝ) : ℂ) +
      ((ω ^ 2 / 4 * ∑ θ, c.p θ * (f θ + c.opPr f θ) * (2 * h θ - f θ) : ℝ) : ℂ) =
      (c.sigma2 f : ℂ) * (ω : ℂ) ^ 2 / 2 := by
    rw [← Complex.ofReal_add, hG]
    have e1 : ω ^ 2 / 4 * (c.vr f + ∑ θ, c.p θ * f θ * c.opPr f θ) +
        ω ^ 2 / 4 * (2 * c.sigma2 f - c.vr f - ∑ θ, c.p θ * f θ * c.opPr f θ) =
        c.sigma2 f * ω ^ 2 / 2 := by ring
    rw [e1]
    push_cast
    ring
  have hlam : c.eig f hf hV hω = c.ka f ω + c.bil (c.kc f ω) (c.psi f hf hV hω) :=
    (c.Fmap_eig f hf hV hω).symm
  have hψsplit : c.bil (c.kc f ω) (c.psi f hf hV hω) =
      c.bil (c.kc f ω) ψ0 + c.bil (c.kc f ω) (c.psi f hf hV hω - ψ0) := by
    rw [← c.bil_add_right]; congr 1; abel
  have hmain : c.eig f hf hV hω - 1 + (c.sigma2 f : ℂ) * (ω : ℂ) ^ 2 / 2 =
      (c.ka f ω - 1 + (((ω ^ 2 / 4) * (c.vr f + ∑ θ, c.p θ * f θ * c.opPr f θ) : ℝ) : ℂ)) +
        c.bil e ψ0 +
        c.bil (ψ0 + ze) ((c.psi f hf hV hω - ψ0) - c.opP (c.psi f hf hV hω - ψ0)) := by
    rw [hlam, hψsplit, hbil_0, hbil_d]
    linear_combination (-1 : ℂ) * hAB
  -- Step 8: the bounds
  have hadm := c.eig_adm f hf hV hω
  have hmem := c.eig_mem f hf hV hω
  have hlam1 : ‖1 - c.eig f hf hV hω‖ ≤ 12 / 5 * |ω| := by
    have h := c.norm_Fmap_sub_one_le f hf.1 hω1 hadm
    rw [c.Fmap_eig f hf hV hω] at h
    have hk : 5 * c.γ / 8 ≤ c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω| := by linarith
    have hq : 2 * |ω| / (c.γ - ‖c.eig f hf hV hω - 1‖ - 2 * |ω|) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [norm_sub_rev]
    linarith only [h, mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * |ω|)]
  have hNr : c.nrm ((c.psi f hf hV hω - ψ0) - c.opP (c.psi f hf hV hω - ψ0)) ≤
      22 / 5 * |ω| * c.nrm (c.psi f hf hV hω) + c.nrm e := by
    rw [hr]
    have h1 := c.nrm_add_le ((1 - c.eig f hf hV hω) • c.psi f hf hV hω + e)
      (c.cen (c.opK f ((ω : ℂ) * I) (c.psi f hf hV hω) - c.opP (c.psi f hf hV hω)))
    have h2 := c.nrm_add_le ((1 - c.eig f hf hV hω) • c.psi f hf hV hω) e
    rw [c.nrm_smul] at h2
    have h3 := (c.nrm_cen_le _).trans (c.nrm_opK_sub_opP_le hf.1 hω1 (c.psi f hf hV hω))
    have h4 := mul_le_mul_of_nonneg_right hlam1 (c.nrm_nonneg (c.psi f hf hV hω))
    linarith only [h1, h2, h3, h4]
  have hNd : c.γ * c.nrm (c.psi f hf hV hω - ψ0) ≤
      22 / 5 * |ω| * c.nrm (c.psi f hf hV hω) + c.nrm e := hcd.trans hNr
  have hNψ : c.nrm (c.psi f hf hV hω) ≤ 2 * c.nrm ψ0 + 2 * (c.nrm e / c.γ) := by
    have h1 := c.nrm_add_le ψ0 (c.psi f hf hV hω - ψ0)
    rw [show ψ0 + (c.psi f hf hV hω - ψ0) = c.psi f hf hV hω by abel] at h1
    have hd : c.nrm (c.psi f hf hV hω - ψ0) ≤
        (22 / 5 * |ω| * c.nrm (c.psi f hf hV hω) + c.nrm e) / c.γ := by
      rw [le_div_iff₀ hγ]; linarith
    have hsplit : (22 / 5 * |ω| * c.nrm (c.psi f hf hV hω) + c.nrm e) / c.γ =
        22 / 5 * (|ω| / c.γ) * c.nrm (c.psi f hf hV hω) + c.nrm e / c.γ := by ring
    have hu : |ω| / c.γ ≤ 1 / 16 := by rw [div_le_iff₀ hγ]; linarith
    have hn := c.nrm_nonneg (c.psi f hf hV hω)
    rw [hsplit] at hd
    have hn0 := c.nrm_nonneg ψ0
    have he0 : 0 ≤ c.nrm e / c.γ := div_nonneg (c.nrm_nonneg e) hγ.le
    linarith only [h1, hd, mul_le_mul_of_nonneg_right hu hn, hn0, he0]
  have hNz : c.nrm (ψ0 + ze) ≤ c.nrm ψ0 + c.nrm e / c.γ := by
    have h1 := c.nrm_add_le ψ0 ze
    have h2 : c.nrm ze ≤ c.nrm e / c.γ := by rw [le_div_iff₀ hγ]; linarith
    linarith
  -- Step 9: the arithmetic
  rw [hmain]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact cubic_arith hγ hγ1 hω0 hω hV0 hv0 hvsq hσ0 (c.nrm_nonneg x0c) (c.nrm_nonneg e)
    (c.nrm_nonneg _) hEA (c.norm_bil_le e ψ0) (c.norm_bil_le _ _) hnψ0 hNz hNψ hNr hne hX2 hωsq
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
