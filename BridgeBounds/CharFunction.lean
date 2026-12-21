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
`σ_P² ≥ 0` and `σ_P² + V ≤ 1/(2γ)`, with the facts about `P` and `𝔉` they use, and the deduction
of `lemma_F3`. Not yet proved (`sorry`): `eig_exists`, `eig_simple`, `eig_cubic` and
`decomposition`. Their docstrings give the argument, which needs no complex analysis on a finite
space.
-/

@[expose] public section

namespace BridgeBounds

open Finset Complex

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
    simp [pathWeight, pathFn, Fin.prod_univ_succ, Fin.consEquiv_apply]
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

/-- The eigenvalue near one at a fixed `ω`, with the uniqueness claim of Lemma F.3.

For `|ω| ≤ γ/16`, `𝖪_ω` has an eigenvalue `λ` with `|λ - 1| ≤ 2 ω² (σ² + V)`, and every eigenvalue
`μ` with `|μ - 1| < γ/2` equals `λ`.

Proof plan (the paper's, at the single point `r = iω`; no complex analysis is needed). Split
`u = (E_p u) 1 + ψ` with `E_p ψ = 0` and let `D = Π^⊥ 𝖪_ω` on centred functions. For
`|μ - 1| < γ/2`, `μ - D` is injective, hence invertible, on centred functions, because
`Re⟨ψ, (Id - P) ψ⟩ ≥ γ ‖ψ‖²` and `‖𝖪_ω - P‖ ≤ |ω| ≤ γ/16`. So an eigenvector `u` has `E_p u ≠ 0`,
and its eigenvalue is a fixed point of `F(μ) = E_p[𝖪_ω 1] + E_p[c (μ - D)⁻¹ c]` with
`c = Π^⊥ 𝖪_ω 1`. On the closed disk `|μ - 1| ≤ γ/4`, `F` maps into the disk and is a contraction
(`ContractingWith`); the bound `|E_p[w (μ - D)⁻¹ w]| ≤ (5/3) ⟨w, (Id - P)⁻¹ w⟩` gives
`|F(μ) - 1| ≤ 2 ω² (σ² + V)`. A fixed point with `|μ - 1| < γ/2` satisfies the same bound, so it
lies in the disk and equals `λ`. -/
theorem eig_exists (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    ∃ lam : ℂ, Module.End.HasEigenvalue (c.opKLin f (ω * I)) lam ∧
      ‖lam - 1‖ ≤ 2 * ω ^ 2 * (c.sigma2 f + c.vr f) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin f (ω * I)) μ → ‖μ - 1‖ < c.γ / 2 → μ = lam := by
  sorry

/-- The eigenvalue `λ_ω` of `eig_exists`. -/
def eig (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) : ℂ :=
  Classical.choose (c.eig_exists f hf hV hω)

lemma eig_props (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ} (hω : |ω| ≤ c.γ / 16) :
    Module.End.HasEigenvalue (c.opKLin f (ω * I)) (c.eig f hf hV hω) ∧
      ‖c.eig f hf hV hω - 1‖ ≤ 2 * ω ^ 2 * (c.sigma2 f + c.vr f) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin f (ω * I)) μ → ‖μ - 1‖ < c.γ / 2 →
        μ = c.eig f hf hV hω :=
  Classical.choose_spec (c.eig_exists f hf hV hω)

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

Proof plan: the eigenvectors of `λ_ω` normalized by `E_p φ = 1` are unique (`eig_exists`), the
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
  have hγ' : c.γ ≠ 0 := hγ.ne'
  have hγs : c.γs ≤ c.γ := min_le_left _ _
  have hγs0 : 0 < c.γs := lt_min c.γ_pos c.γm_pos
  have hω' : |ω| ≤ c.γ / 16 := le_trans hω (by linarith)
  obtain ⟨hev, hquad, huniq⟩ := c.eig_props f hf hV hω'
  have hsum : c.sigma2 f + c.vr f ≤ 1 / (2 * c.γ) := c.sigma2_add_vr_le f hf hV
  have hσ0 : 0 ≤ c.sigma2 f := c.sigma2_nonneg f hf
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  refine ⟨c.eig f hf hV hω', hev, ?_, huniq, c.eig_simple f hf hV hω', ?_⟩
  · -- `‖λ - 1‖ ≤ 2 ω² (σ² + V) ≤ 2 (γ/16)² / (2γ) = γ/256 < γ/2`
    have hω2 : ω ^ 2 ≤ (c.γ / 16) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg ω) hω' 2
      rwa [sq_abs] at h
    calc ‖c.eig f hf hV hω' - 1‖ ≤ 2 * ω ^ 2 * (c.sigma2 f + c.vr f) := hquad
      _ ≤ 2 * (c.γ / 16) ^ 2 * (1 / (2 * c.γ)) :=
          mul_le_mul (by linarith) hsum (by linarith) (by positivity)
      _ = c.γ / 256 := by field_simp; ring
      _ < c.γ / 2 := by linarith
  · obtain ⟨a, b, hdec, ha, hb⟩ := c.decomposition f hf hV hω' hω
    refine ⟨a, b, fun k => ?_, c.eig_cubic f hf hV hω', ha, hb⟩
    rw [c.charFun_eq_bil f ω k]
    exact hdec k
end

end BridgeBounds

end
