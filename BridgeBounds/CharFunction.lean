/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib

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

The definitions and the statement are complete. The proof is split into the lemmas below; the
lemmas whose proof is `sorry` carry the paper's argument in a comment and are filled in by later
drops:
`charFun_eq_bil`, `sigma2_nonneg`, `sigma2_add_vr_le`, `eig_spec`, `eig_cubic`,
`eig_unique_half`, `eig_simple`, `decomposition`.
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

/-- The Markov property: `charFun f ω k = E_p[χ_ω · 𝖪_ω^k χ_ω]`, which the paper writes as
`⟨χ̄_ω, 𝖪_ω^{n-1} χ_ω⟩` with `n = k + 1`.

Proof plan: for a start `θ`, the sum over paths `x` with `x 0 = θ` of
`∏ P(x_j, x_{j+1}) ∏ χ_ω(x_j)²` equals `χ_ω(θ) (𝖪_ω^k χ_ω)(θ)`, by induction on `k`, splitting
the path as `Fin.cons θ x'` (`Fin.consEquiv`); then sum against `p`. -/
theorem charFun_eq_bil (ω : ℝ) (k : ℕ) :
    c.charFun f ω k =
      c.bil (twist f (ω * I)) ((c.opK f (ω * I))^[k] (twist f (ω * I))) := by
  sorry

/-! ### Steps that involve `σ_P²`, through the fundamental matrix -/

section Fundamental

variable [DecidableEq Θ]

/-- The fundamental matrix `𝔉 = (Id - P + Π)⁻¹`, where `Π` maps a function to its mean. -/
def fundamental : Matrix Θ Θ ℝ :=
  (1 - Matrix.of c.P + Matrix.of (fun _ θ' => c.p θ'))⁻¹

/-- `⟨f, (2𝔉 - Id) f⟩`; for a centred `f` this is the paper's `σ_P²(f)`. -/
def sigma2 (f : Θ → ℝ) : ℝ :=
  ∑ θ, c.p θ * f θ * (Matrix.mulVec ((2 : ℝ) • c.fundamental - 1) f) θ

/-- `σ_y² = σ_P²(y) = ⟨y°, (2𝔉 - Id) y°⟩`. -/
def asympVar (y : Θ → ℝ) : ℝ := c.sigma2 (c.center y)

/-- `σ_P²(f) ≥ 0`.

Proof plan: on centred functions `𝔉 = (Id - P)⁻¹` and `2𝔉 - Id = (Id + P)(Id - P)⁻¹`, whose
quadratic form is nonnegative because `Id + P ≥ 0` and `Id - P > 0` commute. -/
theorem sigma2_nonneg (hf : c.IsCenteredUnit f) : 0 ≤ c.sigma2 f := by
  sorry

/-- `σ_P²(f) + E_p f² ≤ 1 / (2 γ)` (from `σ² ≤ c₊ V`, Lemma F.1(a), and `V ≤ 1/4`).

Proof plan: `𝔉 ≤ γ⁻¹` on centred functions gives `σ² ≤ (2/γ - 1) V`, and `V = E_p f² ≤ 1/4`
for `f = y°` with `y ∈ [0, 1]`; the hypothesis used is `|f| ≤ 1`, so the bound here is stated
with `E_p f² ≤ 1/4` as an extra hypothesis. -/
theorem sigma2_add_vr_le (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) :
    c.sigma2 f + c.vr f ≤ 1 / (2 * c.γ) := by
  sorry

/-- The eigenvalue near one (proof of Lemma F.3(i), first three paragraphs).

For `|r| < γ/12` there is an eigenvalue `λ(r)` of `𝖪(r)`, holomorphic in `r`, with
`|λ(r) - 1| ≤ 2|r|²(σ² + V)`, which is the only eigenvalue in the closed disk of radius `γ/4`
around one, and `(λ(r) - 1)/r² → σ²/2` as `r → 0`.

Proof plan (the paper's): the Schur-complement fixed-point map
`F_r(λ) = E_p[𝖪(r)1] + E_p[c(r) (λ - D(r))⁻¹ c(r)]` maps the disk into itself and is a
contraction (Banach's theorem, `ContractingWith.fixedPoint`); the iterates are holomorphic in `r`
and converge uniformly (`TendstoLocallyUniformlyOn.differentiableOn`); the quadratic-form bound
`|E_p[w (λ - D)⁻¹ w]| ≤ (5/3)⟨w, (Id - P)⁻¹ w⟩` gives the bound on `|λ(r) - 1|`; continuity at
`r = 0` gives the limit. -/
theorem eig_spec (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) :
    ∃ eig : ℂ → ℂ,
      DifferentiableOn ℂ eig (Metric.ball 0 (c.γ / 12)) ∧
      (∀ r ∈ Metric.ball (0 : ℂ) (c.γ / 12),
        Module.End.HasEigenvalue (c.opKLin f r) (eig r) ∧
        ‖eig r - 1‖ ≤ 2 * ‖r‖ ^ 2 * (c.sigma2 f + c.vr f) ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin f r) μ → ‖μ - 1‖ ≤ c.γ / 4 → μ = eig r) ∧
      Filter.Tendsto (fun r => (eig r - 1) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds ((c.sigma2 f : ℂ) / 2)) := by
  sorry

/-- The eigenvalue `λ(r)` of `eig_spec`. -/
def eig (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) : ℂ → ℂ :=
  Classical.choose (c.eig_spec f hf hV)

lemma eig_props (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) :
    DifferentiableOn ℂ (c.eig f hf hV) (Metric.ball 0 (c.γ / 12)) ∧
      (∀ r ∈ Metric.ball (0 : ℂ) (c.γ / 12),
        Module.End.HasEigenvalue (c.opKLin f r) (c.eig f hf hV r) ∧
        ‖c.eig f hf hV r - 1‖ ≤ 2 * ‖r‖ ^ 2 * (c.sigma2 f + c.vr f) ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue (c.opKLin f r) μ → ‖μ - 1‖ ≤ c.γ / 4 →
          μ = c.eig f hf hV r) ∧
      Filter.Tendsto (fun r => (c.eig f hf hV r - 1) / r ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds ((c.sigma2 f : ℂ) / 2)) :=
  Classical.choose_spec (c.eig_spec f hf hV)

/-- Lemma F.3(i): `|λ_ω - 1 + σ²ω²/2| ≤ 33 (σ² + V) |ω|³ / γ` for `|ω| ≤ γ/16`.

Proof plan: `g(r) = λ(r) - 1 - (σ²/2) r²` is holomorphic on the disk of radius `γ/12` with
`g(0) = g'(0) = g''(0) = 0` (from the bound and the limit in `eig_spec`), so
`g = r³ h` with `h = dslope (dslope (dslope g 0) 0) 0` holomorphic (`sub_smul_dslope`,
`differentiableOn_dslope`). The maximum modulus principle on the disk of radius `γ/13`
(`Complex.norm_le_of_forall_mem_frontier_norm_le`) and `|g| ≤ (2(σ²+V) + σ²/2) |r|²` there give
`|g(iω)| ≤ 13 (5σ²/2 + 2V) |ω|³ / γ ≤ 33 (σ² + V) |ω|³ / γ`. -/
theorem eig_cubic (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    ‖c.eig f hf hV (ω * I) - 1 + (c.sigma2 f : ℂ) * (ω : ℂ) ^ 2 / 2‖ ≤
      33 * (c.sigma2 f + c.vr f) * |ω| ^ 3 / c.γ := by
  sorry

/-- `λ_ω` is the only eigenvalue of `𝖪_ω` within `γ/2` of one.

Proof plan: for `|μ - 1| < γ/2` and `|ω| ≤ γ/16`, `μ - D(iω)` is invertible on centred
functions, so an eigenvector of `μ` has nonzero mean and `μ` is a fixed point of `F_{iω}`; the
bound on `F_{iω}` puts `μ` in the disk of radius `γ/4`, where `eig_spec` gives `μ = λ_ω`. -/
theorem eig_unique_half (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) (μ : ℂ) (hμ : Module.End.HasEigenvalue (c.opKLin f (ω * I)) μ)
    (h : ‖μ - 1‖ < c.γ / 2) : μ = c.eig f hf hV (ω * I) := by
  sorry

/-- `λ_ω` is a simple eigenvalue: its generalized eigenspace is one-dimensional.

Proof plan: the eigenvectors of `λ_ω` normalized by `E_p φ = 1` are unique, and the bilinear
complement `{v : E_p[φ v] = 0}` is invariant under `𝖪_ω` (bilinear symmetry of `𝖪_ω`), does not
contain `φ` (`E_p φ² ≠ 0`), and `𝖪_ω - λ_ω` is injective on it. -/
theorem eig_simple (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γ / 16) :
    Module.finrank ℂ
      (Module.End.maxGenEigenspace (c.opKLin f (ω * I)) (c.eig f hf hV (ω * I))) = 1 := by
  sorry

/-- The decomposition of the characteristic function, with Lemma F.3(ii) and (iii).

Proof plan: with `φ` the eigenvector of `λ_ω` and `Π_ω v = (E_p[φ v] / E_p[φ²]) φ`, take
`a = E_p[χ_ω Π_ω χ_ω]` and `b_k = E_p[χ_ω 𝖪_ω^k (Id - Π_ω) χ_ω]`. Then (ii) follows from
`φ = 1 + ψ` with `‖ψ‖ ≤ C |ω| V^{1/2} / γ`, and (iii) from a similarity between `𝖪_ω` on
`range (Id - Π_ω)` and an operator on centred functions of norm at most `1 - γ*/2`
(`‖P|L²₀‖ ≤ 1 - γ*`, `‖𝖪_ω - P‖ ≤ 2.2 |ω|` and `‖[P, Π_ω]‖ = ‖[P - 𝖪_ω, Π_ω]‖ = O(|ω|)`). -/
theorem decomposition (hf : c.IsCenteredUnit f) (hV : c.vr f ≤ 1 / 4) {ω : ℝ}
    (hω : |ω| ≤ c.γs / 16) :
    ∃ (a : ℂ) (b : ℕ → ℂ),
      (∀ k : ℕ, c.bil (twist f (ω * I)) ((c.opK f (ω * I))^[k] (twist f (ω * I))) =
        c.eig f hf hV (ω * I) ^ k * a + b k) ∧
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
  have hnorm : ‖(ω : ℂ) * I‖ = |ω| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hr : (ω : ℂ) * I ∈ Metric.ball (0 : ℂ) (c.γ / 12) := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    linarith
  obtain ⟨-, hball, -⟩ := c.eig_props f hf hV
  obtain ⟨hev, hquad, -⟩ := hball _ hr
  have hσ0 : 0 ≤ c.sigma2 f := c.sigma2_nonneg f hf
  have hV0 : 0 ≤ c.vr f := Finset.sum_nonneg fun θ _ => mul_nonneg (c.p_pos θ).le (sq_nonneg _)
  have hsum : c.sigma2 f + c.vr f ≤ 1 / (2 * c.γ) := c.sigma2_add_vr_le f hf hV
  refine ⟨c.eig f hf hV ((ω : ℂ) * I), hev, ?_, ?_, c.eig_simple f hf hV hω', ?_⟩
  · -- `‖λ - 1‖ ≤ 2 ω² (σ² + V) ≤ 2 (γ/16)² / (2 γ) = γ/256 < γ/2`
    rw [hnorm] at hquad
    have hω2 : |ω| ^ 2 ≤ (c.γ / 16) ^ 2 := pow_le_pow_left₀ (abs_nonneg ω) hω' 2
    calc ‖c.eig f hf hV ((ω : ℂ) * I) - 1‖ ≤ 2 * |ω| ^ 2 * (c.sigma2 f + c.vr f) := hquad
      _ ≤ 2 * (c.γ / 16) ^ 2 * (1 / (2 * c.γ)) :=
          mul_le_mul (by linarith) hsum (by linarith) (by positivity)
      _ = c.γ / 256 := by field_simp; ring
      _ < c.γ / 2 := by linarith
  · intro μ hμ h
    exact c.eig_unique_half f hf hV hω' μ hμ h
  · obtain ⟨a, b, hdec, ha, hb⟩ := c.decomposition f hf hV hω
    refine ⟨a, b, fun k => ?_, ?_, ha, hb⟩
    · rw [c.charFun_eq_bil f ω k]
      exact hdec k
    · calc ‖c.eig f hf hV ((ω : ℂ) * I) - 1 + (c.asympVar y : ℂ) * (ω : ℂ) ^ 2 / 2‖
          ≤ 33 * (c.sigma2 f + c.vr f) * |ω| ^ 3 / c.γ := c.eig_cubic f hf hV hω'
        _ ≤ 1000 * (c.asympVar y + c.var y) * |ω| ^ 3 / c.γ := by
            change 33 * (c.sigma2 f + c.vr f) * |ω| ^ 3 / c.γ ≤
              1000 * (c.sigma2 f + c.vr f) * |ω| ^ 3 / c.γ
            have h1 : 0 ≤ (c.sigma2 f + c.vr f) * |ω| ^ 3 :=
              mul_nonneg (by linarith) (by positivity)
            rw [mul_assoc 33, mul_assoc 1000]
            exact div_le_div_of_nonneg_right (by nlinarith) hγ.le

end

end BridgeBounds

end
