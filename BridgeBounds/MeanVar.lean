/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Overlap

/-!
# Lemma C.1: the mean and variance of the shifted estimating function

Under Assumption 4 (independent sampling), `W_t = W(c* + t)` is a sum of `N₂` independent terms
`1 - π_t(Y_i)` with `Y_i ∼ g` and of `N₁` independent terms `-π_t(X_j)` with `X_j ∼ p`, where
`π_t = s₂ e^t g / (s₁ p + s₂ e^t g)` (`respT`) and `N₁ = s₁ N`, `N₂ = s₂ N`. By linearity and
independence, its mean and variance are
`μ(t) = N (s₂ E_g[1 - π_t] - s₁ E_p[π_t])` (`meanW`) and
`v(t) = N (s₂ Var_g(π_t) + s₁ Var_p(π_t))` (`varW`). The formal statements take these closed
forms as the definitions of `μ` and `v`; this is the one way in which they differ from the
statement in the paper.

* `meanW_eq`, `meanW_sign`, `abs_meanW_bounds`: part (a);
* `abs_meanW_add_le`: part (b);
* `varW_zero`, `varW_le_cosh`, `varW_bounds`: part (c).
-/

@[expose] public section

namespace BridgeBounds

open MeasureTheory

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The standing hypotheses: two probability densities `p`, `g` and fractions `s₁ + s₂ = 1`. -/
structure TwoSample (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) : Prop where
  hs₁ : 0 < s₁
  hs₂ : 0 < s₂
  hs : s₁ + s₂ = 1
  hp0 : ∀ θ, 0 ≤ p θ
  hg0 : ∀ θ, 0 ≤ g θ
  hpm : Measurable p
  hgm : Measurable g
  hpi : Integrable p ν
  hgi : Integrable g ν
  hp1 : ∫ θ, p θ ∂ν = 1
  hg1 : ∫ θ, g θ ∂ν = 1

/-- `π_t = s₂ e^t g / (s₁ p + s₂ e^t g)`, the responsibility at `c* + t`. -/
noncomputable def respT (s₁ s₂ : ℝ) (p g : Θ → ℝ) (t : ℝ) (θ : Θ) : ℝ :=
  s₂ * Real.exp t * g θ / (s₁ * p θ + s₂ * Real.exp t * g θ)

/-- `Var_q(u) = E_q u² - (E_q u)²`. -/
noncomputable def varQ (ν : Measure Θ) (q u : Θ → ℝ) : ℝ :=
  ∫ θ, q θ * u θ ^ 2 ∂ν - (∫ θ, q θ * u θ ∂ν) ^ 2

/-- `μ(t) = E W_t = N (s₂ E_g[1 - π_t] - s₁ E_p[π_t])`. -/
noncomputable def meanW (ν : Measure Θ) (N s₁ s₂ : ℝ) (p g : Θ → ℝ) (t : ℝ) : ℝ :=
  N * (s₂ * ∫ θ, g θ * (1 - respT s₁ s₂ p g t θ) ∂ν - s₁ * ∫ θ, p θ * respT s₁ s₂ p g t θ ∂ν)

/-- `v(t) = Var W_t = N (s₂ Var_g(π_t) + s₁ Var_p(π_t))`. -/
noncomputable def varW (ν : Measure Θ) (N s₁ s₂ : ℝ) (p g : Θ → ℝ) (t : ℝ) : ℝ :=
  N * (s₂ * varQ ν g (respT s₁ s₂ p g t) + s₁ * varQ ν p (respT s₁ s₂ p g t))

variable {ν : Measure Θ} {s₁ s₂ : ℝ} {p g : Θ → ℝ}

/-! ### Real inequalities -/

/-- `|(e^t - 1)/(1 + (e^t - 1) x) - t| ≤ e^{|t|} - 1 - |t|` for `x ∈ [0, 1]`: the pointwise form of
part (b). -/
lemma abs_shift_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    |(Real.exp t - 1) / (1 + (Real.exp t - 1) * x) - t| ≤ Real.exp |t| - 1 - |t| := by
  have hr := Real.exp_pos t
  have hlow' : (Real.exp t - 1) / Real.exp t = 1 - Real.exp (-t) := by
    rw [Real.exp_neg]; field_simp
  have hsinh := Real.sinh_eq t
  rcases le_or_gt 0 t with ht | ht
  · have hr1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hd1 : 1 ≤ 1 + (Real.exp t - 1) * x := by nlinarith
    have hdr : 1 + (Real.exp t - 1) * x ≤ Real.exp t := by nlinarith
    have hdpos : 0 < 1 + (Real.exp t - 1) * x := by linarith
    have hup : (Real.exp t - 1) / (1 + (Real.exp t - 1) * x) ≤ Real.exp t - 1 :=
      div_le_self (by linarith) hd1
    have hlow : (Real.exp t - 1) / Real.exp t ≤ (Real.exp t - 1) / (1 + (Real.exp t - 1) * x) :=
      div_le_div_of_nonneg_left (by linarith) hdpos hdr
    have hs : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht
    rw [abs_of_nonneg ht, abs_le]
    constructor <;> linarith
  · have hr1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 ht
    have hdr : Real.exp t ≤ 1 + (Real.exp t - 1) * x := by nlinarith
    have hd1 : 1 + (Real.exp t - 1) * x ≤ 1 := by nlinarith
    have hdpos : 0 < 1 + (Real.exp t - 1) * x := lt_of_lt_of_le hr hdr
    have hup : (Real.exp t - 1) / (1 + (Real.exp t - 1) * x) ≤ Real.exp t - 1 := by
      rw [div_le_iff₀ hdpos]; nlinarith
    have hlow : (Real.exp t - 1) / Real.exp t ≤ (Real.exp t - 1) / (1 + (Real.exp t - 1) * x) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (Real.exp t - 1)]
      exact mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hr hdr) (by linarith)
    have hs : Real.sinh t ≤ t := Real.sinh_le_self_iff.2 ht.le
    rw [abs_of_neg ht, abs_le]
    constructor <;> linarith

/-- `cosh²(t/2) = (e^t + 2 + e^{-t}) / 4`. -/
lemma cosh_half_sq (t : ℝ) : Real.cosh (t / 2) ^ 2 = (Real.exp t + 2 + Real.exp (-t)) / 4 := by
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq]
  have e : ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 = (Real.exp (t / 2) ^ 2 +
      2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) + Real.exp (-(t / 2)) ^ 2) / 4 := by ring
  rw [e, h1, h2, h3]
  ring

/-- `F_t(x) = e^t x / (1 + (e^t - 1) x)` moves points of `[0, 1]` by at most a factor `e^{|t|}`. -/
lemma abs_shiftMap_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (t : ℝ) :
    |Real.exp t * x / (1 + (Real.exp t - 1) * x) - Real.exp t * y / (1 + (Real.exp t - 1) * y)| ≤
      Real.exp |t| * |x - y| := by
  have hr := Real.exp_pos t
  have hdx : min 1 (Real.exp t) ≤ 1 + (Real.exp t - 1) * x := by
    rcases le_total 1 (Real.exp t) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hdy : min 1 (Real.exp t) ≤ 1 + (Real.exp t - 1) * y := by
    rcases le_total 1 (Real.exp t) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hmin : 0 < min 1 (Real.exp t) := lt_min one_pos hr
  have hdx0 : 0 < 1 + (Real.exp t - 1) * x := lt_of_lt_of_le hmin hdx
  have hdy0 : 0 < 1 + (Real.exp t - 1) * y := lt_of_lt_of_le hmin hdy
  have e : Real.exp t * x / (1 + (Real.exp t - 1) * x) -
      Real.exp t * y / (1 + (Real.exp t - 1) * y) =
      Real.exp t * (x - y) / ((1 + (Real.exp t - 1) * x) * (1 + (Real.exp t - 1) * y)) := by
    rw [div_sub_div _ _ hdx0.ne' hdy0.ne']
    congr 1
    ring
  -- `e^t / min(1, e^t)² = e^{|t|}`
  have hkey : Real.exp t / min 1 (Real.exp t) ^ 2 = Real.exp |t| := by
    rcases le_total 0 t with h | h
    · rw [min_eq_left (Real.one_le_exp h), abs_of_nonneg h]; ring
    · rw [min_eq_right (Real.exp_le_one_iff.2 h), abs_of_nonpos h, Real.exp_neg]
      field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hdx0 hdy0)]
  rw [← hkey, div_le_iff₀ (mul_pos hdx0 hdy0)]
  have hprod : min 1 (Real.exp t) ^ 2 ≤
      (1 + (Real.exp t - 1) * x) * (1 + (Real.exp t - 1) * y) := by
    rw [sq]; exact mul_le_mul hdx hdy hmin.le hdx0.le
  have hxy := abs_nonneg (x - y)
  have h1 : Real.exp t / min 1 (Real.exp t) ^ 2 * |x - y| *
      min 1 (Real.exp t) ^ 2 = Real.exp t * |x - y| := by
    field_simp
  calc Real.exp t * |x - y| = Real.exp t / min 1 (Real.exp t) ^ 2 * |x - y| *
        min 1 (Real.exp t) ^ 2 := h1.symm
    _ ≤ Real.exp t / min 1 (Real.exp t) ^ 2 * |x - y| *
        ((1 + (Real.exp t - 1) * x) * (1 + (Real.exp t - 1) * y)) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (div_nonneg hr.le (sq_nonneg _)) hxy)

/-- `F_{-t} ∘ F_t = id` on `[0, 1]`. -/
lemma shiftMap_neg_shiftMap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    Real.exp (-t) * (Real.exp t * x / (1 + (Real.exp t - 1) * x)) /
      (1 + (Real.exp (-t) - 1) * (Real.exp t * x / (1 + (Real.exp t - 1) * x))) = x := by
  have hr := Real.exp_pos t
  have hd : 0 < 1 + (Real.exp t - 1) * x := by
    rcases le_total 1 (Real.exp t) with h | h <;> nlinarith
  have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hdne : 1 + (Real.exp t - 1) * x ≠ 0 := hd.ne'
  have hd' : 1 + (Real.exp (-t) - 1) * (Real.exp t * x / (1 + (Real.exp t - 1) * x)) =
      1 / (1 + (Real.exp t - 1) * x) := by
    rw [eq_div_iff hdne, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hdne]
    linear_combination x * hinv
  rw [hd', div_div_eq_mul_div, div_one, mul_assoc, div_mul_cancel₀ _ hdne, ← mul_assoc, hinv,
    one_mul]

/-- `0 < a + e^t b` for `a, b ≥ 0` with `0 < a + b`. -/
lemma pos_add_exp_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < a + b) (t : ℝ) :
    0 < a + Real.exp t * b := by
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · rw [← hb0, mul_zero, add_zero]
    rw [← hb0, add_zero] at hm
    exact hm
  · have := mul_pos (Real.exp_pos t) hb0
    linarith

/-! ### Pointwise facts and integrability -/

lemma respT_nonneg (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) : 0 ≤ respT s₁ s₂ p g t θ :=
  div_nonneg (mul_nonneg (mul_nonneg h.hs₂.le (Real.exp_pos t).le) (h.hg0 θ))
    (add_nonneg (mul_nonneg h.hs₁.le (h.hp0 θ))
      (mul_nonneg (mul_nonneg h.hs₂.le (Real.exp_pos t).le) (h.hg0 θ)))

lemma respT_le_one (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) : respT s₁ s₂ p g t θ ≤ 1 := by
  unfold respT
  have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
  have hb := mul_nonneg (mul_nonneg h.hs₂.le (Real.exp_pos t).le) (h.hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hD | hD
  · rw [← hD, div_zero]; exact zero_le_one
  · rw [div_le_one hD]; linarith

omit [MeasurableSpace Θ] in
lemma respT_zero : respT s₁ s₂ p g 0 = respStar s₁ s₂ p g := by
  funext θ; simp [respT, respStar]

lemma measurable_respT (h : TwoSample ν s₁ s₂ p g) (t : ℝ) : Measurable (respT s₁ s₂ p g t) :=
  (h.hgm.const_mul (s₂ * Real.exp t)).div ((h.hpm.const_mul s₁).add (h.hgm.const_mul _))

/-- A density times a bounded measurable function is integrable. -/
lemma integrable_mul_bdd {q u : Θ → ℝ} {C : ℝ} (hqi : Integrable q ν) (hqm : Measurable q)
    (hum : Measurable u) (hC : 0 ≤ C) (hu : ∀ θ, |u θ| ≤ C) :
    Integrable (fun θ => q θ * u θ) ν := by
  refine (hqi.norm.const_mul C).mono (hqm.mul hum).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [norm_mul, Real.norm_eq_abs (u θ)]
  calc ‖q θ‖ * |u θ| ≤ ‖q θ‖ * C := mul_le_mul_of_nonneg_left (hu θ) (norm_nonneg _)
    _ = C * ‖q θ‖ := mul_comm _ _
    _ ≤ ‖C * ‖q θ‖‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _

/-- `s₂ g (1 - π_t) - s₁ p π_t = -(e^t - 1) s₁ s₂ p g / (s₁ p + s₂ e^t g)`. -/
lemma mean_integrand_eq (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) :
    s₂ * (g θ * (1 - respT s₁ s₂ p g t θ)) - s₁ * (p θ * respT s₁ s₂ p g t θ) =
      -(Real.exp t - 1) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ)) := by
  unfold respT
  have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
  have hb := mul_nonneg (mul_nonneg h.hs₂.le (Real.exp_pos t).le) (h.hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hD | hD
  · have hp : s₁ * p θ = 0 := by linarith
    have hg : s₂ * Real.exp t * g θ = 0 := by linarith
    have hg' : g θ = 0 := by
      rcases mul_eq_zero.1 hg with h1 | h1
      · exact absurd h1 (mul_pos h.hs₂ (Real.exp_pos t)).ne'
      · exact h1
    have hp' : p θ = 0 := by
      rcases mul_eq_zero.1 hp with h1 | h1
      · exact absurd h1 h.hs₁.ne'
      · exact h1
    simp [hp', hg']
  · have hDne := hD.ne'
    have h1 : 1 - s₂ * Real.exp t * g θ / (s₁ * p θ + s₂ * Real.exp t * g θ) =
        s₁ * p θ / (s₁ * p θ + s₂ * Real.exp t * g θ) := by
      rw [eq_div_iff hDne, sub_mul, one_mul, div_mul_cancel₀ _ hDne]
      ring
    rw [h1]
    ring

/-- The paper's form of the integrand of part (a):
`m π*(1 - π*)/(1 + (e^t - 1) π*) = s₁ s₂ p g / (s₁ p + s₂ e^t g)`. -/
lemma paper_integrand_eq (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) :
    (s₁ * p θ + s₂ * g θ) * (respStar s₁ s₂ p g θ * (1 - respStar s₁ s₂ p g θ) /
      (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ)) =
      s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ) := by
  unfold respStar
  have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
  have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
  · have hp : s₁ * p θ = 0 := by linarith
    have hg : s₂ * g θ = 0 := by linarith
    rw [hp, hg]; simp
  · have hD : 0 < s₁ * p θ + s₂ * Real.exp t * g θ := by
      rw [show s₂ * Real.exp t * g θ = Real.exp t * (s₂ * g θ) by ring]
      exact pos_add_exp_mul ha hb hm t
    have hden : 1 + (Real.exp t - 1) * (s₂ * g θ / (s₁ * p θ + s₂ * g θ)) =
        (s₁ * p θ + s₂ * Real.exp t * g θ) / (s₁ * p θ + s₂ * g θ) := by
      field_simp
      ring
    rw [hden]
    field_simp
    ring

/-! ### Part (a) -/

/-- `J(t) = ∫ s₁ s₂ p g / (s₁ p + s₂ e^t g)`, so that `μ(t) = -N (e^t - 1) J(t)`. -/
noncomputable def jT (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) (t : ℝ) : ℝ :=
  ∫ θ, s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ) ∂ν

lemma integrable_jT_integrand (h : TwoSample ν s₁ s₂ p g) (t : ℝ) :
    Integrable (fun θ => s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ)) ν := by
  have e : (fun θ => s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ)) =
      fun θ => (s₁ * p θ) * (Real.exp (-t) * respT s₁ s₂ p g t θ) := by
    funext θ
    unfold respT
    have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    rw [show s₁ * p θ * (s₂ * g θ) = s₁ * p θ * (Real.exp (-t) * Real.exp t * s₂ * g θ) by
      rw [hinv]; ring]
    ring
  rw [e]
  refine integrable_mul_bdd (h.hpi.const_mul s₁) (h.hpm.const_mul s₁)
    (measurable_const.mul (measurable_respT h t)) (Real.exp_pos (-t)).le fun θ => ?_
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos (-t)).le (respT_nonneg h t θ))]
  exact mul_le_of_le_one_right (Real.exp_pos (-t)).le (respT_le_one h t θ)

lemma meanW_eq_jT (h : TwoSample ν s₁ s₂ p g) (N t : ℝ) :
    meanW ν N s₁ s₂ p g t = -N * (Real.exp t - 1) * jT ν s₁ s₂ p g t := by
  have hi1 : Integrable (fun θ => g θ * (1 - respT s₁ s₂ p g t θ)) ν :=
    integrable_mul_bdd h.hgi h.hgm (measurable_const.sub (measurable_respT h t)) zero_le_one
      fun θ => by
        rw [abs_of_nonneg (sub_nonneg.2 (respT_le_one h t θ))]
        linarith [respT_nonneg h t θ]
  have hi2 : Integrable (fun θ => p θ * respT s₁ s₂ p g t θ) ν :=
    integrable_mul_bdd h.hpi h.hpm (measurable_respT h t) zero_le_one
      fun θ => by rw [abs_of_nonneg (respT_nonneg h t θ)]; exact respT_le_one h t θ
  have e : s₂ * ∫ θ, g θ * (1 - respT s₁ s₂ p g t θ) ∂ν -
      s₁ * ∫ θ, p θ * respT s₁ s₂ p g t θ ∂ν =
      -(Real.exp t - 1) * ∫ θ, s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi1.const_mul s₂)
      (hi2.const_mul s₁), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ => mean_integrand_eq h t θ)
  unfold meanW jT
  rw [e]
  ring

/-- Lemma C.1(a): `μ(t) = -N (e^t - 1) E_m[π*(1 - π*) / (1 + (e^t - 1) π*)]`. -/
theorem meanW_eq (h : TwoSample ν s₁ s₂ p g) (N t : ℝ) :
    meanW ν N s₁ s₂ p g t = -N * (Real.exp t - 1) *
      ∫ θ, (s₁ * p θ + s₂ * g θ) * (respStar s₁ s₂ p g θ * (1 - respStar s₁ s₂ p g θ) /
        (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ)) ∂ν := by
  rw [meanW_eq_jT h, jT, integral_congr_ae (ae_of_all _ fun θ => paper_integrand_eq h t θ)]

/-- `e^{-t⁺} H ≤ J(t) ≤ e^{t⁻} H`: for `t ≥ 0`, `e^{-t} H ≤ J ≤ H`; for `t ≤ 0`,
`H ≤ J ≤ e^{-t} H`. -/
lemma jT_bounds (h : TwoSample ν s₁ s₂ p g) (t : ℝ) :
    min 1 (Real.exp (-t)) * overlap ν s₁ s₂ p g ≤ jT ν s₁ s₂ p g t ∧
      jT ν s₁ s₂ p g t ≤ max 1 (Real.exp (-t)) * overlap ν s₁ s₂ p g := by
  have hint := integrable_jT_integrand h t
  have hint0 := integrable_overlap_integrand h.hs₁.le h.hs₂.le h.hp0 h.hg0 h.hpm h.hgm h.hpi
  unfold jT overlap
  rw [← integral_const_mul, ← integral_const_mul]
  have hr := Real.exp_pos t
  have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  constructor
  · refine integral_mono (hint0.const_mul _) hint fun θ => ?_
    beta_reduce
    have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
    have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
    have hk := mul_nonneg ha hb
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
    · have hp : s₁ * p θ = 0 := by linarith
      have hg : s₂ * g θ = 0 := by linarith
      simp only [hp, hg, zero_mul, mul_zero, zero_div, le_refl]
    · have hD : 0 < s₁ * p θ + s₂ * Real.exp t * g θ := by
        rw [show s₂ * Real.exp t * g θ = Real.exp t * (s₂ * g θ) by ring]
        exact pos_add_exp_mul ha hb hm t
      have hmin : min 1 (Real.exp (-t)) * (s₁ * p θ + s₂ * Real.exp t * g θ) ≤
          s₁ * p θ + s₂ * g θ := by
        rcases le_total 1 (Real.exp (-t)) with hc | hc
        · rw [min_eq_left hc]
          have : Real.exp t ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hc hr.le; rw [hinv, one_mul] at this; exact this
          have : s₂ * Real.exp t * g θ ≤ s₂ * g θ := by nlinarith
          linarith
        · rw [min_eq_right hc]
          have : Real.exp (-t) * (s₂ * Real.exp t * g θ) = s₂ * g θ := by
            rw [show Real.exp (-t) * (s₂ * Real.exp t * g θ) = (Real.exp (-t) * Real.exp t) *
              (s₂ * g θ) by ring, hinv, one_mul]
          nlinarith
      rw [le_div_iff₀ hD]
      calc min 1 (Real.exp (-t)) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) *
            (s₁ * p θ + s₂ * Real.exp t * g θ)
          = s₁ * p θ * (s₂ * g θ) * (min 1 (Real.exp (-t)) *
              (s₁ * p θ + s₂ * Real.exp t * g θ) / (s₁ * p θ + s₂ * g θ)) := by ring
        _ ≤ s₁ * p θ * (s₂ * g θ) * 1 :=
            mul_le_mul_of_nonneg_left (by rw [div_le_one hm]; exact hmin) hk
        _ = s₁ * p θ * (s₂ * g θ) := mul_one _
  · refine integral_mono hint (hint0.const_mul _) fun θ => ?_
    beta_reduce
    have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
    have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
    have hk := mul_nonneg ha hb
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
    · have hp : s₁ * p θ = 0 := by linarith
      have hg : s₂ * g θ = 0 := by linarith
      simp only [hp, hg, zero_mul, mul_zero, zero_div, le_refl]
    · have hD : 0 < s₁ * p θ + s₂ * Real.exp t * g θ := by
        rw [show s₂ * Real.exp t * g θ = Real.exp t * (s₂ * g θ) by ring]
        exact pos_add_exp_mul ha hb hm t
      have hmax : s₁ * p θ + s₂ * g θ ≤
          max 1 (Real.exp (-t)) * (s₁ * p θ + s₂ * Real.exp t * g θ) := by
        rcases le_total 1 (Real.exp (-t)) with hc | hc
        · rw [max_eq_right hc]
          have : Real.exp (-t) * (s₂ * Real.exp t * g θ) = s₂ * g θ := by
            rw [show Real.exp (-t) * (s₂ * Real.exp t * g θ) = (Real.exp (-t) * Real.exp t) *
              (s₂ * g θ) by ring, hinv, one_mul]
          nlinarith
        · rw [max_eq_left hc]
          have : 1 ≤ Real.exp t := by
            have := mul_le_mul_of_nonneg_right hc hr.le; rw [hinv, one_mul] at this; exact this
          have : s₂ * g θ ≤ s₂ * Real.exp t * g θ := by nlinarith
          linarith
      rw [div_le_iff₀ hD]
      calc s₁ * p θ * (s₂ * g θ) = s₁ * p θ * (s₂ * g θ) * 1 := (mul_one _).symm
        _ ≤ s₁ * p θ * (s₂ * g θ) * (max 1 (Real.exp (-t)) *
              (s₁ * p θ + s₂ * Real.exp t * g θ) / (s₁ * p θ + s₂ * g θ)) :=
            mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ hm, one_mul]; exact hmax) hk
        _ = max 1 (Real.exp (-t)) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) *
              (s₁ * p θ + s₂ * Real.exp t * g θ) := by ring

/-- Lemma C.1(a): the sign of `μ(t)` is minus the sign of `t`. -/
theorem meanW_sign (h : TwoSample ν s₁ s₂ p g) {N : ℝ} (hN : 0 < N)
    (hH : 0 < overlap ν s₁ s₂ p g) (t : ℝ) :
    (0 < t → meanW ν N s₁ s₂ p g t < 0) ∧ (t < 0 → 0 < meanW ν N s₁ s₂ p g t) ∧
      (t = 0 → meanW ν N s₁ s₂ p g t = 0) := by
  have hJ : 0 < jT ν s₁ s₂ p g t :=
    lt_of_lt_of_le (mul_pos (lt_min one_pos (Real.exp_pos _)) hH) (jT_bounds h t).1
  rw [meanW_eq_jT h]
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => by rw [ht]; simp⟩
  · have : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp (ne_of_gt ht)]
    have := mul_pos (mul_pos hN this) hJ
    linarith
  · have : Real.exp t - 1 < 0 := by linarith [Real.exp_lt_one_iff.2 ht]
    nlinarith [mul_pos hN hJ]

/-- Lemma C.1(a): `N H (1 - e^{-|t|}) ≤ |μ(t)| ≤ N H (e^{|t|} - 1)`. -/
theorem abs_meanW_bounds (h : TwoSample ν s₁ s₂ p g) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    N * overlap ν s₁ s₂ p g * (1 - Real.exp (-|t|)) ≤ |meanW ν N s₁ s₂ p g t| ∧
      |meanW ν N s₁ s₂ p g t| ≤ N * overlap ν s₁ s₂ p g * (Real.exp |t| - 1) := by
  obtain ⟨hlo, hhi⟩ := jT_bounds h t
  have hH : 0 ≤ overlap ν s₁ s₂ p g := by
    unfold overlap
    exact integral_nonneg fun θ => div_nonneg (mul_nonneg (mul_nonneg h.hs₁.le (h.hp0 θ))
      (mul_nonneg h.hs₂.le (h.hg0 θ))) (add_nonneg (mul_nonneg h.hs₁.le (h.hp0 θ))
      (mul_nonneg h.hs₂.le (h.hg0 θ)))
  have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [meanW_eq_jT h, abs_mul, abs_mul, abs_neg, abs_of_nonneg hN]
  rcases le_total 0 t with ht | ht
  · have hr1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hc : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [min_eq_right hc] at hlo
    rw [max_eq_left hc] at hhi
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp t - 1), abs_of_nonneg ht,
      abs_of_nonneg (le_trans (mul_nonneg (Real.exp_pos _).le hH) hlo)]
    have he : (Real.exp t - 1) * Real.exp (-t) = 1 - Real.exp (-t) := by
      rw [sub_mul, one_mul, mul_comm (Real.exp t), hinv]
    constructor
    · have := mul_le_mul_of_nonneg_left hlo (mul_nonneg hN (by linarith : 0 ≤ Real.exp t - 1))
      calc N * overlap ν s₁ s₂ p g * (1 - Real.exp (-t))
          = N * (Real.exp t - 1) * (Real.exp (-t) * overlap ν s₁ s₂ p g) := by rw [← he]; ring
        _ ≤ N * (Real.exp t - 1) * jT ν s₁ s₂ p g t := this
    · have := mul_le_mul_of_nonneg_left hhi (mul_nonneg hN (by linarith : 0 ≤ Real.exp t - 1))
      linarith
  · have hr1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    have hc : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    rw [min_eq_left hc] at hlo
    rw [max_eq_right hc] at hhi
    rw [abs_of_nonpos (by linarith : Real.exp t - 1 ≤ 0), abs_of_nonpos ht, neg_neg,
      abs_of_nonneg (le_trans (by simpa using hH) hlo)]
    have he : (1 - Real.exp t) * Real.exp (-t) = Real.exp (-t) - 1 := by
      rw [sub_mul, one_mul, mul_comm (Real.exp t), hinv]
    constructor
    · have := mul_le_mul_of_nonneg_left hlo (mul_nonneg hN (by linarith : 0 ≤ 1 - Real.exp t))
      linarith
    · have := mul_le_mul_of_nonneg_left hhi (mul_nonneg hN (by linarith : 0 ≤ 1 - Real.exp t))
      calc N * -(Real.exp t - 1) * jT ν s₁ s₂ p g t
          = N * (1 - Real.exp t) * jT ν s₁ s₂ p g t := by ring
        _ ≤ N * (1 - Real.exp t) * (Real.exp (-t) * overlap ν s₁ s₂ p g) := this
        _ = N * overlap ν s₁ s₂ p g * (Real.exp (-t) - 1) := by rw [← he]; ring

/-! ### Part (b) -/

/-- Lemma C.1(b): `|μ(t) + N H t| ≤ N H (e^{|t|} - 1 - |t|)`. -/
theorem abs_meanW_add_le (h : TwoSample ν s₁ s₂ p g) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    |meanW ν N s₁ s₂ p g t + N * overlap ν s₁ s₂ p g * t| ≤
      N * overlap ν s₁ s₂ p g * (Real.exp |t| - 1 - |t|) := by
  have hint := integrable_jT_integrand h t
  have hint0 := integrable_overlap_integrand h.hs₁.le h.hs₂.le h.hp0 h.hg0 h.hpm h.hgm h.hpi
  -- `μ(t) + N H t = -N ∫ (κ/m) [(e^t - 1)/(1 + (e^t - 1) π*) - t]`
  have hpt : ∀ θ, (Real.exp t - 1) *
      (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * Real.exp t * g θ)) -
      t * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) =
      s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) *
        ((Real.exp t - 1) / (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) - t) := by
    intro θ
    unfold respStar
    have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
    have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
    · have hp : s₁ * p θ = 0 := by linarith
      have hg : s₂ * g θ = 0 := by linarith
      rw [hp, hg]; simp
    · have hD : 0 < s₁ * p θ + s₂ * Real.exp t * g θ := by
        rw [show s₂ * Real.exp t * g θ = Real.exp t * (s₂ * g θ) by ring]
        exact pos_add_exp_mul ha hb hm t
      have hden : 1 + (Real.exp t - 1) * (s₂ * g θ / (s₁ * p θ + s₂ * g θ)) =
          (s₁ * p θ + s₂ * Real.exp t * g θ) / (s₁ * p θ + s₂ * g θ) := by
        field_simp
        ring
      rw [hden]
      field_simp
  have hbound : ∀ θ, |s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) *
      ((Real.exp t - 1) / (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) - t)| ≤
      (Real.exp |t| - 1 - |t|) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) := by
    intro θ
    have hk : 0 ≤ s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) :=
      div_nonneg (mul_nonneg (mul_nonneg h.hs₁.le (h.hp0 θ)) (mul_nonneg h.hs₂.le (h.hg0 θ)))
        (add_nonneg (mul_nonneg h.hs₁.le (h.hp0 θ)) (mul_nonneg h.hs₂.le (h.hg0 θ)))
    have hx0 : 0 ≤ respStar s₁ s₂ p g θ := by
      have := respT_nonneg h 0 θ; rwa [respT_zero] at this
    have hx1 : respStar s₁ s₂ p g θ ≤ 1 := by
      have := respT_le_one h 0 θ; rwa [respT_zero] at this
    rw [abs_mul, abs_of_nonneg hk, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_shift_sub_le hx0 hx1 t) hk
  have heq : meanW ν N s₁ s₂ p g t + N * overlap ν s₁ s₂ p g * t =
      -N * ∫ θ, s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) *
        ((Real.exp t - 1) / (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) - t) ∂ν := by
    rw [meanW_eq_jT h, jT, overlap,
      ← integral_congr_ae (ae_of_all _ hpt), integral_sub (hint.const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hN, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hN
  calc |∫ θ, s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) *
        ((Real.exp t - 1) / (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) - t) ∂ν|
      ≤ ∫ θ, (Real.exp |t| - 1 - |t|) *
          (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) ∂ν := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hint0.const_mul _) (ae_of_all _ fun θ => ?_)
        beta_reduce
        rw [Real.norm_eq_abs]
        exact hbound θ
    _ = overlap ν s₁ s₂ p g * (Real.exp |t| - 1 - |t|) := by
        rw [integral_const_mul, overlap, mul_comm]

/-! ### Part (c) -/

lemma integrable_mul_sq (h : TwoSample ν s₁ s₂ p g) {q : Θ → ℝ} (hqi : Integrable q ν)
    (hqm : Measurable q) (t : ℝ) :
    Integrable (fun θ => q θ * respT s₁ s₂ p g t θ ^ 2) ν :=
  integrable_mul_bdd hqi hqm ((measurable_respT h t).pow_const 2) zero_le_one fun θ => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (respT_nonneg h t θ) (respT_le_one h t θ)

lemma integrable_mul_respT (h : TwoSample ν s₁ s₂ p g) {q : Θ → ℝ} (hqi : Integrable q ν)
    (hqm : Measurable q) (t : ℝ) : Integrable (fun θ => q θ * respT s₁ s₂ p g t θ) ν :=
  integrable_mul_bdd hqi hqm (measurable_respT h t) zero_le_one fun θ => by
    rw [abs_of_nonneg (respT_nonneg h t θ)]; exact respT_le_one h t θ

/-- Lemma C.1(c): `v(0) = n_eff = N H β`, with `β = 1 - H/(s₁ s₂)`. -/
theorem varW_zero (h : TwoSample ν s₁ s₂ p g) (N : ℝ) :
    varW ν N s₁ s₂ p g 0 =
      N * overlap ν s₁ s₂ p g * (1 - overlap ν s₁ s₂ p g / (s₁ * s₂)) := by
  have hs1 := h.hs₁.ne'
  have hs2 := h.hs₂.ne'
  have hA := overlap_eq_s₁_mul (ν := ν) (s₁ := s₁) (s₂ := s₂) (p := p) (g := g)
  have hB := overlap_eq_s₂_mul (ν := ν) h.hs₁ h.hs₂ h.hp0 h.hg0
  have hgp := integrable_mul_respT h h.hgi h.hgm 0
  have hpp := integrable_mul_respT h h.hpi h.hpm 0
  have hg2 := integrable_mul_sq h h.hgi h.hgm 0
  have hp2 := integrable_mul_sq h h.hpi h.hpm 0
  rw [respT_zero] at hgp hpp hg2 hp2
  -- `∫ g π* = 1 - H/s₂`
  have hEg : ∫ θ, g θ * respStar s₁ s₂ p g θ ∂ν = 1 - overlap ν s₁ s₂ p g / s₂ := by
    have e : ∫ θ, g θ * (1 - respStar s₁ s₂ p g θ) ∂ν =
        ∫ θ, g θ ∂ν - ∫ θ, g θ * respStar s₁ s₂ p g θ ∂ν := by
      rw [← integral_sub h.hgi hgp]
      exact integral_congr_ae (ae_of_all _ fun θ => by ring)
    rw [hB, e, h.hg1]
    field_simp
    ring
  have hEp : ∫ θ, p θ * respStar s₁ s₂ p g θ ∂ν = overlap ν s₁ s₂ p g / s₁ := by
    rw [hA, mul_div_cancel_left₀ _ hs1]
  -- `s₂ ∫ g π*² + s₁ ∫ p π*² = s₂ ∫ g π*`
  have hsq : s₂ * ∫ θ, g θ * respStar s₁ s₂ p g θ ^ 2 ∂ν +
      s₁ * ∫ θ, p θ * respStar s₁ s₂ p g θ ^ 2 ∂ν =
      s₂ * ∫ θ, g θ * respStar s₁ s₂ p g θ ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hg2.const_mul _)
      (hp2.const_mul _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    unfold respStar
    have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
    have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
    · have hp : s₁ * p θ = 0 := by linarith
      have hg : s₂ * g θ = 0 := by linarith
      have hp' : p θ = 0 := (mul_eq_zero.1 hp).resolve_left hs1
      have hg' : g θ = 0 := (mul_eq_zero.1 hg).resolve_left hs2
      simp [hp', hg']
    · field_simp
      ring
  unfold varW varQ
  rw [respT_zero]
  have e2 : s₂ * (∫ θ, g θ * respStar s₁ s₂ p g θ ^ 2 ∂ν -
        (∫ θ, g θ * respStar s₁ s₂ p g θ ∂ν) ^ 2) +
      s₁ * (∫ θ, p θ * respStar s₁ s₂ p g θ ^ 2 ∂ν -
        (∫ θ, p θ * respStar s₁ s₂ p g θ ∂ν) ^ 2) =
      (s₂ * ∫ θ, g θ * respStar s₁ s₂ p g θ ^ 2 ∂ν +
        s₁ * ∫ θ, p θ * respStar s₁ s₂ p g θ ^ 2 ∂ν) -
      s₂ * (∫ θ, g θ * respStar s₁ s₂ p g θ ∂ν) ^ 2 -
      s₁ * (∫ θ, p θ * respStar s₁ s₂ p g θ ∂ν) ^ 2 := by ring
  rw [e2, hsq, hEg, hEp]
  have hs := h.hs
  field_simp
  rw [show s₁ = 1 - s₂ by linarith]
  ring

/-- `Var_q(u) ≤ E_q[(u - c)²]` for every `c`, when `q` is a probability density. -/
lemma varQ_le {q u : Θ → ℝ} (hq1 : ∫ θ, q θ ∂ν = 1) (hqi : Integrable q ν)
    (hu : Integrable (fun θ => q θ * u θ) ν) (hu2 : Integrable (fun θ => q θ * u θ ^ 2) ν)
    (c : ℝ) : varQ ν q u ≤ ∫ θ, q θ * (u θ - c) ^ 2 ∂ν := by
  have hA : Integrable (fun θ => q θ * u θ ^ 2 - 2 * c * (q θ * u θ)) ν := hu2.sub (hu.const_mul _)
  have hB : Integrable (fun θ => c ^ 2 * q θ) ν := hqi.const_mul _
  have hC : Integrable (fun θ => 2 * c * (q θ * u θ)) ν := hu.const_mul _
  have e : ∫ θ, q θ * (u θ - c) ^ 2 ∂ν =
      ∫ θ, q θ * u θ ^ 2 ∂ν - 2 * c * ∫ θ, q θ * u θ ∂ν + c ^ 2 * ∫ θ, q θ ∂ν := by
    rw [integral_congr_ae (ae_of_all _ fun θ => (by ring :
      q θ * (u θ - c) ^ 2 = (q θ * u θ ^ 2 - 2 * c * (q θ * u θ)) + c ^ 2 * q θ)),
      integral_add hA hB, integral_sub hu2 hC, integral_const_mul, integral_const_mul]
  rw [e, hq1]
  unfold varQ
  nlinarith [sq_nonneg (∫ θ, q θ * u θ ∂ν - c)]

/-- `∫ q (u - E_q u)² = Var_q(u)` when `q` is a probability density. -/
lemma varQ_eq {q u : Θ → ℝ} (hq1 : ∫ θ, q θ ∂ν = 1) (hqi : Integrable q ν)
    (hu : Integrable (fun θ => q θ * u θ) ν) (hu2 : Integrable (fun θ => q θ * u θ ^ 2) ν) :
    ∫ θ, q θ * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2 ∂ν = varQ ν q u := by
  have hA : Integrable (fun θ => q θ * u θ ^ 2 - 2 * (∫ θ, q θ * u θ ∂ν) * (q θ * u θ)) ν :=
    hu2.sub (hu.const_mul _)
  have hB : Integrable (fun θ => (∫ θ, q θ * u θ ∂ν) ^ 2 * q θ) ν := hqi.const_mul _
  have hC : Integrable (fun θ => 2 * (∫ θ, q θ * u θ ∂ν) * (q θ * u θ)) ν := hu.const_mul _
  rw [integral_congr_ae (ae_of_all _ fun θ => (by ring :
      q θ * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2 =
        (q θ * u θ ^ 2 - 2 * (∫ θ, q θ * u θ ∂ν) * (q θ * u θ)) + (∫ θ, q θ * u θ ∂ν) ^ 2 * q θ)),
    integral_add hA hB, integral_sub hu2 hC, integral_const_mul, integral_const_mul, hq1]
  unfold varQ
  ring

/-- The algebra behind `v(t) ≤ N H cosh²(t/2)`: with `a, b ≥ 0`, `r > 0` and `D = a + r b`,
`b (r b/D - 1)² + a (r b/D)² ≤ ((r + 2 + 1/r)/4) a b/(a + b)`, because the difference of the
cross-multiplied sides is `a b (r - 1)² (a - r b)²`. -/
lemma cosh_bound_aux {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    b * (r * b / (a + r * b) - 1) ^ 2 + a * (r * b / (a + r * b) - 0) ^ 2 ≤
      (r + 2 + r⁻¹) / 4 * (a * b / (a + b)) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have hD : 0 < a + r * b := by
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · rw [← hb0] at hm ⊢; simpa using hm
      · nlinarith [mul_pos hr hb0]
    have hDne := hD.ne'
    have hmne := hm.ne'
    have hrne := hr.ne'
    have key : b * (r * b / (a + r * b) - 1) ^ 2 + a * (r * b / (a + r * b) - 0) ^ 2 =
        a * b * (a + r ^ 2 * b) / (a + r * b) ^ 2 := by
      rw [div_sub_one hDne, show r * b - (a + r * b) = -a by ring, neg_div, neg_sq, sub_zero,
        div_pow, div_pow, mul_div_assoc', mul_div_assoc', div_add_div_same]
      congr 1
      ring
    have key2 : (r + 2 + r⁻¹) / 4 * (a * b / (a + b)) =
        a * b * (r + 1) ^ 2 / (4 * r * (a + b)) := by
      field_simp
      ring
    rw [key, key2, div_le_iff₀ (pow_pos hD 2), div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos (mul_pos (by norm_num) hr) hm)]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((r - 1) * (a - r * b)))]

/-- The pointwise form of `v(t) ≤ N H cosh²(t/2)`. -/
lemma var_integrand_le (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) :
    s₂ * (g θ * (respT s₁ s₂ p g t θ - 1) ^ 2) + s₁ * (p θ * (respT s₁ s₂ p g t θ - 0) ^ 2) ≤
      Real.cosh (t / 2) ^ 2 * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) := by
  have hcb := cosh_bound_aux (mul_nonneg h.hs₁.le (h.hp0 θ)) (mul_nonneg h.hs₂.le (h.hg0 θ))
    (Real.exp_pos t)
  rw [cosh_half_sq, Real.exp_neg]
  have e1 : respT s₁ s₂ p g t θ =
      Real.exp t * (s₂ * g θ) / (s₁ * p θ + Real.exp t * (s₂ * g θ)) := by
    unfold respT; ring
  rw [e1]
  calc _ = s₂ * g θ * (Real.exp t * (s₂ * g θ) / (s₁ * p θ + Real.exp t * (s₂ * g θ)) - 1) ^ 2 +
        s₁ * p θ * (Real.exp t * (s₂ * g θ) / (s₁ * p θ + Real.exp t * (s₂ * g θ)) - 0) ^ 2 := by
        ring
    _ ≤ _ := hcb

/-- Lemma C.1(c): `v(t) ≤ N H cosh²(t/2)`. -/
theorem varW_le_cosh (h : TwoSample ν s₁ s₂ p g) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    varW ν N s₁ s₂ p g t ≤ N * overlap ν s₁ s₂ p g * Real.cosh (t / 2) ^ 2 := by
  have hgv := varQ_le h.hg1 h.hgi (integrable_mul_respT h h.hgi h.hgm t)
    (integrable_mul_sq h h.hgi h.hgm t) 1
  have hpv := varQ_le h.hp1 h.hpi (integrable_mul_respT h h.hpi h.hpm t)
    (integrable_mul_sq h h.hpi h.hpm t) 0
  have hint0 := integrable_overlap_integrand h.hs₁.le h.hs₂.le h.hp0 h.hg0 h.hpm h.hgm h.hpi
  have hgi2 : Integrable (fun θ => g θ * (respT s₁ s₂ p g t θ - 1) ^ 2) ν :=
    integrable_mul_bdd h.hgi h.hgm (((measurable_respT h t).sub measurable_const).pow_const 2)
      zero_le_one fun θ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h0 := respT_nonneg h t θ
        have h1 := respT_le_one h t θ
        nlinarith
  have hpi2 : Integrable (fun θ => p θ * (respT s₁ s₂ p g t θ - 0) ^ 2) ν :=
    integrable_mul_bdd h.hpi h.hpm (((measurable_respT h t).sub measurable_const).pow_const 2)
      zero_le_one fun θ => by
        rw [abs_of_nonneg (sq_nonneg _), sub_zero]
        exact pow_le_one₀ (respT_nonneg h t θ) (respT_le_one h t θ)
  have hsum : s₂ * ∫ θ, g θ * (respT s₁ s₂ p g t θ - 1) ^ 2 ∂ν +
      s₁ * ∫ θ, p θ * (respT s₁ s₂ p g t θ - 0) ^ 2 ∂ν ≤
      Real.cosh (t / 2) ^ 2 * overlap ν s₁ s₂ p g := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hgi2.const_mul _) (hpi2.const_mul _), overlap, ← integral_const_mul]
    exact integral_mono ((hgi2.const_mul _).add (hpi2.const_mul _)) (hint0.const_mul _)
      fun θ => by beta_reduce; exact var_integrand_le h t θ
  unfold varW
  have h1 := mul_le_mul_of_nonneg_left hgv h.hs₂.le
  have h2 := mul_le_mul_of_nonneg_left hpv h.hs₁.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hN
  have h4 := mul_le_mul_of_nonneg_left hsum hN
  linarith

/-- `π_t = F_t(π*)` with `F_t(x) = e^t x/(1 + (e^t - 1) x)`. -/
lemma respT_eq_shift (h : TwoSample ν s₁ s₂ p g) (t : ℝ) (θ : Θ) :
    respT s₁ s₂ p g t θ = Real.exp t * respStar s₁ s₂ p g θ /
      (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) := by
  unfold respT respStar
  have ha := mul_nonneg h.hs₁.le (h.hp0 θ)
  have hb := mul_nonneg h.hs₂.le (h.hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hm | hm
  · have hp : s₁ * p θ = 0 := by linarith
    have hg : s₂ * g θ = 0 := by linarith
    have hg' : g θ = 0 := (mul_eq_zero.1 hg).resolve_left h.hs₂.ne'
    rw [hp, hg, hg']; simp
  · have hD : 0 < s₁ * p θ + s₂ * Real.exp t * g θ := by
      rw [show s₂ * Real.exp t * g θ = Real.exp t * (s₂ * g θ) by ring]
      exact pos_add_exp_mul ha hb hm t
    have hden : 1 + (Real.exp t - 1) * (s₂ * g θ / (s₁ * p θ + s₂ * g θ)) =
        (s₁ * p θ + s₂ * Real.exp t * g θ) / (s₁ * p θ + s₂ * g θ) := by
      field_simp
      ring
    rw [hden]
    field_simp

/-- A map that moves points of `[0, 1]` by at most a factor `L` multiplies variances by at most
`L²`. -/
lemma varQ_comp_le {q u : Θ → ℝ} {F : ℝ → ℝ} {L : ℝ} (hq1 : ∫ θ, q θ ∂ν = 1)
    (hq0 : ∀ θ, 0 ≤ q θ) (hqi : Integrable q ν) (hqm : Measurable q) (hum : Measurable u)
    (hFm : Measurable F) (hu0 : ∀ θ, 0 ≤ u θ) (hu1 : ∀ θ, u θ ≤ 1)
    (hF : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |F x - F y| ≤ L * |x - y|)
    (hFb : ∀ x, 0 ≤ x → x ≤ 1 → |F x| ≤ 1) :
    varQ ν q (fun θ => F (u θ)) ≤ L ^ 2 * varQ ν q u := by
  have hu : Integrable (fun θ => q θ * u θ) ν := integrable_mul_bdd hqi hqm hum zero_le_one
    fun θ => by rw [abs_of_nonneg (hu0 θ)]; exact hu1 θ
  have hu2 : Integrable (fun θ => q θ * u θ ^ 2) ν := integrable_mul_bdd hqi hqm
    (hum.pow_const 2) zero_le_one fun θ => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hu0 θ) (hu1 θ)
  have hFu : Integrable (fun θ => q θ * F (u θ)) ν := integrable_mul_bdd hqi hqm
    (hFm.comp hum) zero_le_one fun θ => hFb _ (hu0 θ) (hu1 θ)
  have hFu2 : Integrable (fun θ => q θ * F (u θ) ^ 2) ν := integrable_mul_bdd hqi hqm
    ((hFm.comp hum).pow_const 2) zero_le_one fun θ => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hFb _ (hu0 θ) (hu1 θ))
  -- `c = E_q u ∈ [0, 1]`
  have hc0 : 0 ≤ ∫ θ, q θ * u θ ∂ν := integral_nonneg fun θ => mul_nonneg (hq0 θ) (hu0 θ)
  have hc1 : ∫ θ, q θ * u θ ∂ν ≤ 1 := by
    rw [← hq1]
    exact integral_mono hu hqi fun θ => by
      beta_reduce; exact mul_le_of_le_one_right (hq0 θ) (hu1 θ)
  have hcomp := varQ_le hq1 hqi hFu hFu2 (F (∫ θ, q θ * u θ ∂ν))
  have hA : Integrable (fun θ => q θ * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2) ν := integrable_mul_bdd
    hqi hqm ((hum.sub measurable_const).pow_const 2) zero_le_one fun θ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hu0 θ; have := hu1 θ
      nlinarith
  have hB : Integrable (fun θ => q θ * (F (u θ) - F (∫ θ, q θ * u θ ∂ν)) ^ 2) ν :=
    integrable_mul_bdd hqi hqm (((hFm.comp hum).sub measurable_const).pow_const 2)
      (by norm_num : (0 : ℝ) ≤ 4) fun θ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := hFb _ (hu0 θ) (hu1 θ)
        have h2 := hFb _ hc0 hc1
        rw [abs_le] at h1 h2
        nlinarith
  have hmono : ∫ θ, q θ * (F (u θ) - F (∫ θ, q θ * u θ ∂ν)) ^ 2 ∂ν ≤
      ∫ θ, L ^ 2 * (q θ * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2) ∂ν := by
    refine integral_mono hB (hA.const_mul _) fun θ => ?_
    beta_reduce
    have hL := hF _ _ (hu0 θ) (hu1 θ) hc0 hc1
    have hsq : (F (u θ) - F (∫ θ, q θ * u θ ∂ν)) ^ 2 ≤ L ^ 2 * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2 := by
      rw [← sq_abs, ← sq_abs (u θ - _), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hL 2
    calc q θ * (F (u θ) - F (∫ θ, q θ * u θ ∂ν)) ^ 2
        ≤ q θ * (L ^ 2 * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hq0 θ)
      _ = L ^ 2 * (q θ * (u θ - ∫ θ, q θ * u θ ∂ν) ^ 2) := by ring
  rw [integral_const_mul, varQ_eq hq1 hqi hu hu2] at hmono
  exact hcomp.trans hmono

lemma measurable_shiftMap (t : ℝ) :
    Measurable fun x : ℝ => Real.exp t * x / (1 + (Real.exp t - 1) * x) :=
  (measurable_const.mul measurable_id).div
    (measurable_const.add (measurable_const.mul measurable_id))

lemma abs_shiftMap_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    |Real.exp t * x / (1 + (Real.exp t - 1) * x)| ≤ 1 := by
  have hr := Real.exp_pos t
  have hd : 0 < 1 + (Real.exp t - 1) * x := by
    rcases le_total 1 (Real.exp t) with h | h <;> nlinarith
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hr.le hx0) hd.le), div_le_one hd]
  nlinarith

/-- Lemma C.1(c): `e^{-2|t|} v(0) ≤ v(t) ≤ e^{2|t|} v(0)`. -/
theorem varW_bounds (h : TwoSample ν s₁ s₂ p g) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    Real.exp (-(2 * |t|)) * varW ν N s₁ s₂ p g 0 ≤ varW ν N s₁ s₂ p g t ∧
      varW ν N s₁ s₂ p g t ≤ Real.exp (2 * |t|) * varW ν N s₁ s₂ p g 0 := by
  have hπ0 : ∀ θ, 0 ≤ respStar s₁ s₂ p g θ := fun θ => by
    have := respT_nonneg h 0 θ; rwa [respT_zero] at this
  have hπ1 : ∀ θ, respStar s₁ s₂ p g θ ≤ 1 := fun θ => by
    have := respT_le_one h 0 θ; rwa [respT_zero] at this
  have hπm : Measurable (respStar s₁ s₂ p g) := by
    have := measurable_respT h 0; rwa [respT_zero] at this
  have hsq : Real.exp |t| ^ 2 = Real.exp (2 * |t|) := by rw [← Real.exp_natCast_mul]; norm_num
  have hFt := fun (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) =>
    abs_shiftMap_sub_le hx0 hx1 hy0 hy1 t
  have hFmt := fun (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) => by
    have := abs_shiftMap_sub_le hx0 hx1 hy0 hy1 (-t); rwa [abs_neg] at this
  -- `π_t = F_t ∘ π*` and `π* = F_{-t} ∘ π_t`
  have hfwd : respT s₁ s₂ p g t = fun θ => Real.exp t * respStar s₁ s₂ p g θ /
      (1 + (Real.exp t - 1) * respStar s₁ s₂ p g θ) := funext (respT_eq_shift h t)
  have hbwd : respStar s₁ s₂ p g = fun θ => Real.exp (-t) * respT s₁ s₂ p g t θ /
      (1 + (Real.exp (-t) - 1) * respT s₁ s₂ p g t θ) := by
    funext θ
    rw [respT_eq_shift h t θ, shiftMap_neg_shiftMap (hπ0 θ) (hπ1 θ) t]
  -- the four variance comparisons
  have up : ∀ {q : Θ → ℝ}, ∫ θ, q θ ∂ν = 1 → (∀ θ, 0 ≤ q θ) → Integrable q ν → Measurable q →
      varQ ν q (respT s₁ s₂ p g t) ≤ Real.exp (2 * |t|) * varQ ν q (respStar s₁ s₂ p g) := by
    intro q hq1 hq0 hqi hqm
    rw [hfwd, ← hsq]
    exact varQ_comp_le hq1 hq0 hqi hqm hπm (measurable_shiftMap t) hπ0 hπ1 hFt
      (fun x hx0 hx1 => abs_shiftMap_le hx0 hx1 t)
  have down : ∀ {q : Θ → ℝ}, ∫ θ, q θ ∂ν = 1 → (∀ θ, 0 ≤ q θ) → Integrable q ν → Measurable q →
      varQ ν q (respStar s₁ s₂ p g) ≤ Real.exp (2 * |t|) * varQ ν q (respT s₁ s₂ p g t) := by
    intro q hq1 hq0 hqi hqm
    rw [hbwd, ← hsq]
    exact varQ_comp_le hq1 hq0 hqi hqm (measurable_respT h t) (measurable_shiftMap (-t))
      (respT_nonneg h t) (respT_le_one h t) hFmt (fun x hx0 hx1 => abs_shiftMap_le hx0 hx1 (-t))
  have hug := up h.hg1 h.hg0 h.hgi h.hgm
  have hup := up h.hp1 h.hp0 h.hpi h.hpm
  have hdg := down h.hg1 h.hg0 h.hgi h.hgm
  have hdp := down h.hp1 h.hp0 h.hpi h.hpm
  have hE := Real.exp_pos (2 * |t|)
  have hinv : Real.exp (-(2 * |t|)) * Real.exp (2 * |t|) = 1 := by
    rw [← Real.exp_add]; simp
  unfold varW
  rw [respT_zero]
  constructor
  · -- multiply the `down` bounds by `e^{-2|t|}`
    have h1 := mul_le_mul_of_nonneg_left hdg (Real.exp_pos (-(2 * |t|))).le
    have h2 := mul_le_mul_of_nonneg_left hdp (Real.exp_pos (-(2 * |t|))).le
    rw [← mul_assoc, hinv, one_mul] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left h1 h.hs₂.le
    have h4 := mul_le_mul_of_nonneg_left h2 h.hs₁.le
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hN
    linarith
  · have h3 := mul_le_mul_of_nonneg_left hug h.hs₂.le
    have h4 := mul_le_mul_of_nonneg_left hup h.hs₁.le
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hN
    linarith

end BridgeBounds
