/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib

/-!
# Sign reduction

Lemma 1(b),(c) and Theorem 5(a) of the paper, in pathwise form: every statement holds for
every realization of the draws, hence for every joint law of the draws.

* `resp` is the responsibility `π_c(θ) = s₂ e^c g(θ) / (s₁ f(θ) + s₂ e^c g(θ))` (Section 2),
  written in terms of the values `a = f θ ≥ 0` and `b = g θ ≥ 0`.
* `W` is the estimating function `W(c) = ∑ᵢ (1 - π_c(θ̃ᵢ)) - ∑ⱼ π_c(θ*ⱼ)` (eq. (2)), over the
  proposal draws `prop` and the posterior draws `post`.
* `estimate W = sup {c : W c > 0} ∈ [-∞, ∞]` is `ĉ` of Lemma 1(c).

For a non-increasing continuous `W`, `estimate W ≤ c ↔ W c ≤ 0` (`estimate_le_iff`); this is
the first claim of Theorem 5(a) with `c = c* + t`.

Not formalized: the formula `W'(c) = -∑ π_c (1 - π_c)` in Lemma 1(b).
-/

@[expose] public section

open Filter Topology

namespace BridgeBounds

noncomputable section

/-! ## The responsibility -/

section Resp

/-- The responsibility `π_c` at a point where `f = a` and `g = b` (Section 2). -/
def resp (s₁ s₂ a b c : ℝ) : ℝ := s₂ * Real.exp c * b / (s₁ * a + s₂ * Real.exp c * b)

variable {s₁ s₂ a b : ℝ}

lemma resp_den_pos (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) (c : ℝ) : 0 < s₁ * a + s₂ * Real.exp c * b := by
  rcases hab with h | h
  · have h1 : 0 ≤ s₂ * Real.exp c * b := mul_nonneg (mul_nonneg hs₂.le (Real.exp_pos c).le) hb
    have h2 : 0 < s₁ * a := mul_pos hs₁ h
    linarith
  · have h1 : 0 ≤ s₁ * a := mul_nonneg hs₁.le ha
    have h2 : 0 < s₂ * Real.exp c * b := mul_pos (mul_pos hs₂ (Real.exp_pos c)) h
    linarith

lemma resp_sub (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b)
    (c c' : ℝ) :
    resp s₁ s₂ a b c' - resp s₁ s₂ a b c =
      s₁ * s₂ * a * b * (Real.exp c' - Real.exp c) /
        ((s₁ * a + s₂ * Real.exp c * b) * (s₁ * a + s₂ * Real.exp c' * b)) := by
  have h1 := (resp_den_pos hs₁ hs₂ ha hb hab c).ne'
  have h2 := (resp_den_pos hs₁ hs₂ ha hb hab c').ne'
  unfold resp
  rw [div_sub_div _ _ h2 h1]
  congr 1
  · ring
  · ring

/-- `c ↦ π_c(θ)` is non-decreasing. -/
lemma resp_monotone (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Monotone (resp s₁ s₂ a b) := by
  intro c c' hcc'
  by_cases hab : 0 < a ∨ 0 < b
  · have hd := resp_sub hs₁ hs₂ ha hb hab c c'
    have hnum : 0 ≤ s₁ * s₂ * a * b * (Real.exp c' - Real.exp c) := by
      have h : 0 ≤ Real.exp c' - Real.exp c := sub_nonneg.mpr (Real.exp_le_exp.mpr hcc')
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs₁.le hs₂.le) ha) hb) h
    have hden : 0 < (s₁ * a + s₂ * Real.exp c * b) * (s₁ * a + s₂ * Real.exp c' * b) :=
      mul_pos (resp_den_pos hs₁ hs₂ ha hb hab c) (resp_den_pos hs₁ hs₂ ha hb hab c')
    have h : 0 ≤ resp s₁ s₂ a b c' - resp s₁ s₂ a b c := by
      rw [hd]; exact div_nonneg hnum hden.le
    linarith
  · push Not at hab
    have ha0 : a = 0 := le_antisymm hab.1 ha
    have hb0 : b = 0 := le_antisymm hab.2 hb
    simp [resp, ha0, hb0]

/-- `c ↦ π_c(θ)` is strictly increasing when `θ ∈ A = {f > 0, g > 0}`. -/
lemma resp_strictMono (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 < a) (hb : 0 < b) :
    StrictMono (resp s₁ s₂ a b) := by
  intro c c' hcc'
  have hab : 0 < a ∨ 0 < b := Or.inl ha
  have hd := resp_sub hs₁ hs₂ ha.le hb.le hab c c'
  have hnum : 0 < s₁ * s₂ * a * b * (Real.exp c' - Real.exp c) := by
    have h : 0 < Real.exp c' - Real.exp c := sub_pos.mpr (Real.exp_lt_exp.mpr hcc')
    exact mul_pos (mul_pos (mul_pos (mul_pos hs₁ hs₂) ha) hb) h
  have hden : 0 < (s₁ * a + s₂ * Real.exp c * b) * (s₁ * a + s₂ * Real.exp c' * b) :=
    mul_pos (resp_den_pos hs₁ hs₂ ha.le hb.le hab c) (resp_den_pos hs₁ hs₂ ha.le hb.le hab c')
  have h : 0 < resp s₁ s₂ a b c' - resp s₁ s₂ a b c := by
    rw [hd]; exact div_pos hnum hden
  linarith

lemma resp_continuous (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous (resp s₁ s₂ a b) := by
  by_cases hab : 0 < a ∨ 0 < b
  · have hnum : Continuous fun c : ℝ => s₂ * Real.exp c * b :=
      (continuous_const.mul Real.continuous_exp).mul continuous_const
    have hden : Continuous fun c : ℝ => s₁ * a + s₂ * Real.exp c * b :=
      continuous_const.add hnum
    change Continuous fun c => s₂ * Real.exp c * b / (s₁ * a + s₂ * Real.exp c * b)
    exact hnum.div hden fun c => (resp_den_pos hs₁ hs₂ ha hb hab c).ne'
  · push Not at hab
    have ha0 : a = 0 := le_antisymm hab.1 ha
    have hb0 : b = 0 := le_antisymm hab.2 hb
    have h : resp s₁ s₂ a b = fun _ => 0 := by
      funext c; simp [resp, ha0, hb0]
    rw [h]; exact continuous_const

end Resp

/-! ## Finite sums of continuous functions -/

/-- A finite sum of continuous real functions is continuous. -/
lemma continuous_sum_of_continuous {ι : Type*} (F : ι → ℝ → ℝ) :
    ∀ t : Finset ι, (∀ i ∈ t, Continuous (F i)) → Continuous fun c => ∑ i ∈ t, F i c := by
  classical
  intro t
  refine Finset.induction_on t ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact continuous_const
  · intro i u hi ih hF
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i u)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-! ## The estimating function -/

section EstimatingFunction

variable {Θ : Type*}

/-- The estimating function (eq. (2)): `W(c) = ∑ᵢ (1 - π_c(θ̃ᵢ)) - ∑ⱼ π_c(θ*ⱼ)`. -/
def W (s₁ s₂ : ℝ) (f g : Θ → ℝ) {N₁ N₂ : ℕ} (post : Fin N₁ → Θ) (prop : Fin N₂ → Θ)
    (c : ℝ) : ℝ :=
  (∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)) - ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c

/-- A point lies in `A = {f > 0, g > 0}` (Lemma 1). -/
def InA (f g : Θ → ℝ) (θ : Θ) : Prop := 0 < f θ ∧ 0 < g θ

variable {s₁ s₂ : ℝ} {f g : Θ → ℝ} {N₁ N₂ : ℕ} {post : Fin N₁ → Θ} {prop : Fin N₂ → Θ}

/-- Lemma 1(b): `W` is non-increasing. -/
lemma W_antitone (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ) (hg : ∀ θ, 0 ≤ g θ) :
    Antitone (W s₁ s₂ f g post prop) := by
  intro c c' hcc'
  unfold W
  have h1 : ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c') ≤
      ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c) :=
    Finset.sum_le_sum fun i _ => by
      have h := resp_monotone hs₁ hs₂ (hf (prop i)) (hg (prop i)) hcc'
      linarith
  have h2 : ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c ≤
      ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c' :=
    Finset.sum_le_sum fun j _ => resp_monotone hs₁ hs₂ (hf (post j)) (hg (post j)) hcc'
  linarith

/-- Lemma 1(b): `W` is strictly decreasing as soon as one draw lies in `A`. -/
lemma W_strictAnti (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ) (hg : ∀ θ, 0 ≤ g θ)
    (hA : (∃ i, InA f g (prop i)) ∨ ∃ j, InA f g (post j)) :
    StrictAnti (W s₁ s₂ f g post prop) := by
  intro c c' hcc'
  unfold W
  have hmono : ∀ θ, resp s₁ s₂ (f θ) (g θ) c ≤ resp s₁ s₂ (f θ) (g θ) c' := fun θ =>
    resp_monotone hs₁ hs₂ (hf θ) (hg θ) hcc'.le
  rcases hA with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have h1 : ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c') <
        ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c) := by
      apply Finset.sum_lt_sum
      · intro i _
        have h := hmono (prop i)
        linarith
      · refine ⟨i₀, Finset.mem_univ _, ?_⟩
        have h := resp_strictMono hs₁ hs₂ hi₀.1 hi₀.2 hcc'
        linarith
    have h2 : ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c ≤
        ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c' :=
      Finset.sum_le_sum fun j _ => hmono (post j)
    linarith
  · have h1 : ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c') ≤
        ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c) :=
      Finset.sum_le_sum fun i _ => by
        have h := hmono (prop i)
        linarith
    have h2 : ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c <
        ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c' := by
      apply Finset.sum_lt_sum
      · intro j _
        exact hmono (post j)
      · exact ⟨j₀, Finset.mem_univ _, resp_strictMono hs₁ hs₂ hj₀.1 hj₀.2 hcc'⟩
    linarith

/-- Lemma 1(b): `W` is continuous. -/
lemma W_continuous (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ) (hg : ∀ θ, 0 ≤ g θ) :
    Continuous (W s₁ s₂ f g post prop) := by
  have hc : ∀ θ, Continuous (resp s₁ s₂ (f θ) (g θ)) := fun θ =>
    resp_continuous hs₁ hs₂ (hf θ) (hg θ)
  change Continuous fun c => (∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)) -
      ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c
  refine Continuous.sub ?_ ?_
  · exact continuous_sum_of_continuous (fun i c => 1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)
      Finset.univ fun i _ => continuous_const.sub (hc (prop i))
  · exact continuous_sum_of_continuous (fun j c => resp s₁ s₂ (f (post j)) (g (post j)) c)
      Finset.univ fun j _ => hc (post j)

end EstimatingFunction

/-! ## The estimate and the sign reduction -/

section Estimate

/-- `ĉ = sup {c : W c > 0} ∈ [-∞, ∞]` (Lemma 1(c)). -/
def estimate (W : ℝ → ℝ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' {x | 0 < W x})

variable {W : ℝ → ℝ}

/-- For non-increasing continuous `W`: `ĉ ≤ c ↔ W c ≤ 0`. -/
theorem estimate_le_iff (hW : Antitone W) (hcont : Continuous W) (c : ℝ) :
    estimate W ≤ (c : EReal) ↔ W c ≤ 0 := by
  constructor
  · intro h
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ x in 𝓝 c, 0 < W x := (hcont.tendsto c).eventually (lt_mem_nhds hpos)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : 0 < W (c + ε / 2) := by
      apply hball
      have hd : dist (c + ε / 2) c = ε / 2 := by
        rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]
      rw [hd]; linarith
    have h1 : ((c + ε / 2 : ℝ) : EReal) ≤ estimate W :=
      le_sSup (Set.mem_image_of_mem _ hmem)
    have h2 : ((c + ε / 2 : ℝ) : EReal) ≤ (c : EReal) := h1.trans h
    have h3 : c + ε / 2 ≤ c := EReal.coe_le_coe_iff.mp h2
    linarith
  · intro h
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    by_contra hlt
    push Not at hlt
    have hWx : W x ≤ W c := hW hlt.le
    simp only [Set.mem_ofPred_eq] at hx
    linarith

/-- For non-increasing continuous `W`: `c ≤ ĉ → 0 ≤ W c`. -/
theorem nonneg_of_le_estimate (hW : Antitone W) (hcont : Continuous W) (c : ℝ)
    (h : (c : EReal) ≤ estimate W) : 0 ≤ W c := by
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ x in 𝓝 c, W x < 0 := (hcont.tendsto c).eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hneg' : W (c - ε / 2) < 0 := by
    apply hball
    have hd : dist (c - ε / 2) c = ε / 2 := by
      rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]
    rw [hd]; linarith
  have hle : estimate W ≤ ((c - ε / 2 : ℝ) : EReal) := by
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    by_contra hlt
    push Not at hlt
    have hWx : W x ≤ W (c - ε / 2) := hW hlt.le
    simp only [Set.mem_ofPred_eq] at hx
    linarith
  have h2 : (c : EReal) ≤ ((c - ε / 2 : ℝ) : EReal) := h.trans hle
  have h3 : c ≤ c - ε / 2 := EReal.coe_le_coe_iff.mp h2
  linarith

/-- For strictly decreasing continuous `W`: `c ≤ ĉ ↔ 0 ≤ W c`. -/
theorem le_estimate_iff (hW : StrictAnti W) (hcont : Continuous W) (c : ℝ) :
    (c : EReal) ≤ estimate W ↔ 0 ≤ W c := by
  refine ⟨nonneg_of_le_estimate hW.antitone hcont c, fun h => ?_⟩
  apply le_of_forall_lt
  intro e he
  obtain ⟨x, hex, hxc⟩ := EReal.lt_iff_exists_real_btwn.mp he
  have hxc' : x < c := EReal.coe_lt_coe_iff.mp hxc
  have hWx : 0 < W x := lt_of_le_of_lt h (hW hxc')
  exact lt_of_lt_of_le hex (le_sSup (Set.mem_image_of_mem _ hWx))

end Estimate

/-! ## Theorem 5(a) for the estimating function of the paper -/

section Theorem5a

variable {Θ : Type*} {s₁ s₂ : ℝ} {f g : Θ → ℝ} {N₁ N₂ : ℕ}
  {post : Fin N₁ → Θ} {prop : Fin N₂ → Θ}

/-- Theorem 5(a), first claim: `{Δ ≤ t} = {W(c* + t) ≤ 0}`, for every realization of the draws. -/
theorem sign_reduction (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ) (hg : ∀ θ, 0 ≤ g θ)
    (cstar t : ℝ) :
    estimate (W s₁ s₂ f g post prop) ≤ ((cstar + t : ℝ) : EReal) ↔
      W s₁ s₂ f g post prop (cstar + t) ≤ 0 :=
  estimate_le_iff (W_antitone hs₁ hs₂ hf hg) (W_continuous hs₁ hs₂ hf hg) (cstar + t)

/-- Theorem 5(a), second claim: `{Δ ≥ t} ⊆ {W(c* + t) ≥ 0}`. -/
theorem sign_reduction_ge (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ)
    (hg : ∀ θ, 0 ≤ g θ) (cstar t : ℝ)
    (h : ((cstar + t : ℝ) : EReal) ≤ estimate (W s₁ s₂ f g post prop)) :
    0 ≤ W s₁ s₂ f g post prop (cstar + t) :=
  nonneg_of_le_estimate (W_antitone hs₁ hs₂ hf hg) (W_continuous hs₁ hs₂ hf hg) (cstar + t) h

/-- Theorem 5(a), equality case: `{Δ ≥ t} = {W(c* + t) ≥ 0}` whenever some draw lies in `A`. -/
theorem sign_reduction_ge_iff (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ)
    (hg : ∀ θ, 0 ≤ g θ) (hA : (∃ i, InA f g (prop i)) ∨ ∃ j, InA f g (post j)) (cstar t : ℝ) :
    ((cstar + t : ℝ) : EReal) ≤ estimate (W s₁ s₂ f g post prop) ↔
      0 ≤ W s₁ s₂ f g post prop (cstar + t) :=
  le_estimate_iff (W_strictAnti hs₁ hs₂ hf hg hA) (W_continuous hs₁ hs₂ hf hg) (cstar + t)

end Theorem5a

end

end BridgeBounds

end
