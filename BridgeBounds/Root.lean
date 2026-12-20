/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.SignReduction

/-!
# The estimate is the unique root of `W` (Lemma 1(c))

If every posterior draw has `f > 0`, every proposal draw has `g > 0`, and both samples meet
`A = {f > 0, g > 0}`, then `W` has a unique root `r` and `ĉ = r` (`exists_root_of_meet`,
`root_unique`). These are the hypotheses of the paper's Lemma 1(c).

The statement is pathwise. The first two hypotheses hold almost surely when the draws come from
`p` and from `g`. Without them the conclusion can fail for some realizations: a posterior draw
with `f = 0` and `g > 0` adds `-1` to `W` for every `c`. The second claim of Lemma 1(c), that
`Ẑ` is the unique positive solution of eq. (1), is not formalized.

The proof squeezes `π_c` between `0` and a multiple of `e^c` as `c → -∞`, and `1 - π_c` between
`0` and a multiple of `e^{-c}` as `c → +∞`, then applies the intermediate value theorem.
-/

@[expose] public section

open Filter Topology

namespace BridgeBounds

noncomputable section

/-! ## Bounds and limits of the responsibility -/

section RespLimits

variable {s₁ s₂ a b : ℝ}

lemma resp_nonneg (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    0 ≤ resp s₁ s₂ a b c :=
  div_nonneg (mul_nonneg (mul_nonneg hs₂.le (Real.exp_pos c).le) hb)
    (add_nonneg (mul_nonneg hs₁.le ha) (mul_nonneg (mul_nonneg hs₂.le (Real.exp_pos c).le) hb))

lemma resp_le_one (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    resp s₁ s₂ a b c ≤ 1 := by
  unfold resp
  have hX : 0 ≤ s₂ * Real.exp c * b := mul_nonneg (mul_nonneg hs₂.le (Real.exp_pos c).le) hb
  have hY : 0 ≤ s₁ * a := mul_nonneg hs₁.le ha
  rcases eq_or_lt_of_le (add_nonneg hY hX) with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_iff₀ h]; linarith

/-- As `c → -∞`, `π_c(θ) → 0` where `f(θ) > 0`. -/
lemma tendsto_resp_atBot (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (resp s₁ s₂ a b) atBot (𝓝 0) := by
  have hC : Tendsto (fun c => s₂ * b / (s₁ * a) * Real.exp c) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.const_mul (s₂ * b / (s₁ * a))
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
    (fun c => resp_nonneg hs₁ hs₂ ha.le hb c) (fun c => ?_)
  have hX : 0 ≤ s₂ * Real.exp c * b := mul_nonneg (mul_nonneg hs₂.le (Real.exp_pos c).le) hb
  have hpos : 0 < s₁ * a := mul_pos hs₁ ha
  have hden : s₁ * a ≤ s₁ * a + s₂ * Real.exp c * b := by linarith
  calc resp s₁ s₂ a b c = s₂ * Real.exp c * b / (s₁ * a + s₂ * Real.exp c * b) := rfl
    _ ≤ s₂ * Real.exp c * b / (s₁ * a) := div_le_div_of_nonneg_left hX hpos hden
    _ = s₂ * b / (s₁ * a) * Real.exp c := by ring

/-- As `c → +∞`, `1 - π_c(θ) → 0` where `g(θ) > 0`. -/
lemma tendsto_one_sub_resp_atTop (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun c => 1 - resp s₁ s₂ a b c) atTop (𝓝 0) := by
  have hC : Tendsto (fun c => s₁ * a / (s₂ * b) * Real.exp (-c)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (s₁ * a / (s₂ * b))
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
    (fun c => sub_nonneg.mpr (resp_le_one hs₁ hs₂ ha hb.le c)) (fun c => ?_)
  have hX : 0 < s₂ * Real.exp c * b := mul_pos (mul_pos hs₂ (Real.exp_pos c)) hb
  have hY : 0 ≤ s₁ * a := mul_nonneg hs₁.le ha
  have hD : 0 < s₁ * a + s₂ * Real.exp c * b := by linarith
  have h1 : 1 - resp s₁ s₂ a b c = s₁ * a / (s₁ * a + s₂ * Real.exp c * b) := by
    unfold resp
    rw [one_sub_div hD.ne']
    ring
  have hs₂' : s₂ ≠ 0 := hs₂.ne'
  have hb' : b ≠ 0 := hb.ne'
  have he : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  rw [h1]
  calc s₁ * a / (s₁ * a + s₂ * Real.exp c * b) ≤ s₁ * a / (s₂ * Real.exp c * b) :=
        div_le_div_of_nonneg_left hY hX (by linarith)
    _ = s₁ * a / (s₂ * b) * Real.exp (-c) := by
        rw [Real.exp_neg]
        field_simp

end RespLimits

/-- The limit of a finite sum is the sum of the limits. -/
lemma tendsto_sum_of_tendsto {ι : Type*} (F : ι → ℝ → ℝ) (L : ι → ℝ) (l : Filter ℝ) :
    ∀ t : Finset ι, (∀ i ∈ t, Tendsto (F i) l (𝓝 (L i))) →
      Tendsto (fun c => ∑ i ∈ t, F i c) l (𝓝 (∑ i ∈ t, L i)) := by
  classical
  intro t
  refine Finset.induction_on t ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  · intro i u hi ih hF
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i u)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-! ## The root -/

section Root

variable {Θ : Type*} {s₁ s₂ : ℝ} {f g : Θ → ℝ} {N₁ N₂ : ℕ}
  {post : Fin N₁ → Θ} {prop : Fin N₂ → Θ}

/-- Lemma 1(c): if both samples meet `A`, then `W` has a root `r`, and `ĉ = r`. -/
theorem exists_root_of_meet (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ)
    (hg : ∀ θ, 0 ≤ g θ) (hpostf : ∀ j, 0 < f (post j)) (hpropg : ∀ i, 0 < g (prop i))
    (hprop : ∃ i, InA f g (prop i)) (hpost : ∃ j, InA f g (post j)) :
    ∃ r : ℝ, W s₁ s₂ f g post prop r = 0 ∧ estimate (W s₁ s₂ f g post prop) = (r : EReal) := by
  obtain ⟨i₀, hi₀⟩ := hprop
  obtain ⟨j₀, hj₀⟩ := hpost
  have hanti : Antitone (W s₁ s₂ f g post prop) := W_antitone hs₁ hs₂ hf hg
  have hstrict : StrictAnti (W s₁ s₂ f g post prop) :=
    W_strictAnti hs₁ hs₂ hf hg (Or.inl ⟨i₀, hi₀⟩)
  have hcont : Continuous (W s₁ s₂ f g post prop) := W_continuous hs₁ hs₂ hf hg
  -- a point where `W > 0`
  have hlow : Tendsto (fun c => (1 - resp s₁ s₂ (f (prop i₀)) (g (prop i₀)) c) -
      ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c) atBot (𝓝 1) := by
    have h1 : Tendsto (fun c => 1 - resp s₁ s₂ (f (prop i₀)) (g (prop i₀)) c) atBot (𝓝 1) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1)).sub
        (tendsto_resp_atBot hs₁ hs₂ hi₀.1 (hg (prop i₀)))
      simpa using h
    have h2 : Tendsto (fun c => ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c) atBot (𝓝 0) := by
      have h := tendsto_sum_of_tendsto (fun j c => resp s₁ s₂ (f (post j)) (g (post j)) c)
        (fun _ => 0) atBot Finset.univ
        (fun j _ => tendsto_resp_atBot hs₁ hs₂ (hpostf j) (hg (post j)))
      simpa using h
    have h := h1.sub h2
    simpa using h
  obtain ⟨c₀, hc₀⟩ := (hlow.eventually (lt_mem_nhds zero_lt_one)).exists
  have hc₀' : 0 < (1 - resp s₁ s₂ (f (prop i₀)) (g (prop i₀)) c₀) -
      ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c₀ := hc₀
  have hW0 : 0 < W s₁ s₂ f g post prop c₀ := by
    have hsingle : 1 - resp s₁ s₂ (f (prop i₀)) (g (prop i₀)) c₀ ≤
        ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c₀) :=
      Finset.single_le_sum (fun i _ => sub_nonneg.mpr (resp_le_one hs₁ hs₂ (hf _) (hg _) c₀))
        (Finset.mem_univ i₀)
    unfold W
    linarith
  -- a point where `W < 0`
  have hhigh : Tendsto (fun c => (∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)) -
      resp s₁ s₂ (f (post j₀)) (g (post j₀)) c) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun c => ∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)) atTop
        (𝓝 0) := by
      have h := tendsto_sum_of_tendsto (fun i c => 1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c)
        (fun _ => 0) atTop Finset.univ
        (fun i _ => tendsto_one_sub_resp_atTop hs₁ hs₂ (hf (prop i)) (hpropg i))
      simpa using h
    have h2 : Tendsto (fun c => resp s₁ s₂ (f (post j₀)) (g (post j₀)) c) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        (tendsto_one_sub_resp_atTop hs₁ hs₂ (hf (post j₀)) hj₀.2)
      simpa using h
    have h := h1.sub h2
    simpa using h
  obtain ⟨c₁, hc₁⟩ := (hhigh.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
  have hc₁' : (∑ i, (1 - resp s₁ s₂ (f (prop i)) (g (prop i)) c₁)) -
      resp s₁ s₂ (f (post j₀)) (g (post j₀)) c₁ < 0 := hc₁
  have hW1 : W s₁ s₂ f g post prop c₁ < 0 := by
    have hsingle : resp s₁ s₂ (f (post j₀)) (g (post j₀)) c₁ ≤
        ∑ j, resp s₁ s₂ (f (post j)) (g (post j)) c₁ :=
      Finset.single_le_sum (fun j _ => resp_nonneg hs₁ hs₂ (hf _) (hg _) c₁) (Finset.mem_univ j₀)
    unfold W
    linarith
  -- the intermediate value theorem
  have hle : c₀ ≤ c₁ := by
    by_contra h
    push Not at h
    have h' := hanti h.le
    linarith
  obtain ⟨r, _, hWr⟩ : (0 : ℝ) ∈ W s₁ s₂ f g post prop '' Set.Icc c₀ c₁ :=
    intermediate_value_Icc' hle hcont.continuousOn ⟨hW1.le, hW0.le⟩
  refine ⟨r, hWr, le_antisymm ?_ ?_⟩
  · exact (estimate_le_iff hanti hcont r).mpr hWr.le
  · exact (le_estimate_iff hstrict hcont r).mpr hWr.ge

/-- Lemma 1(c): the root is unique as soon as one draw lies in `A`. -/
theorem root_unique (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf : ∀ θ, 0 ≤ f θ) (hg : ∀ θ, 0 ≤ g θ)
    (hA : (∃ i, InA f g (prop i)) ∨ ∃ j, InA f g (post j)) {r r' : ℝ}
    (hr : W s₁ s₂ f g post prop r = 0) (hr' : W s₁ s₂ f g post prop r' = 0) : r = r' :=
  (W_strictAnti hs₁ hs₂ hf hg hA).injective (hr.trans hr'.symm)

end Root

end

end BridgeBounds

end
