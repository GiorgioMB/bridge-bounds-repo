/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Contrast

/-!
# Edge overlaps and two-sample overlaps (Corollary 15(c))

The finite-space model of `Potential`, with `w ≥ 0`; integrals are the weighted sums
`∑ θ, w θ * (⋯)` of that model. For `i ≠ j`:

* `pairMix s P i j = m_ij = s_i p_i + s_j p_j`;
* `twoSampleOverlap w s P i j = H⁽²⁾_ij`, the overlap of Definition 2 for `p_i` and `p_j` alone,
  with fractions `s_i / (s_i + s_j)` and `s_j / (s_i + s_j)`;
* `intrusion w s P i j = ι_ij = ∑_{l ≠ i,j} s_l ∫ p_i p_j p_l / m_ij² / ∫ p_i p_j / m_ij`.

Corollary 15(c), first claim: the edge overlap `H_ij = s_i 𝒪_ij` of the overlap graph satisfies
`(s_i + s_j) H⁽²⁾_ij / (1 + ι_ij) ≤ H_ij ≤ (s_i + s_j) H⁽²⁾_ij` (`edgeOverlap_ge`,
`edgeOverlap_le`). The upper bound uses `m ≥ m_ij`. The lower bound uses Cauchy–Schwarz,
`(∫ p_i p_j / m_ij)² ≤ ∫ (p_i p_j / m) · ∫ (p_i p_j m / m_ij²)`, and
`m = m_ij + ∑_{l ≠ i,j} s_l p_l`.
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]
variable {w : Θ → ℝ} {s : ι → ℝ} {P : ι → Θ → ℝ}

/-- `m_ij = s_i p_i + s_j p_j`. -/
def pairMix (s : ι → ℝ) (P : ι → Θ → ℝ) (i j : ι) (θ : Θ) : ℝ := s i * P i θ + s j * P j θ

/-- The two-sample overlap `H⁽²⁾_ij`: the overlap of Definition 2 for `p_i` and `p_j` alone,
with fractions `s_i / (s_i + s_j)` and `s_j / (s_i + s_j)`. -/
def twoSampleOverlap (w : Θ → ℝ) (s : ι → ℝ) (P : ι → Θ → ℝ) (i j : ι) : ℝ :=
  ∑ θ, w θ * (s i / (s i + s j) * P i θ) * (s j / (s i + s j) * P j θ) /
    (s i / (s i + s j) * P i θ + s j / (s i + s j) * P j θ)

/-- The intrusion `ι_ij` of the other distributions into the overlap of `p_i` and `p_j`. -/
def intrusion (w : Θ → ℝ) (s : ι → ℝ) (P : ι → Θ → ℝ) (i j : ι) : ℝ :=
  (∑ l ∈ (Finset.univ.erase i).erase j,
      s l * ∑ θ, w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2) /
    ∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ

/-! ## Pointwise facts -/

omit [Fintype ι] [DecidableEq ι] [Fintype Θ] in
lemma pairMix_nonneg (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (i j : ι) (θ : Θ) :
    0 ≤ pairMix s P i j θ :=
  add_nonneg (mul_nonneg (hs i).le (hP i θ)) (mul_nonneg (hs j).le (hP j θ))

omit [Fintype ι] [DecidableEq ι] [Fintype Θ] in
/-- Where `m_ij = 0`, both `p_i` and `p_j` vanish. -/
lemma P_eq_zero_of_pairMix_eq_zero (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) {i j : ι}
    {θ : Θ} (h : pairMix s P i j θ = 0) : P i θ = 0 ∧ P j θ = 0 := by
  have hi := mul_nonneg (hs i).le (hP i θ)
  have hj := mul_nonneg (hs j).le (hP j θ)
  unfold pairMix at h
  have h1 : s i * P i θ = 0 := by linarith
  have h2 : s j * P j θ = 0 := by linarith
  exact ⟨(mul_eq_zero.mp h1).resolve_left (hs i).ne', (mul_eq_zero.mp h2).resolve_left (hs j).ne'⟩

omit [Fintype Θ] in
/-- `m = m_ij + ∑_{l ≠ i,j} s_l p_l`. -/
lemma mix_eq_pairMix_add {i j : ι} (hij : i ≠ j) (θ : Θ) :
    mix s P θ = pairMix s P i j θ + ∑ l ∈ (Finset.univ.erase i).erase j, s l * P l θ := by
  unfold mix pairMix
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  ring

omit [Fintype Θ] [DecidableEq ι] in
lemma pairMix_le_mix (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) {i j : ι} (hij : i ≠ j)
    (θ : Θ) : pairMix s P i j θ ≤ mix s P θ := by
  classical
  rw [mix_eq_pairMix_add hij θ]
  have h : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase j, s l * P l θ :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hs l).le (hP l θ)
  linarith

/-! ## The edge overlap and the two-sample overlap as sums -/

omit [DecidableEq ι] in
/-- `H_ij = s_i 𝒪_ij = s_i s_j ∫ p_i p_j / m`. -/
lemma edgeOverlap_eq (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (i j : ι) :
    s i * overlapMat w s P i j = s i * s j * ∑ θ, w θ * P i θ * P j θ / mix s P θ := by
  rw [s_mul_overlapMat hs hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  unfold piStar
  rcases eq_or_ne (mix s P θ) 0 with h | h
  · rw [h]
    simp
  · field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- `(s_i + s_j) H⁽²⁾_ij = s_i s_j ∫ p_i p_j / m_ij`. -/
lemma twoSampleOverlap_eq (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (i j : ι) :
    (s i + s j) * twoSampleOverlap w s P i j =
      s i * s j * ∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ := by
  unfold twoSampleOverlap
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hS : s i + s j ≠ 0 := (add_pos (hs i) (hs j)).ne'
  rcases eq_or_ne (pairMix s P i j θ) 0 with h | h
  · obtain ⟨hi, hj⟩ := P_eq_zero_of_pairMix_eq_zero hs hP h
    rw [hi, hj]
    simp
  · unfold pairMix at h ⊢
    field_simp

/-! ## Corollary 15(c): the edge bounds -/

omit [DecidableEq ι] in
/-- Corollary 15(c), upper bound: `H_ij ≤ (s_i + s_j) H⁽²⁾_ij`. -/
theorem edgeOverlap_le (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    {i j : ι} (hij : i ≠ j) :
    s i * overlapMat w s P i j ≤ (s i + s j) * twoSampleOverlap w s P i j := by
  rw [edgeOverlap_eq hs hP, twoSampleOverlap_eq hs hP]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => ?_)
    (mul_nonneg (hs i).le (hs j).le)
  have hnum : 0 ≤ w θ * P i θ * P j θ := mul_nonneg (mul_nonneg (hw θ) (hP i θ)) (hP j θ)
  rcases eq_or_lt_of_le (pairMix_nonneg hs hP i j θ) with h | h
  · obtain ⟨hi, _⟩ := P_eq_zero_of_pairMix_eq_zero hs hP h.symm
    rw [hi]
    simp
  · exact div_le_div_of_nonneg_left hnum h (pairMix_le_mix hs hP hij θ)

/-- Corollary 15(c), lower bound: `(s_i + s_j) H⁽²⁾_ij / (1 + ι_ij) ≤ H_ij`. -/
theorem edgeOverlap_ge (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    {i j : ι} (hij : i ≠ j) :
    (s i + s j) * twoSampleOverlap w s P i j / (1 + intrusion w s P i j) ≤
      s i * overlapMat w s P i j := by
  have hc : ∀ θ, 0 ≤ w θ * P i θ * P j θ := fun θ =>
    mul_nonneg (mul_nonneg (hw θ) (hP i θ)) (hP j θ)
  -- the two pointwise identities behind the Cauchy–Schwarz step
  have hpt1 : ∀ θ, w θ * P i θ * P j θ / mix s P θ * (mix s P θ / pairMix s P i j θ) =
      w θ * P i θ * P j θ / pairMix s P i j θ := by
    intro θ
    rcases eq_or_lt_of_le (pairMix_nonneg hs hP i j θ) with h | h
    · obtain ⟨hi, _⟩ := P_eq_zero_of_pairMix_eq_zero hs hP h.symm
      rw [hi]
      simp
    · have hm : mix s P θ ≠ 0 := (lt_of_lt_of_le h (pairMix_le_mix hs hP hij θ)).ne'
      have hM : pairMix s P i j θ ≠ 0 := h.ne'
      field_simp
  have hpt3 : ∀ θ, w θ * P i θ * P j θ / mix s P θ * (mix s P θ / pairMix s P i j θ) ^ 2 =
      w θ * P i θ * P j θ / pairMix s P i j θ + ∑ l ∈ (Finset.univ.erase i).erase j,
        s l * (w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2) := by
    intro θ
    rcases eq_or_lt_of_le (pairMix_nonneg hs hP i j θ) with h | h
    · obtain ⟨hi, _⟩ := P_eq_zero_of_pairMix_eq_zero hs hP h.symm
      rw [hi]
      simp
    · have hM : pairMix s P i j θ ≠ 0 := h.ne'
      have hm : mix s P θ ≠ 0 := (lt_of_lt_of_le h (pairMix_le_mix hs hP hij θ)).ne'
      have hsum : ∑ l ∈ (Finset.univ.erase i).erase j,
          s l * (w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2) =
          w θ * P i θ * P j θ / pairMix s P i j θ ^ 2 *
            ∑ l ∈ (Finset.univ.erase i).erase j, s l * P l θ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have hmix := mix_eq_pairMix_add (s := s) (P := P) hij θ
      rw [hsum]
      rw [hmix] at hm ⊢
      field_simp
  -- Cauchy–Schwarz with weights `w p_i p_j / m`
  have hCS : (∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ) ^ 2 ≤
      (∑ θ, w θ * P i θ * P j θ / mix s P θ) *
        ((∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ) +
          ∑ l ∈ (Finset.univ.erase i).erase j,
            s l * ∑ θ, w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2) := by
    have key := weighted_cauchy_schwarz (Finset.univ : Finset Θ)
      (fun θ => w θ * P i θ * P j θ / mix s P θ) (fun _ => 1)
      (fun θ => mix s P θ / pairMix s P i j θ)
      fun θ _ => div_nonneg (hc θ) (mix_nonneg hs hP θ)
    simp only [mul_one, one_pow] at key
    have e1 : ∑ θ, w θ * P i θ * P j θ / mix s P θ * (mix s P θ / pairMix s P i j θ) =
        ∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ :=
      Finset.sum_congr rfl fun θ _ => hpt1 θ
    have e3 : ∑ θ, w θ * P i θ * P j θ / mix s P θ * (mix s P θ / pairMix s P i j θ) ^ 2 =
        (∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ) +
          ∑ l ∈ (Finset.univ.erase i).erase j,
            s l * ∑ θ, w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2 := by
      rw [Finset.sum_congr rfl fun θ _ => hpt3 θ, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
    rw [e1, e3] at key
    exact key
  have hA0 : 0 ≤ ∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ :=
    Finset.sum_nonneg fun θ _ => div_nonneg (hc θ) (pairMix_nonneg hs hP i j θ)
  have hB0 : 0 ≤ ∑ θ, w θ * P i θ * P j θ / mix s P θ :=
    Finset.sum_nonneg fun θ _ => div_nonneg (hc θ) (mix_nonneg hs hP θ)
  have hD0 : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase j,
      s l * ∑ θ, w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2 :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hs l).le (Finset.sum_nonneg fun θ _ =>
      div_nonneg (mul_nonneg (hc θ) (hP l θ)) (sq_nonneg _))
  rw [edgeOverlap_eq hs hP, twoSampleOverlap_eq hs hP]
  unfold intrusion
  generalize (∑ θ, w θ * P i θ * P j θ / pairMix s P i j θ) = A at hA0 hCS ⊢
  generalize (∑ θ, w θ * P i θ * P j θ / mix s P θ) = B at hB0 hCS ⊢
  generalize (∑ l ∈ (Finset.univ.erase i).erase j,
      s l * ∑ θ, w θ * P i θ * P j θ * P l θ / pairMix s P i j θ ^ 2) = D at hD0 hCS ⊢
  have hss : 0 ≤ s i * s j := mul_nonneg (hs i).le (hs j).le
  rcases eq_or_lt_of_le hA0 with h0 | hApos
  · rw [← h0, mul_zero, zero_div]
    exact mul_nonneg hss hB0
  · have hA' : A ≠ 0 := hApos.ne'
    have hAD : 0 < A + D := by linarith
    have h1 : 1 + D / A = (A + D) / A := by field_simp
    rw [h1, div_div_eq_mul_div, div_le_iff₀ hAD]
    nlinarith [mul_le_mul_of_nonneg_left hCS hss]

end

end BridgeBounds

end
