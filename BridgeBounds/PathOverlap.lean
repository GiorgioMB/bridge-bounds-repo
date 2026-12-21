/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.EdgeOverlap
public import BridgeBounds.OverlapPointwise
public import BridgeBounds.Path

/-!
# Corollary 15(c): the two-sample overlap and the resistance of an annealing path

`EdgeOverlap` proves `(s_i + s_j) H⁽²⁾_ij / (1 + ι_ij) ≤ H_ij ≤ (s_i + s_j) H⁽²⁾_ij`. This file
proves the rest of Corollary 15(c) on a finite state space:

* `overlapI2_eq`: with equal fractions, `I⁽²⁾_ij = 4 H⁽²⁾_ij`, where
  `I⁽²⁾_ij = E_ν[2 p_i p_j / (p_i + p_j)]` (`overlapI2`);
* `bhattacharyya_sq_le_overlapI2` and `overlapI2_le_bhattacharyya`: `BC_ij² ≤ I⁽²⁾_ij ≤ BC_ij`;
* `path_resistance_two_sided`: for the path `0, 1, …, n` (the paper's `1, …, K`, `K = n + 1`)
  with equal fractions,
  `2K / (1 + Ω / R_path) ∑ 1 / I⁽²⁾_{i,i+1} ≤ R_{1K} ≤ 2 (1 + ῑ) K ∑ 1 / I⁽²⁾_{i,i+1}`
  for any `ῑ` that bounds the intrusions of the edges of the path (the paper takes their maximum).

The last sentence of Corollary 15(c), on the number of draws, combines this bound with the
probabilistic Corollary 15(a) and is not formalized.
-/

@[expose] public section

namespace BridgeBounds

open Finset

section Pair

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]
variable {w : Θ → ℝ} {s : ι → ℝ} {P : ι → Θ → ℝ}

/-- `I⁽²⁾_ij = E_ν[2 p_i p_j / (p_i + p_j)]`, the normalized two-sample overlap with equal
fractions (`overlapI2_eq`). -/
noncomputable def overlapI2 (w : Θ → ℝ) (P : ι → Θ → ℝ) (i j : ι) : ℝ :=
  ∑ θ, w θ * (2 * (P i θ * P j θ / (P i θ + P j θ)))

/-- The Bhattacharyya coefficient `BC_ij = E_ν[(p_i p_j)^{1/2}]`. -/
noncomputable def bhattacharyya (w : Θ → ℝ) (P : ι → Θ → ℝ) (i j : ι) : ℝ :=
  ∑ θ, w θ * Real.sqrt (P i θ * P j θ)

omit [Fintype ι] [DecidableEq ι] in
/-- With equal fractions, `I⁽²⁾_ij = 4 H⁽²⁾_ij`. -/
theorem overlapI2_eq {i j : ι} (hsij : s i = s j) (hs : 0 < s i) :
    overlapI2 w P i j = 4 * twoSampleOverlap w s P i j := by
  have hne : s i ≠ 0 := hs.ne'
  have hhalf : s i / (s i + s j) = 1 / 2 := by rw [← hsij]; field_simp; ring
  have hhalf' : s j / (s i + s j) = 1 / 2 := by rw [← hsij]; field_simp; ring
  unfold overlapI2 twoSampleOverlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [hhalf, hhalf']
  by_cases h : P i θ + P j θ = 0
  · have h' : 1 / 2 * P i θ + 1 / 2 * P j θ = 0 := by linarith
    rw [h, h']
    simp
  · have h' : 1 / 2 * P i θ + 1 / 2 * P j θ ≠ 0 := fun h0 => h (by linarith)
    field_simp
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- `I⁽²⁾_ij ≤ BC_ij`. -/
theorem overlapI2_le_bhattacharyya (hw : ∀ θ, 0 ≤ w θ) (hP : ∀ k θ, 0 ≤ P k θ) (i j : ι) :
    overlapI2 w P i j ≤ bhattacharyya w P i j :=
  Finset.sum_le_sum fun θ _ =>
    mul_le_mul_of_nonneg_left (two_harmonic_le_sqrt (hP i θ) (hP j θ)) (hw θ)

omit [Fintype ι] [DecidableEq ι] in
/-- `BC_ij² ≤ I⁽²⁾_ij`, by the Cauchy–Schwarz inequality
`(E[(p_i p_j)^{1/2}])² ≤ E[2 p_i p_j / (p_i + p_j)] E[(p_i + p_j) / 2]`. -/
theorem bhattacharyya_sq_le_overlapI2 (hw : ∀ θ, 0 ≤ w θ) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (i j : ι) :
    bhattacharyya w P i j ^ 2 ≤ overlapI2 w P i j := by
  have hx0 : ∀ θ, 0 ≤ 2 * (P i θ * P j θ / (P i θ + P j θ)) := fun θ =>
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (hP i θ) (hP j θ))
      (add_nonneg (hP i θ) (hP j θ)))
  have hy0 : ∀ θ, 0 ≤ (P i θ + P j θ) / 2 := fun θ =>
    div_nonneg (add_nonneg (hP i θ) (hP j θ)) (by norm_num)
  have hpt : ∀ θ, Real.sqrt (P i θ * P j θ) =
      Real.sqrt (2 * (P i θ * P j θ / (P i θ + P j θ))) * Real.sqrt ((P i θ + P j θ) / 2) := by
    intro θ
    have ha := hP i θ
    have hb := hP j θ
    rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
    · have ha0 : P i θ = 0 := by linarith
      have hb0 : P j θ = 0 := by linarith
      simp [ha0, hb0]
    · have hne : P i θ + P j θ ≠ 0 := h.ne'
      rw [← Real.sqrt_mul (hx0 θ)]
      congr 1
      field_simp
  have hcs := weighted_cauchy_schwarz Finset.univ w
    (fun θ => Real.sqrt (2 * (P i θ * P j θ / (P i θ + P j θ))))
    (fun θ => Real.sqrt ((P i θ + P j θ) / 2)) (fun θ _ => hw θ)
  beta_reduce at hcs
  have h1 : ∑ θ, w θ * Real.sqrt (2 * (P i θ * P j θ / (P i θ + P j θ))) ^ 2 =
      overlapI2 w P i j := by
    unfold overlapI2
    exact Finset.sum_congr rfl fun θ _ => by rw [Real.sq_sqrt (hx0 θ)]
  have h2 : ∑ θ, w θ * Real.sqrt ((P i θ + P j θ) / 2) ^ 2 = 1 := by
    have e : ∀ θ, w θ * Real.sqrt ((P i θ + P j θ) / 2) ^ 2 =
        (w θ * P i θ + w θ * P j θ) / 2 := fun θ => by
      rw [Real.sq_sqrt (hy0 θ)]; ring
    rw [Finset.sum_congr rfl fun θ _ => e θ, ← Finset.sum_div, Finset.sum_add_distrib, hnorm i,
      hnorm j]
    norm_num
  have h3 : bhattacharyya w P i j = ∑ θ, w θ *
      Real.sqrt (2 * (P i θ * P j θ / (P i θ + P j θ))) * Real.sqrt ((P i θ + P j θ) / 2) := by
    unfold bhattacharyya
    exact Finset.sum_congr rfl fun θ _ => by rw [hpt θ]; ring
  rw [h3]
  calc _ ≤ (∑ θ, w θ * Real.sqrt (2 * (P i θ * P j θ / (P i θ + P j θ))) ^ 2) *
        ∑ θ, w θ * Real.sqrt ((P i θ + P j θ) / 2) ^ 2 := hcs
    _ = overlapI2 w P i j := by rw [h1, h2, mul_one]

/-- The intrusion `ι_ij` is non-negative. -/
lemma intrusion_nonneg (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (i j : ι) : 0 ≤ intrusion w s P i j := by
  unfold intrusion
  refine div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (hs l).le
    (Finset.sum_nonneg fun θ _ => ?_)) (Finset.sum_nonneg fun θ _ => ?_)
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw θ) (hP i θ)) (hP j θ)) (hP l θ))
      (sq_nonneg _)
  · exact div_nonneg (mul_nonneg (mul_nonneg (hw θ) (hP i θ)) (hP j θ))
      (pairMix_nonneg hs hP i j θ)

end Pair

section PathK

variable {Θ : Type*} [Fintype Θ] {n : ℕ}
variable {w : Θ → ℝ} {P : Fin (n + 1) → Θ → ℝ} {s : Fin (n + 1) → ℝ}

/-- Corollary 15(c), the two-sided bound for an annealing path. For the path `0, 1, …, n` with
equal fractions `1/K`, `K = n + 1`, positive two-sample overlaps along the path, and `ῑ` a bound
on the intrusions of its edges,
`2K / (1 + Ω / R_path) ∑ 1 / I⁽²⁾_{i,i+1} ≤ R_{1K} ≤ 2 (1 + ῑ) K ∑ 1 / I⁽²⁾_{i,i+1}`,
where `R_{1K} = φ 0 - φ (last n)` for a potential `φ` of the unit current from `0` to `n`,
`R_path = ∑ 1 / H_{i,i+1}` and `Ω = pathOmega`. -/
theorem path_resistance_two_sided (hn : 0 < n) (hw : ∀ θ, 0 ≤ w θ) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (hs : ∀ k, s k = 1 / (n + 1))
    {φ : Fin (n + 1) → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent 0 (Fin.last n) j)
    (hI : ∀ i : Fin n, 0 < overlapI2 w P i.castSucc i.succ)
    {ιbar : ℝ} (hι : ∀ i : Fin n, intrusion w s P i.castSucc i.succ ≤ ιbar) :
    2 * (n + 1) / (1 + pathOmega s (overlapMat w s P) /
        ∑ i : Fin n, 1 / pathEdge s (overlapMat w s P) i) *
        ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ ≤ φ 0 - φ (Fin.last n) ∧
      φ 0 - φ (Fin.last n) ≤
        2 * (1 + ιbar) * (n + 1) * ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ := by
  have hK : (0 : ℝ) < n + 1 := by positivity
  have hK' : (n : ℝ) + 1 ≠ 0 := hK.ne'
  have hs' : ∀ k, 0 < s k := fun k => by rw [hs k]; positivity
  have hrow := overlapMat_row_sum (w := w) hs' hP hnorm
  have hrev := overlapMat_reversible (w := w) hs' hP
  have hC : ∀ a b, 0 ≤ s a * overlapMat w s P a b := fun a b =>
    mul_nonneg (hs' a).le (overlapMat_nonneg hw hs' hP a b)
  have hιbar : 0 ≤ ιbar :=
    le_trans (intrusion_nonneg hw hs' hP (⟨0, hn⟩ : Fin n).castSucc (⟨0, hn⟩ : Fin n).succ)
      (hι ⟨0, hn⟩)
  -- each edge: `I⁽²⁾ / (2K(1 + ῑ)) ≤ H_{i,i+1} ≤ I⁽²⁾ / (2K)`
  have hedge : ∀ i : Fin n,
      overlapI2 w P i.castSucc i.succ / (2 * (n + 1) * (1 + ιbar)) ≤
        pathEdge s (overlapMat w s P) i ∧
      pathEdge s (overlapMat w s P) i ≤ overlapI2 w P i.castSucc i.succ / (2 * (n + 1)) := by
    intro i
    have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
    have hss : s i.castSucc = s i.succ := by rw [hs, hs]
    have hI2 := overlapI2_eq (w := w) (P := P) hss (hs' _)
    have hle := edgeOverlap_le hw hs' hP hne
    have hge := edgeOverlap_ge hw hs' hP hne
    have hι0 := intrusion_nonneg hw hs' hP i.castSucc i.succ
    have hsum : s i.castSucc + s i.succ = 2 / (n + 1) := by rw [hs, hs]; ring
    have e1 : (s i.castSucc + s i.succ) * twoSampleOverlap w s P i.castSucc i.succ =
        overlapI2 w P i.castSucc i.succ / (2 * (n + 1)) := by
      rw [hsum, hI2]
      field_simp
      ring
    rw [e1] at hle hge
    have hpe : pathEdge s (overlapMat w s P) i =
        s i.castSucc * overlapMat w s P i.castSucc i.succ := rfl
    rw [hpe]
    refine ⟨le_trans ?_ hge, hle⟩
    have hA : 0 ≤ overlapI2 w P i.castSucc i.succ / (2 * (n + 1)) :=
      div_nonneg (hI i).le (by positivity)
    rw [show overlapI2 w P i.castSucc i.succ / (2 * (n + 1) * (1 + ιbar)) =
      overlapI2 w P i.castSucc i.succ / (2 * (n + 1)) / (1 + ιbar) by rw [div_div]]
    exact div_le_div_of_nonneg_left hA (by linarith) (by linarith [hι i])
  have hpos : ∀ i : Fin n, 0 < pathEdge s (overlapMat w s P) i := fun i =>
    lt_of_lt_of_le (div_pos (hI i) (mul_pos (by positivity) (by linarith))) (hedge i).1
  -- `2K / I⁽²⁾ ≤ 1 / H ≤ 2 (1 + ῑ) K / I⁽²⁾`
  have hinv : ∀ i : Fin n,
      2 * (n + 1) / overlapI2 w P i.castSucc i.succ ≤ 1 / pathEdge s (overlapMat w s P) i ∧
      1 / pathEdge s (overlapMat w s P) i ≤
        2 * (1 + ιbar) * (n + 1) / overlapI2 w P i.castSucc i.succ := by
    intro i
    obtain ⟨h1, h2⟩ := hedge i
    have hlowpos : 0 < overlapI2 w P i.castSucc i.succ / (2 * (n + 1) * (1 + ιbar)) :=
      div_pos (hI i) (mul_pos (by positivity) (by linarith))
    constructor
    · have h := one_div_le_one_div_of_le (hpos i) h2
      rwa [one_div_div] at h
    · have h := one_div_le_one_div_of_le hlowpos h1
      rw [one_div_div] at h
      calc 1 / pathEdge s (overlapMat w s P) i
          ≤ 2 * (n + 1) * (1 + ιbar) / overlapI2 w P i.castSucc i.succ := h
        _ = 2 * (1 + ιbar) * (n + 1) / overlapI2 w P i.castSucc i.succ := by ring
  have hRlow : 2 * (n + 1) * ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ ≤
      ∑ i : Fin n, 1 / pathEdge s (overlapMat w s P) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [mul_one_div]; exact (hinv i).1
  have hRup : ∑ i : Fin n, 1 / pathEdge s (overlapMat w s P) i ≤
      2 * (1 + ιbar) * (n + 1) * ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [mul_one_div]; exact (hinv i).2
  have hS0 : 0 < ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ :=
    Finset.sum_pos (fun i _ => one_div_pos.2 (hI i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hΩ : 0 ≤ pathOmega s (overlapMat w s P) := by
    unfold pathOmega
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · exact mul_nonneg (hC a b) (sq_nonneg _)
    · exact le_refl 0
  -- the lower bound of Corollary 15(b)
  have hlow := path_lower_bound hrow hrev hC hφ hpos
  -- the upper bound of Corollary 15(b), along the path `j i = min i n`
  have hup : φ 0 - φ (Fin.last n) ≤ ∑ i : Fin n, 1 / pathEdge s (overlapMat w s P) i := by
    have hjn : ∀ (i : ℕ) (hi : i < n),
        (⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩ : Fin (n + 1)) =
          (⟨i, hi⟩ : Fin n).castSucc :=
      fun i hi => Fin.ext (by simp [min_eq_left hi.le])
    have hjn1 : ∀ (i : ℕ) (hi : i < n),
        (⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right (i + 1) n)⟩ : Fin (n + 1)) =
          (⟨i, hi⟩ : Fin n).succ :=
      fun i hi => Fin.ext (by simp [min_eq_left (Nat.succ_le_of_lt hi)])
    have h := series_bound hrow hrev hC hφ
      (fun i => (⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩ : Fin (n + 1))) n
      (Fin.ext (by simp)) (Fin.ext (by simp))
      (fun a ha b hb hab => by
        have h' := congrArg Fin.val hab
        simp only [min_eq_left ha, min_eq_left hb] at h'
        exact h')
      (fun i hi => by
        beta_reduce
        rw [hjn i hi, hjn1 i hi]
        exact hpos ⟨i, hi⟩)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      beta_reduce
      rw [hjn i i.isLt, hjn1 i i.isLt] <;> rfl
  generalize ∑ i : Fin n, 1 / pathEdge s (overlapMat w s P) i = R at hlow hRlow hRup hup ⊢
  generalize ∑ i : Fin n, 1 / overlapI2 w P i.castSucc i.succ = S at hRlow hRup hS0 ⊢
  generalize pathOmega s (overlapMat w s P) = Ω at hlow hΩ ⊢
  have hR0 : 0 < R := lt_of_lt_of_le (mul_pos (by positivity) hS0) hRlow
  have hRne : R ≠ 0 := hR0.ne'
  have hRΩ : R + Ω ≠ 0 := by linarith
  have hden : 0 < 1 + Ω / R := by have := div_nonneg hΩ hR0.le; linarith
  have e1 : 2 * (n + 1) / (1 + Ω / R) * S = 2 * (n + 1) * S / (1 + Ω / R) := by ring
  have e2 : R ^ 2 / (R + Ω) = R / (1 + Ω / R) := by
    rw [show 1 + Ω / R = (R + Ω) / R by rw [add_div, div_self hRne], div_div_eq_mul_div]
    ring
  refine ⟨?_, hup.trans hRup⟩
  rw [e1]
  calc 2 * (n + 1) * S / (1 + Ω / R) ≤ R / (1 + Ω / R) :=
        div_le_div_of_nonneg_right hRlow hden.le
    _ = R ^ 2 / (R + Ω) := e2.symm
    _ ≤ φ 0 - φ (Fin.last n) := hlow

end PathK

end BridgeBounds
