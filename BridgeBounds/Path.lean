/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Energy

/-!
# The lower bound of Corollary 15(b) for the path `1, 2, …, K`

The vertices are `Fin (n + 1)`, so `K = n + 1` and the paper's vertex `j` is vertex `j - 1`
here. The path edges are `(i, i + 1)` for `i : Fin n`, with edge overlaps
`pathEdge s O i = H_{i,i+1} = s_i 𝒪_{i,i+1}`.

* `rpathFn s O j = ∑_{i < j} 1 / H_{i,i+1}` is the paper's `R_path(j + 1)`, the resistance of the
  first `j` path edges, and `rpathFn s O (Fin.last n) = R_path` (`rpathFn_last`);
* `pathOmega s O = ∑_{b > a + 1} H_ab {R_path(b) - R_path(a)}²` is `Ω`;
* `energy_rpathFn`: the energy of `rpathFn` is `R_path + Ω`;
* `path_lower_bound`: `R_1K ≥ R_path² / (R_path + Ω)`, by Dirichlet's principle.
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

/-- Dirichlet's principle as a lower bound, also when `ℰ(ψ, ψ) = 0`. -/
theorem resistance_ge_of_test' {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}
    {O : ι → ι → ℝ} (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hC : ∀ a b, 0 ≤ s a * O a b) {k l : ι} {φ : ι → ℝ}
    (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (ψ : ι → ℝ) :
    (ψ k - ψ l) ^ 2 / energy s O ψ ψ ≤ φ k - φ l := by
  rcases eq_or_lt_of_le (energy_self_nonneg hC ψ) with h | h
  · rw [← h, div_zero, resistance_eq_energy hrow hrev hφ]
    exact energy_self_nonneg hC φ
  · exact resistance_ge_of_test hrow hrev hC hφ ψ h

variable {n : ℕ} {s : Fin (n + 1) → ℝ} {O : Fin (n + 1) → Fin (n + 1) → ℝ}

/-- The edge overlap `H_{i,i+1} = s_i 𝒪_{i,i+1}` of the `i`-th path edge. -/
def pathEdge (s : Fin (n + 1) → ℝ) (O : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  s i.castSucc * O i.castSucc i.succ

/-- `1 / H_{k,k+1}` for `k < n`, and `0` otherwise. -/
def rpathStep (s : Fin (n + 1) → ℝ) (O : Fin (n + 1) → Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then 1 / pathEdge s O ⟨k, hk⟩ else 0

/-- `R_path(j + 1) = ∑_{i < j} 1 / H_{i,i+1}`, the resistance of the first `j` path edges. -/
def rpathFn (s : Fin (n + 1) → ℝ) (O : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ k ∈ Finset.range (j : ℕ), rpathStep s O k

/-- `Ω = ∑_{b > a + 1} H_ab {R_path(b) - R_path(a)}²`. -/
def pathOmega (s : Fin (n + 1) → ℝ) (O : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    if (a : ℕ) + 1 < (b : ℕ) then s a * O a b * (rpathFn s O b - rpathFn s O a) ^ 2 else 0

lemma rpathFn_zero : rpathFn s O 0 = 0 := by
  simp [rpathFn]

lemma rpathFn_last : rpathFn s O (Fin.last n) = ∑ i : Fin n, 1 / pathEdge s O i := by
  unfold rpathFn
  rw [Fin.val_last, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rpathStep, i.isLt]

lemma rpathFn_succ (i : Fin n) :
    rpathFn s O i.succ = rpathFn s O i.castSucc + 1 / pathEdge s O i := by
  simp [rpathFn, Finset.sum_range_succ, rpathStep, i.isLt]

/-- The sum over ordered pairs `(a, a + 1)` is the sum over the path edges. -/
lemma sum_adjacent (G : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if (b : ℕ) = (a : ℕ) + 1 then G a b else 0) =
      ∑ i : Fin n, G i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ b : Fin (n + 1),
      (if (b : ℕ) = (Fin.last n : ℕ) + 1 then G (Fin.last n) b else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb := b.isLt
    have hne : (b : ℕ) ≠ (Fin.last n : ℕ) + 1 := by rw [Fin.val_last]; omega
    rw [ite_eq_right hne]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := by rw [Fin.val_succ, Fin.val_castSucc]
  rw [Finset.sum_eq_single i.succ]
  · rw [ite_eq_left hc]
  · intro b _ hb
    have hne : (b : ℕ) ≠ (i.castSucc : ℕ) + 1 := by
      intro h
      apply hb
      apply Fin.ext
      rw [Fin.val_castSucc] at h
      rw [Fin.val_succ]
      exact h
    rw [ite_eq_right hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The energy of the path potential is `R_path + Ω`. -/
theorem energy_rpathFn (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hpos : ∀ i : Fin n, 0 < pathEdge s O i) :
    energy s O (rpathFn s O) (rpathFn s O) = ∑ i : Fin n, 1 / pathEdge s O i + pathOmega s O := by
  set ψ := rpathFn s O with hψ
  set F : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b => s a * O a b * (ψ a - ψ b) ^ 2 with hF
  have hFsymm : ∀ a b, F a b = F b a := by
    intro a b
    simp only [hF]
    rw [hrev a b]
    ring
  have hE : energy s O ψ ψ = 1 / 2 * ∑ a, ∑ b, F a b := by
    unfold energy
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hF]
    ring
  -- every ordered pair is non-adjacent in one of two orders, adjacent in one of two orders,
  -- or diagonal, where `F` vanishes
  have hdecomp : ∀ a b : Fin (n + 1), F a b = (if (a : ℕ) + 1 < (b : ℕ) then F a b else 0) +
      (if (b : ℕ) + 1 < (a : ℕ) then F a b else 0) + (if (b : ℕ) = (a : ℕ) + 1 then F a b else 0) +
      (if (a : ℕ) = (b : ℕ) + 1 then F a b else 0) := by
    intro a b
    by_cases hab : (a : ℕ) = b
    · have hab' : a = b := Fin.ext hab
      rw [← hab']
      have h0 : F a a = 0 := by simp only [hF]; ring
      rw [h0]
      simp
    · split_ifs <;> first | omega | ring
  have hsplit : ∑ a, ∑ b, F a b =
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (a : ℕ) + 1 < (b : ℕ) then F a b else 0) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (b : ℕ) + 1 < (a : ℕ) then F a b else 0) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (b : ℕ) = (a : ℕ) + 1 then F a b else 0) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (a : ℕ) = (b : ℕ) + 1 then F a b else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact hdecomp a b
  have hS1 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      if (a : ℕ) + 1 < (b : ℕ) then F a b else 0) = pathOmega s O := by
    unfold pathOmega
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [hF, hψ]
      ring
    · rfl
  have hS2 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (b : ℕ) + 1 < (a : ℕ) then F a b else 0) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (a : ℕ) + 1 < (b : ℕ) then F a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hFsymm]
  have hS3 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (b : ℕ) = (a : ℕ) + 1 then F a b else 0) =
      ∑ i : Fin n, F i.castSucc i.succ :=
    sum_adjacent F
  have hS4 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), if (a : ℕ) = (b : ℕ) + 1 then F a b else 0) =
      ∑ i : Fin n, F i.castSucc i.succ := by
    rw [Finset.sum_comm, ← sum_adjacent F]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hFsymm]
  have hS3' : ∑ i : Fin n, F i.castSucc i.succ = ∑ i : Fin n, 1 / pathEdge s O i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : pathEdge s O i ≠ 0 := (hpos i).ne'
    have hstep : ψ i.succ = ψ i.castSucc + 1 / pathEdge s O i := rpathFn_succ i
    change pathEdge s O i * (ψ i.castSucc - ψ i.succ) ^ 2 = 1 / pathEdge s O i
    rw [hstep]
    field_simp
    ring
  rw [hE, hsplit, hS1, hS2, hS1, hS3, hS4, hS3']
  ring

/-- Corollary 15(b), lower bound: `R_1K ≥ R_path² / (R_path + Ω)` for the path `1, 2, …, K`. -/
theorem path_lower_bound (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hC : ∀ a b, 0 ≤ s a * O a b) {φ : Fin (n + 1) → ℝ}
    (hφ : ∀ j, lap s O φ j = unitCurrent 0 (Fin.last n) j)
    (hpos : ∀ i : Fin n, 0 < pathEdge s O i) :
    (∑ i : Fin n, 1 / pathEdge s O i) ^ 2 / (∑ i : Fin n, 1 / pathEdge s O i + pathOmega s O) ≤
      φ 0 - φ (Fin.last n) := by
  have h := resistance_ge_of_test' hrow hrev hC hφ (rpathFn s O)
  rw [energy_rpathFn hrev hpos, rpathFn_zero, rpathFn_last] at h
  calc (∑ i : Fin n, 1 / pathEdge s O i) ^ 2 / (∑ i : Fin n, 1 / pathEdge s O i + pathOmega s O)
      = (0 - ∑ i : Fin n, 1 / pathEdge s O i) ^ 2 /
          (∑ i : Fin n, 1 / pathEdge s O i + pathOmega s O) := by ring
    _ ≤ φ 0 - φ (Fin.last n) := h

end

end BridgeBounds

end
