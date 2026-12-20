/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib

/-!
# Commute times and effective resistance (Lemma 12(e))

A finite-state form at the level of the hitting-time equations. `s` are the sampling fractions
(`∑ s = 1`), `O` is the overlap matrix (row-stochastic and reversible with respect to `s`), and
`lap s O v = diag(s) (Id - O) v` is the overlap Laplacian. Connectivity of the overlap graph
enters as `hker`: the kernel of `lap s O` consists of constant vectors.

A vector `h` with `h l = 0` and `h j = 1 + ∑ᵢ O j i * h i` for `j ≠ l` is the vector of
expected hitting times of `l`; that identification (first-step analysis) is not formalized here.

* `commute_time`: if `lap s O φ = e_k - e_l`, then `φ k - φ l = h_l(k) + h_k(l)`, so the
  effective resistance `R_kl = φ k - φ l` is the commute time.
* `return_time`: `1 + ∑ᵢ O k i * h_k(i) = 1 / s k` (Kac's formula).
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The overlap Laplacian `diag(s) (Id - O)` applied to `v`, at coordinate `j`. -/
def lap (s : ι → ℝ) (O : ι → ι → ℝ) (v : ι → ℝ) (j : ι) : ℝ :=
  s j * (v j - ∑ i, O j i * v i)

/-- The unit current `e_k - e_l`. -/
def unitCurrent (k l : ι) (j : ι) : ℝ := (if j = k then 1 else 0) - (if j = l then 1 else 0)

variable {s : ι → ℝ} {O : ι → ι → ℝ}

omit [DecidableEq ι] in
lemma lap_sub (u v : ι → ℝ) (j : ι) : lap s O (u - v) j = lap s O u j - lap s O v j := by
  simp only [lap, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq ι] in
/-- The columns of the overlap Laplacian sum to zero. -/
lemma sum_lap (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (v : ι → ℝ) : ∑ j, lap s O v j = 0 := by
  have h1 : ∑ j, s j * ∑ i, O j i * v i = ∑ i, s i * v i := by
    calc ∑ j, s j * ∑ i, O j i * v i = ∑ j, ∑ i, s j * O j i * v i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i, ∑ j, s j * O j i * v i := Finset.sum_comm
      _ = ∑ i, ∑ j, s i * O i j * v i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hrev i j]
      _ = ∑ i, s i * v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hrow i, mul_one]
  simp only [lap, mul_sub, Finset.sum_sub_distrib, h1, sub_self]

/-- The Laplacian of a hitting-time vector of `l` is `s - e_l`. -/
lemma lap_hitting (hs : ∑ j, s j = 1) (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) {l : ι} {h : ι → ℝ}
    (heq : ∀ j, j ≠ l → h j = 1 + ∑ i, O j i * h i) (j : ι) :
    lap s O h j = s j - if j = l then 1 else 0 := by
  by_cases hjl : j = l
  · rw [hjl, ite_eq_left rfl]
    have hsum := sum_lap hrow hrev h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hsum
    have hrest : ∑ x ∈ Finset.univ.erase l, lap s O h x = ∑ x ∈ Finset.univ.erase l, s x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxl : x ≠ l := Finset.ne_of_mem_erase hx
      simp only [lap, heq x hxl]
      ring
    have hs' : ∑ x ∈ Finset.univ.erase l, s x = 1 - s l := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ l), hs]
    rw [hrest, hs'] at hsum
    linarith
  · simp only [lap, heq j hjl, ite_eq_right hjl]
    ring

/-- Lemma 12(e): the effective resistance is the commute time. -/
theorem commute_time (hs : ∑ j, s j = 1) (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hker : ∀ v : ι → ℝ, (∀ j, lap s O v j = 0) → ∀ i j, v i = v j)
    {k l : ι} (φ : ι → ℝ) (hφ : ∀ j, lap s O φ j = unitCurrent k l j)
    {hk hl : ι → ℝ} (hk0 : hk k = 0) (hl0 : hl l = 0)
    (hkeq : ∀ j, j ≠ k → hk j = 1 + ∑ i, O j i * hk i)
    (hleq : ∀ j, j ≠ l → hl j = 1 + ∑ i, O j i * hl i) :
    φ k - φ l = hl k + hk l := by
  have hzero : ∀ j, lap s O (hl - hk - φ) j = 0 := by
    intro j
    rw [lap_sub, lap_sub, lap_hitting hs hrow hrev hleq, lap_hitting hs hrow hrev hkeq, hφ]
    simp only [unitCurrent]
    ring
  have hconst := hker _ hzero k l
  simp only [Pi.sub_apply] at hconst
  rw [hk0, hl0] at hconst
  linarith

omit [DecidableEq ι] in
/-- Lemma 12(e): the mean return time to `k` is `1 / s k` (Kac's formula). -/
theorem return_time (hs : ∑ j, s j = 1) (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) {k : ι} (hsk : 0 < s k)
    {hk : ι → ℝ} (hk0 : hk k = 0) (hkeq : ∀ j, j ≠ k → hk j = 1 + ∑ i, O j i * hk i) :
    1 + ∑ i, O k i * hk i = 1 / s k := by
  classical
  have h := lap_hitting hs hrow hrev hkeq k
  unfold lap at h
  rw [hk0, ite_eq_left rfl] at h
  rw [eq_div_iff hsk.ne']
  linear_combination -h

/-- The effective resistance does not depend on the choice of potential. -/
theorem resistance_well_defined
    (hker : ∀ v : ι → ℝ, (∀ j, lap s O v j = 0) → ∀ i j, v i = v j)
    {k l : ι} {φ ψ : ι → ℝ} (hφ : ∀ j, lap s O φ j = unitCurrent k l j)
    (hψ : ∀ j, lap s O ψ j = unitCurrent k l j) :
    φ k - φ l = ψ k - ψ l := by
  have h := hker (φ - ψ) (fun j => by rw [lap_sub, hφ, hψ, sub_self]) k l
  simp only [Pi.sub_apply] at h
  linarith

/-! ## The unit current -/

omit [Fintype ι] in
lemma unitCurrent_sq {k l : ι} (hkl : k ≠ l) (j : ι) :
    unitCurrent k l j ^ 2 = (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  unfold unitCurrent
  by_cases hjk : j = k
  · simp [hjk, hkl]
  · by_cases hjl : j = l
    · simp [hjl, Ne.symm hkl]
    · simp [hjk, hjl]

omit [Fintype ι] in
lemma unitCurrent_left {k l : ι} (hkl : k ≠ l) : unitCurrent k l k = 1 := by
  simp [unitCurrent, hkl]

omit [Fintype ι] in
lemma unitCurrent_right {k l : ι} (hkl : k ≠ l) : unitCurrent k l l = -1 := by
  simp [unitCurrent, Ne.symm hkl]

omit [Fintype ι] in
lemma unitCurrent_swap (k l j : ι) : unitCurrent l k j = -unitCurrent k l j := by
  unfold unitCurrent
  ring

lemma sum_mul_unitCurrent (φ : ι → ℝ) (k l : ι) : ∑ j, φ j * unitCurrent k l j = φ k - φ l := by
  simp [unitCurrent, mul_sub, Finset.sum_sub_distrib]

lemma sum_unitCurrent_sq_div {k l : ι} (hkl : k ≠ l) :
    ∑ j, unitCurrent k l j ^ 2 / s j = 1 / s k + 1 / s l := by
  simp [unitCurrent_sq hkl, add_div, Finset.sum_add_distrib, ite_div]

omit [DecidableEq ι] in
lemma lap_neg (v : ι → ℝ) (j : ι) : lap s O (-v) j = -lap s O v j := by
  simp only [lap, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

end

end BridgeBounds

end
