/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Resistance

/-!
# The potential of a contrast on a finite space (Lemma 12(b),(c),(e))

`Θ` is finite, `w θ` is the base measure of `{θ}`, and `P k θ ≥ 0` is the density of `p_k`,
with `∑ θ, w θ * P k θ = 1`. The sampling fractions satisfy `s k > 0`.

* `mix s P θ = ∑ k, s k * P k θ` is the mixture `m`;
* `piStar s P k θ = s k * P k θ / mix s P θ` is the responsibility `π*_k`;
* `expect w P j F = ∑ θ, w θ * P j θ * F θ` is `E_{p_j} F`;
* `overlapMat w s P j l = expect w P j (piStar s P l)` is the overlap matrix `𝒪`;
* `potentialFn s P φ = ∑ᵢ φ i * piStar s P i` is `u_kl` when `φ` is the potential.

`overlapMat` is row-stochastic and reversible with respect to `s` (`overlapMat_row_sum`,
`overlapMat_reversible`), so the commute-time identity of `Resistance` holds for the overlap
matrix of the model (`commute_time_overlap`). For `φ` with `lap s overlapMat φ = e_k - e_l`:

* Lemma 12(b): `expect w P j u = φ j - (e_k - e_l)_j / s j` (`expect_potential_unit`);
* Lemma 12(c): `∑ⱼ s j * Var_{p_j}(u) = (φ k - φ l) - 1 / s k - 1 / s l`
  (`sum_variance_potential`). Since `φ k - φ l = R_kl` and `s j = N_j / N`, this is
  `∑ⱼ N_j Var_{p_j}(u_kl) = N (R_kl - s_k⁻¹ - s_l⁻¹)`.
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]

/-- The mixture `m = ∑ k, s k * p_k`. -/
def mix (s : ι → ℝ) (P : ι → Θ → ℝ) (θ : Θ) : ℝ := ∑ k, s k * P k θ

/-- The responsibility `π*_k = s k * p_k / m`. -/
def piStar (s : ι → ℝ) (P : ι → Θ → ℝ) (k : ι) (θ : Θ) : ℝ := s k * P k θ / mix s P θ

/-- The expectation `E_{p_j} F`. -/
def expect (w : Θ → ℝ) (P : ι → Θ → ℝ) (j : ι) (F : Θ → ℝ) : ℝ := ∑ θ, w θ * P j θ * F θ

/-- The overlap matrix `𝒪_jl = E_{p_j} π*_l`. -/
def overlapMat (w : Θ → ℝ) (s : ι → ℝ) (P : ι → Θ → ℝ) (j l : ι) : ℝ :=
  expect w P j (piStar s P l)

/-- `u = ∑ᵢ φ i * π*_i`. -/
def potentialFn (s : ι → ℝ) (P : ι → Θ → ℝ) (φ : ι → ℝ) (θ : Θ) : ℝ :=
  ∑ i, φ i * piStar s P i θ

variable {w : Θ → ℝ} {s : ι → ℝ} {P : ι → Θ → ℝ}

/-! ## Pointwise facts -/

omit [DecidableEq ι] [Fintype Θ] in
/-- `s_k p_k = m π*_k`, also where `m = 0`. -/
lemma mul_P_eq_mix_mul_piStar (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (k : ι) (θ : Θ) :
    s k * P k θ = mix s P θ * piStar s P k θ := by
  unfold piStar
  by_cases hm : mix s P θ = 0
  · have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ s i * P i θ :=
      fun i _ => mul_nonneg (hs i).le (hP i θ)
    have hsum : ∑ i, s i * P i θ = 0 := hm
    have hterm : s k * P k θ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum k (Finset.mem_univ k)
    rw [hterm, hm, zero_mul]
  · have hm' : mix s P θ ≠ 0 := hm
    field_simp

omit [DecidableEq ι] [Fintype Θ] in
lemma sum_piStar {θ : Θ} (hm : mix s P θ ≠ 0) : ∑ l, piStar s P l θ = 1 := by
  unfold piStar
  rw [← Finset.sum_div]
  exact div_self hm

omit [DecidableEq ι] [Fintype Θ] in
lemma P_mul_sum_piStar (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (j : ι) (θ : Θ) :
    P j θ * ∑ l, piStar s P l θ = P j θ := by
  by_cases hm : mix s P θ = 0
  · have h := mul_P_eq_mix_mul_piStar hs hP j θ
    rw [hm, zero_mul] at h
    have hPj : P j θ = 0 := (mul_eq_zero.mp h).resolve_left (hs j).ne'
    rw [hPj, zero_mul]
  · rw [sum_piStar hm, mul_one]

/-! ## The overlap matrix is row-stochastic and reversible -/

omit [DecidableEq ι] in
theorem overlapMat_row_sum (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (j : ι) : ∑ l, overlapMat w s P j l = 1 := by
  unfold overlapMat expect
  rw [Finset.sum_comm]
  calc ∑ θ, ∑ l, w θ * P j θ * piStar s P l θ
      = ∑ θ, w θ * (P j θ * ∑ l, piStar s P l θ) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ θ, w θ * P j θ := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [P_mul_sum_piStar hs hP j θ]
    _ = 1 := hnorm j

omit [DecidableEq ι] in
/-- `s_j 𝒪_jl = E_m (π*_j π*_l)`. -/
lemma s_mul_overlapMat (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (j l : ι) :
    s j * overlapMat w s P j l =
      ∑ θ, w θ * mix s P θ * piStar s P j θ * piStar s P l θ := by
  unfold overlapMat expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have h := mul_P_eq_mix_mul_piStar hs hP j θ
  calc s j * (w θ * P j θ * piStar s P l θ) = w θ * (s j * P j θ) * piStar s P l θ := by ring
    _ = w θ * (mix s P θ * piStar s P j θ) * piStar s P l θ := by rw [h]
    _ = w θ * mix s P θ * piStar s P j θ * piStar s P l θ := by ring

omit [DecidableEq ι] in
theorem overlapMat_reversible (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (i j : ι) :
    s i * overlapMat w s P i j = s j * overlapMat w s P j i := by
  rw [s_mul_overlapMat hs hP, s_mul_overlapMat hs hP]
  refine Finset.sum_congr rfl fun θ _ => ?_
  ring

/-- Lemma 12(e) for the overlap matrix of the model: the effective resistance is the commute
time of the overlap chain. -/
theorem commute_time_overlap (hs1 : ∑ j, s j = 1) (hs : ∀ k, 0 < s k)
    (hP : ∀ k θ, 0 ≤ P k θ) (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1)
    (hker : ∀ v : ι → ℝ, (∀ j, lap s (overlapMat w s P) v j = 0) → ∀ i j, v i = v j)
    {k l : ι} (φ : ι → ℝ) (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j)
    {hk hl : ι → ℝ} (hk0 : hk k = 0) (hl0 : hl l = 0)
    (hkeq : ∀ j, j ≠ k → hk j = 1 + ∑ i, overlapMat w s P j i * hk i)
    (hleq : ∀ j, j ≠ l → hl j = 1 + ∑ i, overlapMat w s P j i * hl i) :
    φ k - φ l = hl k + hk l :=
  commute_time hs1 (overlapMat_row_sum hs hP hnorm) (overlapMat_reversible hs hP) hker φ hφ
    hk0 hl0 hkeq hleq

/-! ## Expectations of the potential -/

omit [DecidableEq ι] in
lemma expect_potentialFn (j : ι) (φ : ι → ℝ) :
    expect w P j (potentialFn s P φ) = ∑ i, overlapMat w s P j i * φ i := by
  simp only [expect, potentialFn, overlapMat]
  calc ∑ θ, w θ * P j θ * ∑ i, φ i * piStar s P i θ
      = ∑ θ, ∑ i, w θ * P j θ * (φ i * piStar s P i θ) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ θ, w θ * P j θ * (φ i * piStar s P i θ) := Finset.sum_comm
    _ = ∑ i, (∑ θ, w θ * P j θ * piStar s P i θ) * φ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ _ => ?_
        ring

omit [DecidableEq ι] in
/-- Lemma 12(b), for any right-hand side `a` of the potential equation. -/
theorem expect_potential (hs : ∀ k, 0 < s k) {φ a : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = a j) (j : ι) :
    expect w P j (potentialFn s P φ) = φ j - a j / s j := by
  rw [expect_potentialFn]
  have h := hφ j
  unfold lap at h
  have hsj : s j ≠ 0 := (hs j).ne'
  have h2 : φ j - ∑ i, overlapMat w s P j i * φ i = a j / s j := by
    rw [eq_div_iff hsj, mul_comm]
    exact h
  linarith

/-- Lemma 12(b): `E_{p_j} u_kl = φ_j - a_j / s_j` with `a = e_k - e_l`. -/
theorem expect_potential_unit (hs : ∀ k, 0 < s k) {k l : ι} {φ : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) (j : ι) :
    expect w P j (potentialFn s P φ) = φ j - unitCurrent k l j / s j :=
  expect_potential hs hφ j

/-! ## The variance identity -/

omit [DecidableEq ι] in
lemma sum_s_mul_expect (F : Θ → ℝ) :
    ∑ j, s j * expect w P j F = ∑ θ, w θ * mix s P θ * F θ := by
  calc ∑ j, s j * expect w P j F = ∑ j, ∑ θ, s j * (w θ * P j θ * F θ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold expect
        rw [Finset.mul_sum]
    _ = ∑ θ, ∑ j, s j * (w θ * P j θ * F θ) := Finset.sum_comm
    _ = ∑ θ, w θ * mix s P θ * F θ := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        unfold mix
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

omit [DecidableEq ι] in
lemma weighted_sq_potential (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (φ : ι → ℝ) :
    ∑ θ, w θ * mix s P θ * potentialFn s P φ θ ^ 2 =
      ∑ i, φ i * (s i * ∑ i', overlapMat w s P i i' * φ i') := by
  calc ∑ θ, w θ * mix s P θ * potentialFn s P φ θ ^ 2
      = ∑ θ, ∑ i, ∑ i', φ i * φ i' *
          (w θ * mix s P θ * piStar s P i θ * piStar s P i' θ) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        unfold potentialFn
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        ring
    _ = ∑ i, ∑ θ, ∑ i', φ i * φ i' *
          (w θ * mix s P θ * piStar s P i θ * piStar s P i' θ) := Finset.sum_comm
    _ = ∑ i, ∑ i', ∑ θ, φ i * φ i' *
          (w θ * mix s P θ * piStar s P i θ * piStar s P i' θ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_comm
    _ = ∑ i, ∑ i', φ i * φ i' * (s i * overlapMat w s P i i') := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [← Finset.mul_sum, s_mul_overlapMat hs hP]
    _ = ∑ i, φ i * (s i * ∑ i', overlapMat w s P i i' * φ i') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        ring

omit [DecidableEq ι] in
/-- Lemma 12(c), for any right-hand side `a`:
`∑ⱼ s j * Var_{p_j}(u) = ∑ⱼ φ j * a j - ∑ⱼ a j ^ 2 / s j`. -/
theorem sum_variance_general (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) {φ a : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = a j) :
    ∑ j, s j * (expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
        expect w P j (potentialFn s P φ) ^ 2) =
      ∑ j, φ j * a j - ∑ j, a j ^ 2 / s j := by
  have hE : ∀ j, expect w P j (potentialFn s P φ) = φ j - a j / s j :=
    fun j => expect_potential hs hφ j
  have hrow : ∀ i, s i * ∑ i', overlapMat w s P i i' * φ i' = s i * φ i - a i := by
    intro i
    have h := hφ i
    unfold lap at h
    rw [mul_sub] at h
    linarith
  have h2 : ∑ j, s j * expect w P j (fun θ => potentialFn s P φ θ ^ 2) =
      ∑ i, (s i * φ i ^ 2 - φ i * a i) := by
    calc ∑ j, s j * expect w P j (fun θ => potentialFn s P φ θ ^ 2)
        = ∑ θ, w θ * mix s P θ * potentialFn s P φ θ ^ 2 := sum_s_mul_expect _
      _ = ∑ i, φ i * (s i * ∑ i', overlapMat w s P i i' * φ i') := weighted_sq_potential hs hP φ
      _ = ∑ i, (s i * φ i ^ 2 - φ i * a i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrow i]
          ring
  have h1 : ∑ j, s j * expect w P j (potentialFn s P φ) ^ 2 =
      ∑ j, (s j * φ j ^ 2 - 2 * (φ j * a j) + a j ^ 2 / s j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hE j]
    have hsj : s j ≠ 0 := (hs j).ne'
    field_simp
    ring
  calc ∑ j, s j * (expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
          expect w P j (potentialFn s P φ) ^ 2)
      = ∑ j, s j * expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
          ∑ j, s j * expect w P j (potentialFn s P φ) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, (s i * φ i ^ 2 - φ i * a i) -
          ∑ j, (s j * φ j ^ 2 - 2 * (φ j * a j) + a j ^ 2 / s j) := by
        rw [h2, h1]
    _ = ∑ j, φ j * a j - ∑ j, a j ^ 2 / s j := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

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

lemma sum_mul_unitCurrent (φ : ι → ℝ) (k l : ι) : ∑ j, φ j * unitCurrent k l j = φ k - φ l := by
  simp [unitCurrent, mul_sub, Finset.sum_sub_distrib]

lemma sum_unitCurrent_sq_div {k l : ι} (hkl : k ≠ l) (s : ι → ℝ) :
    ∑ j, unitCurrent k l j ^ 2 / s j = 1 / s k + 1 / s l := by
  simp [unitCurrent_sq hkl, add_div, Finset.sum_add_distrib, ite_div]

/-- Lemma 12(c): `∑ⱼ s j * Var_{p_j}(u_kl) = R_kl - 1 / s k - 1 / s l`, with `R_kl = φ k - φ l`. -/
theorem sum_variance_potential (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    {k l : ι} (hkl : k ≠ l) {φ : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    ∑ j, s j * (expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
        expect w P j (potentialFn s P φ) ^ 2) = (φ k - φ l) - 1 / s k - 1 / s l := by
  rw [sum_variance_general hs hP hφ, sum_mul_unitCurrent, sum_unitCurrent_sq_div hkl]
  ring

end

end BridgeBounds

end
