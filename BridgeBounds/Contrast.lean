/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Potential
public import BridgeBounds.Energy

/-!
# The potential of a contrast in the overlap model (Lemma 12(a),(c),(d))

The model of `Potential` on a finite space, with `w ≥ 0`, together with the network results of
`Energy`:

* Lemma 12(a): `φ_l ≤ φ_j ≤ φ_k`, and `u_kl` takes values in `[φ_l, φ_k]`, an interval of
  length `R_kl = φ_k - φ_l`, wherever the mixture is positive (`potential_bounds`);
* Lemma 12(c), remaining claims: `∑ⱼ s_j Var_{p_j}(u_kl) = β_kl R_kl`
  (`sum_variance_eq_beta_mul`), `E_{p_k} u_kl - E_{p_l} u_kl = β_kl R_kl`
  (`expect_diff_eq_beta_mul`, from the form `R_kl - s_k⁻¹ - s_l⁻¹` of `expect_diff_potential`),
  `R_kl ≥ s_k⁻¹ + s_l⁻¹` (`resistance_ge_inv_add_inv`) and `β_kl ∈ [0, 1)`
  (`betaContrast_nonneg`, `betaContrast_lt_one`);
* Lemma 12(d): for `K = 2`, `R_12 = 1 / H` (`resistance_two`), `β_12 = β`
  (`betaContrast_two`), and hence `σ_12² = σ_N²` and `n_ov,12 = n_ov` (`sigma_neff_two`), where
  `H = ∑_θ w (s₁ p₁)(s₂ p₂) / m` is the overlap of Definition 2 (`overlap_two`).

`R_kl = φ_k - φ_l` does not depend on the choice of `φ` (`resistance_well_defined`).
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

/-- `β_kl = 1 - (s_k⁻¹ + s_l⁻¹) / R` of Definition 11. -/
def betaContrast {ι : Type*} (s : ι → ℝ) (k l : ι) (R : ℝ) : ℝ := 1 - (1 / s k + 1 / s l) / R

section Model

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]
variable {w : Θ → ℝ} {s : ι → ℝ} {P : ι → Θ → ℝ}

/-! ## Nonnegativity in the model -/

omit [DecidableEq ι] [Fintype Θ] in
lemma mix_nonneg (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (θ : Θ) : 0 ≤ mix s P θ :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hs k).le (hP k θ)

omit [DecidableEq ι] [Fintype Θ] in
lemma piStar_nonneg (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) (k : ι) (θ : Θ) :
    0 ≤ piStar s P k θ :=
  div_nonneg (mul_nonneg (hs k).le (hP k θ)) (mix_nonneg hs hP θ)

omit [DecidableEq ι] in
lemma overlapMat_nonneg (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (j l : ι) : 0 ≤ overlapMat w s P j l :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (mul_nonneg (hw θ) (hP j θ)) (piStar_nonneg hs hP l θ)

omit [Fintype ι] [DecidableEq ι] in
lemma variance_eq_sum (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (j : ι) (F : Θ → ℝ) :
    expect w P j (fun θ => F θ ^ 2) - expect w P j F ^ 2 =
      ∑ θ, w θ * P j θ * (F θ - expect w P j F) ^ 2 := by
  have e : ∀ μ : ℝ, ∑ θ, w θ * P j θ * (F θ - μ) ^ 2 =
      expect w P j (fun θ => F θ ^ 2) - 2 * μ * expect w P j F + μ ^ 2 * ∑ θ, w θ * P j θ := by
    intro μ
    simp only [expect]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    ring
  rw [e, hnorm j]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma variance_nonneg (hw : ∀ θ, 0 ≤ w θ) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (j : ι) (F : Θ → ℝ) :
    0 ≤ expect w P j (fun θ => F θ ^ 2) - expect w P j F ^ 2 := by
  rw [variance_eq_sum hnorm]
  exact Finset.sum_nonneg fun θ _ => mul_nonneg (mul_nonneg (hw θ) (hP j θ)) (sq_nonneg _)

/-! ## Lemma 12(a) -/

/-- Lemma 12(a): `φ_l ≤ φ_j ≤ φ_k`, and `φ_l ≤ u_kl ≤ φ_k` wherever the mixture is positive. -/
theorem potential_bounds (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1)
    (hker : ∀ v : ι → ℝ, (∀ j, lap s (overlapMat w s P) v j = 0) → ∀ i j, v i = v j)
    {k l : ι} {φ : ι → ℝ} (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    (∀ j, φ l ≤ φ j ∧ φ j ≤ φ k) ∧
      ∀ θ, mix s P θ ≠ 0 → φ l ≤ potentialFn s P φ θ ∧ potentialFn s P φ θ ≤ φ k := by
  have hrow : ∀ j, ∑ i, overlapMat w s P j i = 1 := overlapMat_row_sum hs hP hnorm
  have hrev : ∀ i j, s i * overlapMat w s P i j = s j * overlapMat w s P j i :=
    overlapMat_reversible hs hP
  have hC : ∀ a b, 0 ≤ s a * overlapMat w s P a b := fun a b =>
    mul_nonneg (hs a).le (overlapMat_nonneg hw hs hP a b)
  have hφk : ∀ j, φ j ≤ φ k := potential_le_source hrow hrev hC hker hφ
  have hφl : ∀ j, φ l ≤ φ j := sink_le_potential hrow hrev hC hker hφ
  refine ⟨fun j => ⟨hφl j, hφk j⟩, fun θ hm => ?_⟩
  have hsum : ∑ i, piStar s P i θ = 1 := sum_piStar hm
  have hπ : ∀ i, 0 ≤ piStar s P i θ := fun i => piStar_nonneg hs hP i θ
  constructor
  · calc φ l = ∑ i, φ l * piStar s P i θ := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ ∑ i, φ i * piStar s P i θ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hφl i) (hπ i)
  · calc ∑ i, φ i * piStar s P i θ ≤ ∑ i, φ k * piStar s P i θ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hφk i) (hπ i)
      _ = φ k := by rw [← Finset.mul_sum, hsum, mul_one]

/-! ## Lemma 12(c), remaining claims -/

/-- Lemma 12(c): `E_{p_k} u_kl - E_{p_l} u_kl = R_kl - s_k⁻¹ - s_l⁻¹`. The form `β_kl R_kl` is
`expect_diff_eq_beta_mul`. -/
theorem expect_diff_potential (hs : ∀ k, 0 < s k) {k l : ι} (hkl : k ≠ l)
    {φ : ι → ℝ} (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    expect w P k (potentialFn s P φ) - expect w P l (potentialFn s P φ) =
      (φ k - φ l) - 1 / s k - 1 / s l := by
  rw [expect_potential_unit hs hφ k, expect_potential_unit hs hφ l, unitCurrent_left hkl,
    unitCurrent_right hkl]
  ring

/-- Lemma 12(c): `R_kl ≥ s_k⁻¹ + s_l⁻¹`. -/
theorem resistance_ge_inv_add_inv (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k)
    (hP : ∀ k θ, 0 ≤ P k θ) (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {k l : ι} (hkl : k ≠ l)
    {φ : ι → ℝ} (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    1 / s k + 1 / s l ≤ φ k - φ l := by
  have h := sum_variance_potential hs hP hkl hφ
  have hnn : 0 ≤ ∑ j, s j * (expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
      expect w P j (potentialFn s P φ) ^ 2) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs j).le (variance_nonneg hw hP hnorm j _)
  linarith

/-- Lemma 12(c): `β_kl ≥ 0`. -/
theorem betaContrast_nonneg (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {k l : ι} (hkl : k ≠ l) {φ : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    0 ≤ betaContrast s k l (φ k - φ l) := by
  have hR := resistance_ge_inv_add_inv hw hs hP hnorm hkl hφ
  have hpos : 0 < 1 / s k + 1 / s l := add_pos (one_div_pos.mpr (hs k)) (one_div_pos.mpr (hs l))
  have hRpos : 0 < φ k - φ l := lt_of_lt_of_le hpos hR
  unfold betaContrast
  rw [sub_nonneg, div_le_iff₀ hRpos, one_mul]
  exact hR

/-- Lemma 12(c): `β_kl < 1`. -/
theorem betaContrast_lt_one (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {k l : ι} (hkl : k ≠ l) {φ : ι → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    betaContrast s k l (φ k - φ l) < 1 := by
  have hR := resistance_ge_inv_add_inv hw hs hP hnorm hkl hφ
  have hpos : 0 < 1 / s k + 1 / s l := add_pos (one_div_pos.mpr (hs k)) (one_div_pos.mpr (hs l))
  have hRpos : 0 < φ k - φ l := lt_of_lt_of_le hpos hR
  have hq : 0 < (1 / s k + 1 / s l) / (φ k - φ l) := div_pos hpos hRpos
  unfold betaContrast
  linarith

/-- Lemma 12(c): `∑ⱼ s_j Var_{p_j}(u_kl) = β_kl R_kl`; multiplying by `N` gives
`∑ⱼ N_j Var_{p_j}(u_kl) = N β_kl R_kl`. -/
theorem sum_variance_eq_beta_mul (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k)
    (hP : ∀ k θ, 0 ≤ P k θ) (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {k l : ι} (hkl : k ≠ l)
    {φ : ι → ℝ} (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    ∑ j, s j * (expect w P j (fun θ => potentialFn s P φ θ ^ 2) -
        expect w P j (potentialFn s P φ) ^ 2) = betaContrast s k l (φ k - φ l) * (φ k - φ l) := by
  rw [sum_variance_potential hs hP hkl hφ]
  have hpos : 0 < 1 / s k + 1 / s l := add_pos (one_div_pos.mpr (hs k)) (one_div_pos.mpr (hs l))
  have hRne : φ k - φ l ≠ 0 :=
    (lt_of_lt_of_le hpos (resistance_ge_inv_add_inv hw hs hP hnorm hkl hφ)).ne'
  have hsk : s k ≠ 0 := (hs k).ne'
  have hsl : s l ≠ 0 := (hs l).ne'
  unfold betaContrast
  field_simp
  ring

/-- Lemma 12(c): `E_{p_k} u_kl - E_{p_l} u_kl = β_kl R_kl`. -/
theorem expect_diff_eq_beta_mul (hw : ∀ θ, 0 ≤ w θ) (hs : ∀ k, 0 < s k)
    (hP : ∀ k θ, 0 ≤ P k θ) (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {k l : ι} (hkl : k ≠ l)
    {φ : ι → ℝ} (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent k l j) :
    expect w P k (potentialFn s P φ) - expect w P l (potentialFn s P φ) =
      betaContrast s k l (φ k - φ l) * (φ k - φ l) :=
  (expect_diff_potential hs hkl hφ).trans
    ((sum_variance_potential hs hP hkl hφ).symm.trans
      (sum_variance_eq_beta_mul hw hs hP hnorm hkl hφ))

end Model

/-! ## Lemma 12(d): two distributions -/

section Two

variable {Θ : Type*} [Fintype Θ] {w : Θ → ℝ} {s : Fin 2 → ℝ} {P : Fin 2 → Θ → ℝ}

/-- For `K = 2`, the edge overlap `H_12 = s₁ 𝒪_12` is the overlap `H` of Definition 2. -/
theorem overlap_two (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ) :
    s 0 * overlapMat w s P 0 1 = ∑ θ, w θ * (s 0 * P 0 θ) * (s 1 * P 1 θ) / mix s P θ := by
  rw [s_mul_overlapMat hs hP]
  refine Finset.sum_congr rfl fun θ _ => ?_
  unfold piStar
  rcases eq_or_ne (mix s P θ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- Lemma 12(d): for `K = 2`, `R_12 = 1 / H_12`. -/
theorem resistance_two (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) {φ : Fin 2 → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent 0 1 j)
    (hH : 0 < s 0 * overlapMat w s P 0 1) : φ 0 - φ 1 = 1 / (s 0 * overlapMat w s P 0 1) := by
  have h0 := hφ 0
  have hrow := overlapMat_row_sum hs hP hnorm 0
  rw [Fin.sum_univ_two] at hrow
  unfold lap at h0
  rw [Fin.sum_univ_two, unitCurrent_left (by decide : (0 : Fin 2) ≠ 1)] at h0
  have hO00 : overlapMat w s P 0 0 = 1 - overlapMat w s P 0 1 := by linarith
  rw [hO00] at h0
  rw [eq_div_iff hH.ne']
  linear_combination h0

/-- Lemma 12(d): for `K = 2`, `β_12 = 1 - H / (s₁ s₂) = β` of Definition 2. -/
theorem betaContrast_two (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (hs1 : s 0 + s 1 = 1) {φ : Fin 2 → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent 0 1 j)
    (hH : 0 < s 0 * overlapMat w s P 0 1) :
    betaContrast s 0 1 (φ 0 - φ 1) = 1 - s 0 * overlapMat w s P 0 1 / (s 0 * s 1) := by
  rw [resistance_two hs hP hnorm hφ hH]
  unfold betaContrast
  have hs1' : s 1 = 1 - s 0 := by linarith
  have h0 : s 0 ≠ 0 := (hs 0).ne'
  have h1 : 1 - s 0 ≠ 0 := by rw [← hs1']; exact (hs 1).ne'
  have hH' : s 0 * overlapMat w s P 0 1 ≠ 0 := hH.ne'
  have hO : overlapMat w s P 0 1 ≠ 0 := right_ne_zero_of_mul hH'
  rw [hs1']
  field_simp
  ring

/-- Lemma 12(d): for `K = 2`, `σ_12² = β_12 R_12 / N = β / (N H) = σ_N²` and
`n_ov,12 = N β_12 / R_12 = N H β = n_ov`, with `H = s₁ 𝒪_12` and `β = 1 - H / (s₁ s₂)`. -/
theorem sigma_neff_two (hs : ∀ k, 0 < s k) (hP : ∀ k θ, 0 ≤ P k θ)
    (hnorm : ∀ k, ∑ θ, w θ * P k θ = 1) (hs1 : s 0 + s 1 = 1) {φ : Fin 2 → ℝ}
    (hφ : ∀ j, lap s (overlapMat w s P) φ j = unitCurrent 0 1 j)
    (hH : 0 < s 0 * overlapMat w s P 0 1) (N : ℝ) (hN : N ≠ 0) :
    betaContrast s 0 1 (φ 0 - φ 1) * (φ 0 - φ 1) / N =
        (1 - s 0 * overlapMat w s P 0 1 / (s 0 * s 1)) / (N * (s 0 * overlapMat w s P 0 1)) ∧
      N * betaContrast s 0 1 (φ 0 - φ 1) / (φ 0 - φ 1) =
        N * (s 0 * overlapMat w s P 0 1) * (1 - s 0 * overlapMat w s P 0 1 / (s 0 * s 1)) := by
  have hβ := betaContrast_two hs hP hnorm hs1 hφ hH
  have hR := resistance_two hs hP hnorm hφ hH
  have hH' : s 0 * overlapMat w s P 0 1 ≠ 0 := hH.ne'
  have hO : overlapMat w s P 0 1 ≠ 0 := right_ne_zero_of_mul hH'
  have h0 : s 0 ≠ 0 := (hs 0).ne'
  have h1 : s 1 ≠ 0 := (hs 1).ne'
  rw [hβ, hR]
  constructor
  · field_simp
  · field_simp

end Two

end

end BridgeBounds

end
