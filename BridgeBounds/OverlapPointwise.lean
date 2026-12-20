/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import Mathlib

/-!
# Pointwise inequalities behind Lemma 3(b) and Corollary 15(c)

With `x = s₁ p(θ)` and `y = s₂ g(θ)`, the integrand of the overlap is
`s₁ s₂ p g / m = x y / (x + y)` and the integrand of the Bayes error is `min x y`.
Integrating `harmonic_le_min` and `min_le_two_harmonic` gives `ε_B / 2 ≤ H ≤ ε_B`
(Lemma 3(b)); the integration step is in `Overlap` (`overlap_le_bayesError`,
`bayesError_le_two_overlap`).

`div_mix_le_div_pair` is the pointwise form of `H_ij ≤ (s_i + s_j) H⁽²⁾_ij`, and
`two_harmonic_le_sqrt` the pointwise form of `I⁽²⁾_ij ≤ BC_ij` (Corollary 15(c)).
-/

@[expose] public section

namespace BridgeBounds

/-- `x y / (x + y) ≤ min x y` for `x, y ≥ 0`. -/
lemma harmonic_le_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y / (x + y) ≤ min x y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · rw [div_le_iff₀ h]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]; nlinarith
    · rw [min_eq_right hxy]; nlinarith

/-- `min x y ≤ 2 (x y / (x + y))` for `x, y ≥ 0`. -/
lemma min_le_two_harmonic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ 2 * (x * y / (x + y)) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · rw [mul_div_assoc', le_div_iff₀ h]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]; nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
    · rw [min_eq_right hxy]; nlinarith [mul_nonneg hy (sub_nonneg.mpr hxy)]

/-- `2 (x y / (x + y)) ≤ √(x y)` for `x, y ≥ 0` (harmonic mean ≤ geometric mean). -/
lemma two_harmonic_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (x * y / (x + y)) ≤ Real.sqrt (x * y) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have hs : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y
    have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
    have ha0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hb0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
    rw [mul_div_assoc', div_le_iff₀ h, hs]
    have key : 0 ≤ Real.sqrt x * Real.sqrt y * (Real.sqrt x - Real.sqrt y) ^ 2 :=
      mul_nonneg (mul_nonneg ha0 hb0) (sq_nonneg _)
    have expand : Real.sqrt x * Real.sqrt y * (x + y) - 2 * (x * y) =
        Real.sqrt x * Real.sqrt y * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      linear_combination (2 * y - Real.sqrt x * Real.sqrt y) * hxx +
        (2 * (Real.sqrt x * Real.sqrt x) - Real.sqrt x * Real.sqrt y) * hyy
    linarith

/-- If `m ≥ m_ij > 0` then `p q / m ≤ p q / m_ij`. -/
lemma div_mix_le_div_pair {pq m mij : ℝ} (hpq : 0 ≤ pq) (hmij : 0 < mij) (hm : mij ≤ m) :
    pq / m ≤ pq / mij :=
  div_le_div_of_nonneg_left hpq hmij hm

end BridgeBounds

end
