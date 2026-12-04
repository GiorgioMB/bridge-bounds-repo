/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.OverlapPointwise

/-!
# The overlap and the Bayes error (Lemma 3(a),(b))

With `x = s₁ p` and `y = s₂ g`:

* `overlap ν s₁ s₂ p g = ∫ x y / (x + y) dν`, which is `H = s₁ s₂ ∫ p g / m dν` of
  Definition 2, with `m = s₁ p + s₂ g`;
* `bayesError ν s₁ s₂ p g = ∫ min x y dν`, the Bayes error `ε_B` of Lemma 3;
* `respStar s₁ s₂ p g = s₂ g / m`, the responsibility `π*` at the true normalizing constant.

Lemma 3(a) is `overlap_eq_s₁_mul` and `overlap_eq_s₂_mul`; Lemma 3(b) is
`overlap_le_bayesError` and `bayesError_le_two_overlap`.
-/

@[expose] public section

open MeasureTheory

namespace BridgeBounds

noncomputable section

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The overlap `H` of Definition 2. -/
def overlap (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) : ℝ :=
  ∫ θ, s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) ∂ν

/-- The Bayes error `ε_B` of Lemma 3. -/
def bayesError (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) : ℝ :=
  ∫ θ, min (s₁ * p θ) (s₂ * g θ) ∂ν

/-- The responsibility `π* = s₂ g / m`. -/
def respStar (s₁ s₂ : ℝ) (p g : Θ → ℝ) (θ : Θ) : ℝ := s₂ * g θ / (s₁ * p θ + s₂ * g θ)

variable {ν : Measure Θ} {s₁ s₂ : ℝ} {p g : Θ → ℝ}

/-! ## Integrability -/

lemma integrable_overlap_integrand (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g) (hpi : Integrable p ν) :
    Integrable (fun θ => s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) ν := by
  have hx : ∀ θ, 0 ≤ s₁ * p θ := fun θ => mul_nonneg hs₁ (hp0 θ)
  have hy : ∀ θ, 0 ≤ s₂ * g θ := fun θ => mul_nonneg hs₂ (hg0 θ)
  refine (hpi.const_mul s₁).mono ?_ (ae_of_all _ fun θ => ?_)
  · exact (((hpm.const_mul s₁).mul (hgm.const_mul s₂)).div
      ((hpm.const_mul s₁).add (hgm.const_mul s₂))).aestronglyMeasurable
  · have h1 := harmonic_le_min (hx θ) (hy θ)
    have h2 : 0 ≤ s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) :=
      div_nonneg (mul_nonneg (hx θ) (hy θ)) (add_nonneg (hx θ) (hy θ))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg (hx θ)]
    exact h1.trans (min_le_left _ _)

lemma integrable_bayesError_integrand (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g) (hpi : Integrable p ν) :
    Integrable (fun θ => min (s₁ * p θ) (s₂ * g θ)) ν := by
  have hx : ∀ θ, 0 ≤ s₁ * p θ := fun θ => mul_nonneg hs₁ (hp0 θ)
  have hy : ∀ θ, 0 ≤ s₂ * g θ := fun θ => mul_nonneg hs₂ (hg0 θ)
  refine (hpi.const_mul s₁).mono ?_ (ae_of_all _ fun θ => ?_)
  · exact ((hpm.const_mul s₁).min (hgm.const_mul s₂)).aestronglyMeasurable
  · have h2 : 0 ≤ min (s₁ * p θ) (s₂ * g θ) := le_min (hx θ) (hy θ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg (hx θ)]
    exact min_le_left _ _

/-! ## Lemma 3(a) -/

/-- Lemma 3(a): `H = s₁ E_p π*`. -/
theorem overlap_eq_s₁_mul : overlap ν s₁ s₂ p g = s₁ * ∫ θ, p θ * respStar s₁ s₂ p g θ ∂ν := by
  unfold overlap
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [respStar]
  ring

/-- Lemma 3(a): `H = s₂ E_g (1 - π*)`. -/
theorem overlap_eq_s₂_mul (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) :
    overlap ν s₁ s₂ p g = s₂ * ∫ θ, g θ * (1 - respStar s₁ s₂ p g θ) ∂ν := by
  unfold overlap
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [respStar]
  have hx : 0 ≤ s₁ * p θ := mul_nonneg hs₁.le (hp0 θ)
  have hy : 0 ≤ s₂ * g θ := mul_nonneg hs₂.le (hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : s₁ * p θ = 0 := by linarith
    have hy0 : s₂ * g θ = 0 := by linarith
    have hp' : p θ = 0 := (mul_eq_zero.mp hx0).resolve_left hs₁.ne'
    have hg' : g θ = 0 := (mul_eq_zero.mp hy0).resolve_left hs₂.ne'
    simp [hp', hg']
  · rw [one_sub_div h.ne']
    ring

/-! ## Lemma 3(b) -/

/-- Lemma 3(b), upper bound: `H ≤ ε_B`. -/
theorem overlap_le_bayesError (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g) (hpi : Integrable p ν) :
    overlap ν s₁ s₂ p g ≤ bayesError ν s₁ s₂ p g := by
  unfold overlap bayesError
  exact integral_mono (integrable_overlap_integrand hs₁ hs₂ hp0 hg0 hpm hgm hpi)
    (integrable_bayesError_integrand hs₁ hs₂ hp0 hg0 hpm hgm hpi)
    fun θ => harmonic_le_min (mul_nonneg hs₁ (hp0 θ)) (mul_nonneg hs₂ (hg0 θ))

/-- Lemma 3(b), lower bound: `ε_B ≤ 2 H`, that is, `ε_B / 2 ≤ H`. -/
theorem bayesError_le_two_overlap (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g) (hpi : Integrable p ν) :
    bayesError ν s₁ s₂ p g ≤ 2 * overlap ν s₁ s₂ p g := by
  unfold bayesError overlap
  rw [← integral_const_mul]
  exact integral_mono (integrable_bayesError_integrand hs₁ hs₂ hp0 hg0 hpm hgm hpi)
    ((integrable_overlap_integrand hs₁ hs₂ hp0 hg0 hpm hgm hpi).const_mul 2)
    fun θ => min_le_two_harmonic (mul_nonneg hs₁ (hp0 θ)) (mul_nonneg hs₂ (hg0 θ))

end

end BridgeBounds

end
