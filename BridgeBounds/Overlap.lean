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
`overlap_le_bayesError` and `bayesError_le_two_overlap`; Lemma 3(d) is `betaOverlap_eq_integral`
and `betaOverlap_eq_zero_iff`, with `betaOverlap ν s₁ s₂ p g = 1 - H / (s₁ s₂)` the `β` of
Definition 2.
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

/-- `β = 1 - I` of Definition 2, with `I = H / (s₁ s₂)`. -/
def betaOverlap (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) : ℝ :=
  1 - overlap ν s₁ s₂ p g / (s₁ * s₂)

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

/-! ## Lemma 3(d) -/

omit [MeasurableSpace Θ] in
/-- The pointwise identity behind Lemma 3(d), using `s₁ + s₂ = 1`:
`s₁ s₂ (p - g)² / m = s₂ p + s₁ g - (s₁ p)(s₂ g) / (s₁ s₂ m)`. -/
lemma beta_integrand_identity (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hp0 : ∀ θ, 0 ≤ p θ) (hg0 : ∀ θ, 0 ≤ g θ) (θ : Θ) :
    s₁ * s₂ * ((p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ)) =
      s₂ * p θ + s₁ * g θ - 1 / (s₁ * s₂) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)) := by
  have hx : 0 ≤ s₁ * p θ := mul_nonneg hs₁.le (hp0 θ)
  have hy : 0 ≤ s₂ * g θ := mul_nonneg hs₂.le (hg0 θ)
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · have hx0 : s₁ * p θ = 0 := by linarith
    have hy0 : s₂ * g θ = 0 := by linarith
    have hp' : p θ = 0 := (mul_eq_zero.mp hx0).resolve_left hs₁.ne'
    have hg' : g θ = 0 := (mul_eq_zero.mp hy0).resolve_left hs₂.ne'
    simp [hp', hg']
  · have hs₂' : s₂ = 1 - s₁ := by linarith
    subst hs₂'
    have hm : s₁ * p θ + (1 - s₁) * g θ ≠ 0 := h.ne'
    have h1 : s₁ ≠ 0 := hs₁.ne'
    have h2 : 1 - s₁ ≠ 0 := hs₂.ne'
    field_simp
    ring

/-- Lemma 3(d): `β = s₁ s₂ ∫ (p - g)² / m dν`. -/
theorem betaOverlap_eq_integral (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hp0 : ∀ θ, 0 ≤ p θ) (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g)
    (hpi : Integrable p ν) (hgi : Integrable g ν) (hp1 : ∫ θ, p θ ∂ν = 1)
    (hg1 : ∫ θ, g θ ∂ν = 1) :
    betaOverlap ν s₁ s₂ p g = s₁ * s₂ * ∫ θ, (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ) ∂ν := by
  have i1 : Integrable (fun θ => s₂ * p θ) ν := hpi.const_mul s₂
  have i2 : Integrable (fun θ => s₁ * g θ) ν := hgi.const_mul s₁
  have i12 : Integrable (fun θ => s₂ * p θ + s₁ * g θ) ν := i1.add i2
  have i3 : Integrable (fun θ => 1 / (s₁ * s₂) *
      (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ))) ν :=
    (integrable_overlap_integrand hs₁.le hs₂.le hp0 hg0 hpm hgm hpi).const_mul _
  have hR : ∫ θ, s₁ * s₂ * ((p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ)) ∂ν =
      ∫ θ, (s₂ * p θ + s₁ * g θ -
        1 / (s₁ * s₂) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ))) ∂ν :=
    integral_congr_ae (ae_of_all _ (beta_integrand_identity hs₁ hs₂ hs hp0 hg0))
  rw [integral_sub i12 i3, integral_add i1 i2] at hR
  simp only [integral_const_mul] at hR
  rw [hp1, hg1] at hR
  unfold betaOverlap overlap
  rw [hR]
  linear_combination (-1 : ℝ) * hs

/-- Lemma 3(d): `β = 0` if and only if `p = g` almost everywhere. -/
theorem betaOverlap_eq_zero_iff (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hp0 : ∀ θ, 0 ≤ p θ) (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g)
    (hpi : Integrable p ν) (hgi : Integrable g ν) (hp1 : ∫ θ, p θ ∂ν = 1)
    (hg1 : ∫ θ, g θ ∂ν = 1) : betaOverlap ν s₁ s₂ p g = 0 ↔ p =ᵐ[ν] g := by
  rw [betaOverlap_eq_integral hs₁ hs₂ hs hp0 hg0 hpm hgm hpi hgi hp1 hg1]
  have hpos : s₁ * s₂ ≠ 0 := (mul_pos hs₁ hs₂).ne'
  have hq0 : 0 ≤ fun θ => (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ) := fun θ =>
    div_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hs₁.le (hp0 θ)) (mul_nonneg hs₂.le (hg0 θ)))
  have hqi : Integrable (fun θ => (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ)) ν := by
    have i1 : Integrable (fun θ => s₂ * p θ) ν := hpi.const_mul s₂
    have i2 : Integrable (fun θ => s₁ * g θ) ν := hgi.const_mul s₁
    have i3 : Integrable (fun θ => 1 / (s₁ * s₂) *
        (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ))) ν :=
      (integrable_overlap_integrand hs₁.le hs₂.le hp0 hg0 hpm hgm hpi).const_mul _
    have i : Integrable (fun θ => 1 / (s₁ * s₂) * (s₂ * p θ + s₁ * g θ -
        1 / (s₁ * s₂) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ)))) ν :=
      ((i1.add i2).sub i3).const_mul _
    refine i.congr (ae_of_all _ fun θ => ?_)
    change 1 / (s₁ * s₂) * (s₂ * p θ + s₁ * g θ -
        1 / (s₁ * s₂) * (s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ))) =
      (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ)
    rw [← beta_integrand_identity hs₁ hs₂ hs hp0 hg0 θ, ← mul_assoc, one_div_mul_cancel hpos,
      one_mul]
  have hzero : ∀ θ, (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ) = 0 ↔ p θ = g θ := by
    intro θ
    have hx : 0 ≤ s₁ * p θ := mul_nonneg hs₁.le (hp0 θ)
    have hy : 0 ≤ s₂ * g θ := mul_nonneg hs₂.le (hg0 θ)
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
    · have hx0 : s₁ * p θ = 0 := by linarith
      have hy0 : s₂ * g θ = 0 := by linarith
      have hp' : p θ = 0 := (mul_eq_zero.mp hx0).resolve_left hs₁.ne'
      have hg' : g θ = 0 := (mul_eq_zero.mp hy0).resolve_left hs₂.ne'
      simp [hp', hg']
    · rw [div_eq_zero_iff, or_iff_left h.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor
  · intro h
    have h' : ∫ θ, (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ) ∂ν = 0 :=
      (mul_eq_zero.mp h).resolve_left hpos
    have hae := (integral_eq_zero_iff_of_nonneg hq0 hqi).mp h'
    filter_upwards [hae] with θ hθ
    exact (hzero θ).mp hθ
  · intro h
    have hae : (fun θ => (p θ - g θ) ^ 2 / (s₁ * p θ + s₂ * g θ)) =ᵐ[ν] 0 := by
      filter_upwards [h] with θ hθ
      exact (hzero θ).mpr hθ
    rw [integral_eq_zero_of_ae hae, mul_zero]

end

end BridgeBounds

end
