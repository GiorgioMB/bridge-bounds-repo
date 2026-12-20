/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Overlap

/-!
# The χ² lower bound on the normalized overlap (Lemma 3(c))

`chiSq ν p g = ∫ (p - g)² / g dν` is `χ²(p‖g)`, and `overlapI ν s₁ s₂ p g = H / (s₁ s₂)` is the
normalized overlap `I` of Definition 2, so that `betaOverlap = 1 - overlapI`.

Lemma 3(c): `I ≥ 1 / (1 + s₁ χ²(p‖g))` (`overlapI_ge_chiSq`) and `I ≥ 1 / (1 + s₂ χ²(g‖p))`
(`overlapI_ge_chiSq_swap`). The paper's bound is trivial when `χ² = ∞`; the statements here assume
`χ²(p‖g) < ∞` in the form `p = 0` wherever `g = 0`, and `p² / g` integrable.

The paper proves (c) by Jensen's inequality. The proof here integrates the pointwise inequality
`2 p ≤ t p g / m + p m / (t g)`, which is `p (t g - m)² ≥ 0`, at `t = ∫ p m / g = 1 + s₁ χ²(p‖g)`.
-/

@[expose] public section

namespace BridgeBounds

open MeasureTheory

noncomputable section

variable {Θ : Type*} [MeasurableSpace Θ]

/-- `χ²(p‖g) = ∫ (p - g)² / g dν`. -/
def chiSq (ν : Measure Θ) (p g : Θ → ℝ) : ℝ := ∫ θ, (p θ - g θ) ^ 2 / g θ ∂ν

/-- The normalized overlap `I = H / (s₁ s₂)` of Definition 2. -/
def overlapI (ν : Measure Θ) (s₁ s₂ : ℝ) (p g : Θ → ℝ) : ℝ := overlap ν s₁ s₂ p g / (s₁ * s₂)

variable {ν : Measure Θ} {s₁ s₂ : ℝ} {p g : Θ → ℝ}

lemma betaOverlap_eq_one_sub_overlapI :
    betaOverlap ν s₁ s₂ p g = 1 - overlapI ν s₁ s₂ p g := rfl

/-! ## Pointwise facts -/

omit [MeasurableSpace Θ] in
lemma overlap_integrand_div (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (θ : Θ) :
    s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) / (s₁ * s₂) =
      p θ * g θ / (s₁ * p θ + s₂ * g θ) := by
  have h : s₁ * s₂ ≠ 0 := (mul_pos hs₁ hs₂).ne'
  rw [div_div, show s₁ * p θ * (s₂ * g θ) = s₁ * s₂ * (p θ * g θ) by ring,
    mul_comm (s₁ * p θ + s₂ * g θ) (s₁ * s₂)]
  exact mul_div_mul_left _ _ h

omit [MeasurableSpace Θ] in
/-- `p m / g = s₁ p² / g + s₂ p`, also where `g = 0` (then `p = 0`). -/
lemma mul_mix_div_eq (hac : ∀ θ, g θ = 0 → p θ = 0) (θ : Θ) :
    p θ * (s₁ * p θ + s₂ * g θ) / g θ = s₁ * (p θ ^ 2 / g θ) + s₂ * p θ := by
  rcases eq_or_ne (g θ) 0 with h | h
  · rw [h, hac θ h]
    simp
  · field_simp

omit [MeasurableSpace Θ] in
/-- `2 p ≤ t p g / m + p m / (t g)` for `t > 0`: the difference is `p (t g - m)² / (t g m)`. -/
lemma two_mul_le_overlap_add (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hp0 : ∀ θ, 0 ≤ p θ)
    (hg0 : ∀ θ, 0 ≤ g θ) (hac : ∀ θ, g θ = 0 → p θ = 0) {t : ℝ} (ht : 0 < t) (θ : Θ) :
    2 * p θ ≤ t * (p θ * g θ / (s₁ * p θ + s₂ * g θ)) +
      p θ * (s₁ * p θ + s₂ * g θ) / g θ / t := by
  rcases eq_or_ne (g θ) 0 with h | h
  · rw [h, hac θ h]
    simp
  · have hg' : 0 < g θ := lt_of_le_of_ne (hg0 θ) (Ne.symm h)
    have h1 : 0 ≤ s₁ * p θ := mul_nonneg hs₁.le (hp0 θ)
    have h2 : 0 < s₂ * g θ := mul_pos hs₂ hg'
    have hm : 0 < s₁ * p θ + s₂ * g θ := by linarith
    have hm' : s₁ * p θ + s₂ * g θ ≠ 0 := hm.ne'
    have ht' : t ≠ 0 := ht.ne'
    have key : t * (p θ * g θ / (s₁ * p θ + s₂ * g θ)) +
        p θ * (s₁ * p θ + s₂ * g θ) / g θ / t - 2 * p θ =
        p θ * (t * g θ - (s₁ * p θ + s₂ * g θ)) ^ 2 / (t * g θ * (s₁ * p θ + s₂ * g θ)) := by
      generalize s₁ * p θ + s₂ * g θ = m at hm' ⊢
      field_simp
      ring
    have hnn : 0 ≤ p θ * (t * g θ - (s₁ * p θ + s₂ * g θ)) ^ 2 /
        (t * g θ * (s₁ * p θ + s₂ * g θ)) :=
      div_nonneg (mul_nonneg (hp0 θ) (sq_nonneg _)) (mul_pos (mul_pos ht hg') hm).le
    linarith

/-! ## χ² and the normalized overlap -/

lemma chiSq_nonneg (hg0 : ∀ θ, 0 ≤ g θ) : 0 ≤ chiSq ν p g :=
  integral_nonneg fun θ => div_nonneg (sq_nonneg _) (hg0 θ)

/-- `χ²(p‖g) = ∫ p² / g dν - 1`. -/
lemma chiSq_eq (hac : ∀ θ, g θ = 0 → p θ = 0) (hpi : Integrable p ν) (hgi : Integrable g ν)
    (hχ : Integrable (fun θ => p θ ^ 2 / g θ) ν) (hp1 : ∫ θ, p θ ∂ν = 1)
    (hg1 : ∫ θ, g θ ∂ν = 1) : chiSq ν p g = ∫ θ, p θ ^ 2 / g θ ∂ν - 1 := by
  have hpt : ∀ θ, (p θ - g θ) ^ 2 / g θ = p θ ^ 2 / g θ - 2 * p θ + g θ := by
    intro θ
    rcases eq_or_ne (g θ) 0 with h | h
    · rw [h, hac θ h]
      simp
    · field_simp
      ring
  have i1 : Integrable (fun θ => p θ ^ 2 / g θ - 2 * p θ) ν := hχ.sub (hpi.const_mul 2)
  unfold chiSq
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add i1 hgi,
    integral_sub hχ (hpi.const_mul 2), integral_const_mul, hp1, hg1]
  ring

/-- `I = ∫ p g / m dν`. -/
lemma overlapI_eq (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    overlapI ν s₁ s₂ p g = ∫ θ, p θ * g θ / (s₁ * p θ + s₂ * g θ) ∂ν := by
  unfold overlapI overlap
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun θ => overlap_integrand_div hs₁ hs₂ θ)

lemma overlap_comm : overlap ν s₁ s₂ p g = overlap ν s₂ s₁ g p := by
  unfold overlap
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change s₁ * p θ * (s₂ * g θ) / (s₁ * p θ + s₂ * g θ) =
    s₂ * g θ * (s₁ * p θ) / (s₂ * g θ + s₁ * p θ)
  rw [show s₂ * g θ + s₁ * p θ = s₁ * p θ + s₂ * g θ by ring]
  ring

lemma overlapI_comm : overlapI ν s₁ s₂ p g = overlapI ν s₂ s₁ g p := by
  unfold overlapI
  rw [overlap_comm, mul_comm s₁ s₂]

/-! ## Lemma 3(c) -/

/-- Lemma 3(c): `I ≥ 1 / (1 + s₁ χ²(p‖g))`. -/
theorem overlapI_ge_chiSq (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hp0 : ∀ θ, 0 ≤ p θ) (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g)
    (hpi : Integrable p ν) (hgi : Integrable g ν) (hp1 : ∫ θ, p θ ∂ν = 1)
    (hg1 : ∫ θ, g θ ∂ν = 1) (hac : ∀ θ, g θ = 0 → p θ = 0)
    (hχ : Integrable (fun θ => p θ ^ 2 / g θ) ν) :
    1 / (1 + s₁ * chiSq ν p g) ≤ overlapI ν s₁ s₂ p g := by
  have iI : Integrable (fun θ => p θ * g θ / (s₁ * p θ + s₂ * g θ)) ν :=
    ((integrable_overlap_integrand hs₁.le hs₂.le hp0 hg0 hpm hgm hpi).div_const
      (s₁ * s₂)).congr (ae_of_all _ fun θ => overlap_integrand_div hs₁ hs₂ θ)
  have iJ : Integrable (fun θ => p θ * (s₁ * p θ + s₂ * g θ) / g θ) ν :=
    ((hχ.const_mul s₁).add (hpi.const_mul s₂)).congr
      (ae_of_all _ fun θ => (mul_mix_div_eq (s₁ := s₁) (s₂ := s₂) hac θ).symm)
  -- `∫ p m / g = 1 + s₁ χ²(p‖g)`
  have hJ : ∫ θ, p θ * (s₁ * p θ + s₂ * g θ) / g θ ∂ν = 1 + s₁ * chiSq ν p g := by
    rw [integral_congr_ae (ae_of_all _ fun θ => mul_mix_div_eq (s₁ := s₁) (s₂ := s₂) hac θ),
      integral_add (hχ.const_mul s₁) (hpi.const_mul s₂), integral_const_mul, integral_const_mul,
      hp1, chiSq_eq hac hpi hgi hχ hp1 hg1]
    linear_combination hs
  have htpos : 0 < 1 + s₁ * chiSq ν p g := by
    have := mul_nonneg hs₁.le (chiSq_nonneg (ν := ν) (p := p) hg0)
    linarith
  -- integrate `2 p ≤ t p g / m + p m / (t g)` at `t = 1 + s₁ χ²(p‖g)`
  have hint : ∫ θ, 2 * p θ ∂ν ≤ ∫ θ, ((1 + s₁ * chiSq ν p g) *
      (p θ * g θ / (s₁ * p θ + s₂ * g θ)) +
        p θ * (s₁ * p θ + s₂ * g θ) / g θ / (1 + s₁ * chiSq ν p g)) ∂ν :=
    integral_mono (hpi.const_mul 2)
      ((iI.const_mul (1 + s₁ * chiSq ν p g)).add (iJ.div_const (1 + s₁ * chiSq ν p g)))
      fun θ => two_mul_le_overlap_add hs₁ hs₂ hp0 hg0 hac htpos θ
  rw [integral_const_mul, integral_add (iI.const_mul (1 + s₁ * chiSq ν p g))
    (iJ.div_const (1 + s₁ * chiSq ν p g)), integral_const_mul,
    integral_div, hp1, hJ, div_self htpos.ne'] at hint
  rw [overlapI_eq hs₁ hs₂, div_le_iff₀ htpos]
  linarith [mul_comm (1 + s₁ * chiSq ν p g) (∫ θ, p θ * g θ / (s₁ * p θ + s₂ * g θ) ∂ν)]

/-- Lemma 3(c): `I ≥ 1 / (1 + s₂ χ²(g‖p))`. -/
theorem overlapI_ge_chiSq_swap (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hp0 : ∀ θ, 0 ≤ p θ) (hg0 : ∀ θ, 0 ≤ g θ) (hpm : Measurable p) (hgm : Measurable g)
    (hpi : Integrable p ν) (hgi : Integrable g ν) (hp1 : ∫ θ, p θ ∂ν = 1)
    (hg1 : ∫ θ, g θ ∂ν = 1) (hac : ∀ θ, p θ = 0 → g θ = 0)
    (hχ : Integrable (fun θ => g θ ^ 2 / p θ) ν) :
    1 / (1 + s₂ * chiSq ν g p) ≤ overlapI ν s₁ s₂ p g := by
  rw [overlapI_comm]
  exact overlapI_ge_chiSq hs₂ hs₁ (by linarith) hg0 hp0 hgm hpm hgi hpi hg1 hp1 hac hχ

end

end BridgeBounds

end
