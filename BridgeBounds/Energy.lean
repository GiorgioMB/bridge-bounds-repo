/-
Copyright (c) 2026 Anonymous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anonymous
-/
module

public import BridgeBounds.Resistance

/-!
# The energy form of the overlap graph (Lemma 12(a), Corollary 15(b))

The edge overlaps are `H_ab = s_a 𝒪_ab`, symmetric by reversibility; for the overlap matrix of
the model they are the paper's `H_kl = E_m(π*_k π*_l)` (`s_mul_overlapMat`). The overlap
Laplacian is `(𝓗 v)_j = ∑ᵢ H_ji (v_j - v_i)` (`lap_eq_sum`), and its energy form is
`ℰ(ψ, χ) = ½ ∑_{a,b} H_ab (ψ_a - ψ_b)(χ_a - χ_b)` (`energy`).

For the potential `φ` of the unit current from `k` to `l`, that is `𝓗 φ = e_k - e_l`:

* `resistance_eq_energy`: Green's identity `∑ⱼ ψ_j (𝓗 φ)_j = ℰ(ψ, φ)` gives
  `R_kl = φ_k - φ_l = ℰ(φ, φ)`;
* Lemma 12(a): `φ_l ≤ φ_j ≤ φ_k` (`sink_le_potential`, `potential_le_source`);
* `dirichlet`: `(ψ_k - ψ_l)² ≤ ℰ(ψ, ψ) R_kl` for every `ψ`, the principle behind the lower
  bound of Corollary 15(b);
* Corollary 15(b), upper bound: for every path from `k` to `l`, which may repeat vertices,
  `R_kl ≤ ∑ᵢ 1 / H_{j_i j_{i+1}}` (`series_bound`), because the unit current through an edge is at
  most one (`edge_current_le_one`).

Connectivity of the overlap graph enters as `hker`: the kernel of `lap s O` is the constants.
-/

@[expose] public section

namespace BridgeBounds

open Finset

noncomputable section

/-- Cauchy–Schwarz for finite sums with nonnegative weights. -/
lemma weighted_cauchy_schwarz {κ : Type*} (t : Finset κ) (c x y : κ → ℝ)
    (hc : ∀ p ∈ t, 0 ≤ c p) :
    (∑ p ∈ t, c p * x p * y p) ^ 2 ≤ (∑ p ∈ t, c p * x p ^ 2) * ∑ p ∈ t, c p * y p ^ 2 := by
  have h : (∑ p ∈ t, Real.sqrt (c p) * x p * (Real.sqrt (c p) * y p)) ^ 2 ≤
      (∑ p ∈ t, (Real.sqrt (c p) * x p) ^ 2) * ∑ p ∈ t, (Real.sqrt (c p) * y p) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq t _ _
  have e1 : ∑ p ∈ t, Real.sqrt (c p) * x p * (Real.sqrt (c p) * y p) =
      ∑ p ∈ t, c p * x p * y p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcc : Real.sqrt (c p) * Real.sqrt (c p) = c p := Real.mul_self_sqrt (hc p hp)
    calc Real.sqrt (c p) * x p * (Real.sqrt (c p) * y p)
        = Real.sqrt (c p) * Real.sqrt (c p) * x p * y p := by ring
      _ = c p * x p * y p := by rw [hcc]
  have e2 : ∀ z : κ → ℝ, ∑ p ∈ t, (Real.sqrt (c p) * z p) ^ 2 = ∑ p ∈ t, c p * z p ^ 2 := by
    intro z
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_pow, Real.sq_sqrt (hc p hp)]
  rw [e1, e2 x, e2 y] at h
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {O : ι → ι → ℝ}

/-! ## The Laplacian as a sum over edges, and Green's identity -/

omit [DecidableEq ι] in
/-- `(𝓗 v)_j = ∑ᵢ s_j 𝒪_ji (v_j - v_i)`. -/
lemma lap_eq_sum (hrow : ∀ j, ∑ i, O j i = 1) (v : ι → ℝ) (j : ι) :
    lap s O v j = ∑ i, s j * O j i * (v j - v i) := by
  have h : ∑ i, s j * O j i * (v j - v i) =
      s j * v j * ∑ i, O j i - s j * ∑ i, O j i * v i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h, hrow j]
  unfold lap
  ring

/-- The energy form `ℰ(ψ, χ) = ½ ∑_{a,b} s_a 𝒪_ab (ψ_a - ψ_b)(χ_a - χ_b)`. -/
def energy (s : ι → ℝ) (O : ι → ι → ℝ) (ψ χ : ι → ℝ) : ℝ :=
  1 / 2 * ∑ a, ∑ b, s a * O a b * (ψ a - ψ b) * (χ a - χ b)

omit [DecidableEq ι] in
/-- Green's identity: `∑ⱼ ψ_j (𝓗 φ)_j = ℰ(ψ, φ)`. -/
theorem green (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (ψ φ : ι → ℝ) : ∑ j, ψ j * lap s O φ j = energy s O ψ φ := by
  have h1 : ∑ j, ψ j * lap s O φ j = ∑ j, ∑ i, s j * O j i * ψ j * (φ j - φ i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lap_eq_sum hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ j, ∑ i, s j * O j i * ψ j * (φ j - φ i) =
      ∑ j, ∑ i, s j * O j i * (-ψ i) * (φ j - φ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hrev i j]
    ring
  have h3 : ∑ a, ∑ b, s a * O a b * (ψ a - ψ b) * (φ a - φ b) =
      ∑ j, ∑ i, s j * O j i * ψ j * (φ j - φ i) +
        ∑ j, ∑ i, s j * O j i * (-ψ i) * (φ j - φ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold energy
  rw [h3, ← h2, h1]
  ring

/-! ## Nonnegativity and Cauchy–Schwarz -/

/-- The energy `s_a 𝒪_ab (φ_a - φ_b)²` of the ordered pair `p = (a, b)`. -/
def pairEnergy (s : ι → ℝ) (O : ι → ι → ℝ) (φ : ι → ℝ) (p : ι × ι) : ℝ :=
  s p.1 * O p.1 p.2 * (φ p.1 - φ p.2) ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma pairEnergy_nonneg (hC : ∀ a b, 0 ≤ s a * O a b) (φ : ι → ℝ) (p : ι × ι) :
    0 ≤ pairEnergy s O φ p :=
  mul_nonneg (hC p.1 p.2) (sq_nonneg _)

omit [DecidableEq ι] in
lemma sum_pairEnergy (φ : ι → ℝ) : ∑ p : ι × ι, pairEnergy s O φ p = 2 * energy s O φ φ := by
  rw [Fintype.sum_prod_type]
  have e : ∀ a b, pairEnergy s O φ (a, b) = s a * O a b * (φ a - φ b) * (φ a - φ b) := by
    intro a b
    change s a * O a b * (φ a - φ b) ^ 2 = s a * O a b * (φ a - φ b) * (φ a - φ b)
    ring
  simp only [e]
  unfold energy
  ring

omit [DecidableEq ι] in
lemma energy_self_nonneg (hC : ∀ a b, 0 ≤ s a * O a b) (φ : ι → ℝ) : 0 ≤ energy s O φ φ := by
  have h := sum_pairEnergy (s := s) (O := O) φ
  have hnn : 0 ≤ ∑ p : ι × ι, pairEnergy s O φ p :=
    Finset.sum_nonneg fun p _ => pairEnergy_nonneg hC φ p
  linarith

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the energy form: `ℰ(ψ, φ)² ≤ ℰ(ψ, ψ) ℰ(φ, φ)`. -/
theorem energy_cauchy_schwarz (hC : ∀ a b, 0 ≤ s a * O a b) (ψ φ : ι → ℝ) :
    energy s O ψ φ ^ 2 ≤ energy s O ψ ψ * energy s O φ φ := by
  have key := weighted_cauchy_schwarz (Finset.univ : Finset (ι × ι))
    (fun p => s p.1 * O p.1 p.2) (fun p => ψ p.1 - ψ p.2) (fun p => φ p.1 - φ p.2)
    fun p _ => hC p.1 p.2
  simp only [Fintype.sum_prod_type] at key
  have e : ∀ χ : ι → ℝ, energy s O χ χ = 1 / 2 * ∑ a, ∑ b, s a * O a b * (χ a - χ b) ^ 2 := by
    intro χ
    unfold energy
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e ψ, e φ]
  unfold energy
  nlinarith [key]

/-! ## Resistance as energy, and Dirichlet's principle -/

/-- `R_kl = φ_k - φ_l = ℰ(φ, φ)`. -/
theorem resistance_eq_energy (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) {k l : ι} {φ : ι → ℝ}
    (hφ : ∀ j, lap s O φ j = unitCurrent k l j) : φ k - φ l = energy s O φ φ := by
  rw [← green hrow hrev, ← sum_mul_unitCurrent φ k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hφ j]

/-- Dirichlet's principle: `(ψ_k - ψ_l)² ≤ ℰ(ψ, ψ) R_kl` for every `ψ`. -/
theorem dirichlet (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hC : ∀ a b, 0 ≤ s a * O a b) {k l : ι} {φ : ι → ℝ}
    (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (ψ : ι → ℝ) :
    (ψ k - ψ l) ^ 2 ≤ energy s O ψ ψ * (φ k - φ l) := by
  have h1 : ψ k - ψ l = energy s O ψ φ := by
    rw [← green hrow hrev, ← sum_mul_unitCurrent ψ k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ j]
  rw [h1, resistance_eq_energy hrow hrev hφ]
  exact energy_cauchy_schwarz hC ψ φ

/-- Dirichlet's principle as a lower bound: `R_kl ≥ (ψ_k - ψ_l)² / ℰ(ψ, ψ)`. -/
theorem resistance_ge_of_test (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) (hC : ∀ a b, 0 ≤ s a * O a b) {k l : ι}
    {φ : ι → ℝ} (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (ψ : ι → ℝ)
    (hE : 0 < energy s O ψ ψ) : (ψ k - ψ l) ^ 2 / energy s O ψ ψ ≤ φ k - φ l := by
  rw [div_le_iff₀ hE]
  have h := dirichlet hrow hrev hC hφ ψ
  linarith [mul_comm (energy s O ψ ψ) (φ k - φ l)]

/-! ## Corollary 15(b), upper bound -/

omit [DecidableEq ι] in
/-- The sum of a nonnegative `T` over ordered pairs contains `T a b + T b a`, for `a ≠ b`. -/
lemma add_swap_le_sum {T : ι → ι → ℝ} (hT : ∀ x y, 0 ≤ T x y) {a b : ι} (hab : a ≠ b) :
    T a b + T b a ≤ ∑ x, ∑ y, T x y := by
  classical
  have ha : T a b ≤ ∑ y, T a y :=
    Finset.single_le_sum (fun y _ => hT a y) (Finset.mem_univ b)
  have hb : T b a ≤ ∑ y, T b y :=
    Finset.single_le_sum (fun y _ => hT b y) (Finset.mem_univ a)
  have hpair : ∑ x ∈ ({a, b} : Finset ι), ∑ y, T x y = ∑ y, T a y + ∑ y, T b y :=
    Finset.sum_pair hab
  have hsub : ∑ x ∈ ({a, b} : Finset ι), ∑ y, T x y ≤ ∑ x, ∑ y, T x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => Finset.sum_nonneg fun y _ => hT x y
  linarith

/-- The unit current through an edge is at most one: `H_ab (φ_a - φ_b) ≤ 1`.

If `φ_a > φ_b`, let `ψ` be the indicator of `{j : φ_a ≤ φ_j}`. By Green's identity,
`ℰ(ψ, φ) = ψ_k - ψ_l ≤ 1`. Every term of `ℰ(ψ, φ)` is nonnegative, because `ψ` is a non-decreasing
function of `φ`, and the terms of `(a, b)` and `(b, a)` add up to `H_ab (φ_a - φ_b)`. -/
theorem edge_current_le_one (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) (hC : ∀ a b, 0 ≤ s a * O a b) {k l : ι}
    {φ : ι → ℝ} (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (a b : ι) :
    s a * O a b * (φ a - φ b) ≤ 1 := by
  rcases le_or_gt (φ a) (φ b) with hab | hab
  · have h := mul_nonneg (hC a b) (sub_nonneg.mpr hab)
    linarith
  obtain ⟨ψ, hψ1, hψ0⟩ : ∃ ψ : ι → ℝ, (∀ j, φ a ≤ φ j → ψ j = 1) ∧ ∀ j, φ j < φ a → ψ j = 0 :=
    ⟨fun j => if φ a ≤ φ j then 1 else 0, fun _ h => ite_eq_left h,
      fun _ h => ite_eq_right (not_le.mpr h)⟩
  have hgreen : ψ k - ψ l = energy s O ψ φ := by
    rw [← green hrow hrev, ← sum_mul_unitCurrent ψ k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ j]
  have hk : ψ k ≤ 1 := by
    rcases le_or_gt (φ a) (φ k) with h | h
    · exact (hψ1 k h).le
    · rw [hψ0 k h]
      exact zero_le_one
  have hl : 0 ≤ ψ l := by
    rcases le_or_gt (φ a) (φ l) with h | h
    · rw [hψ1 l h]
      exact zero_le_one
    · exact (hψ0 l h).ge
  have hterm : ∀ x y, 0 ≤ s x * O x y * (ψ x - ψ y) * (φ x - φ y) := by
    intro x y
    have h : 0 ≤ (ψ x - ψ y) * (φ x - φ y) := by
      rcases le_or_gt (φ a) (φ x) with hx | hx <;> rcases le_or_gt (φ a) (φ y) with hy | hy
      · simp [hψ1 x hx, hψ1 y hy]
      · rw [hψ1 x hx, hψ0 y hy]
        linarith
      · rw [hψ0 x hx, hψ1 y hy]
        linarith
      · simp [hψ0 x hx, hψ0 y hy]
    calc (0 : ℝ) ≤ s x * O x y * ((ψ x - ψ y) * (φ x - φ y)) := mul_nonneg (hC x y) h
      _ = s x * O x y * (ψ x - ψ y) * (φ x - φ y) := by ring
  have hpair : s a * O a b * (ψ a - ψ b) * (φ a - φ b) +
      s b * O b a * (ψ b - ψ a) * (φ b - φ a) ≤
        ∑ x, ∑ y, s x * O x y * (ψ x - ψ y) * (φ x - φ y) :=
    add_swap_le_sum (a := a) (b := b) hterm fun h => hab.ne' (congrArg φ h)
  rw [hψ1 a le_rfl, hψ0 b hab, hrev b a] at hpair
  unfold energy at hgreen
  linarith

/-- Corollary 15(b), upper bound: for every path `k = j 0, j 1, …, j r = l` with positive edge
overlaps, `R_kl ≤ ∑ᵢ 1 / H_{j_i j_{i+1}}`. The path may repeat vertices. Each step satisfies
`φ_{j_i} - φ_{j_{i+1}} ≤ 1 / H_{j_i j_{i+1}}` (`edge_current_le_one`), and the steps telescope. -/
theorem series_bound (hrow : ∀ j, ∑ i, O j i = 1) (hrev : ∀ i j, s i * O i j = s j * O j i)
    (hC : ∀ a b, 0 ≤ s a * O a b) {k l : ι} {φ : ι → ℝ}
    (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (j : ℕ → ι) (r : ℕ) (hj0 : j 0 = k)
    (hjr : j r = l) (hpos : ∀ i < r, 0 < s (j i) * O (j i) (j (i + 1))) :
    φ k - φ l ≤ ∑ i ∈ Finset.range r, 1 / (s (j i) * O (j i) (j (i + 1))) := by
  have htel : ∑ i ∈ Finset.range r, (φ (j i) - φ (j (i + 1))) = φ (j 0) - φ (j r) :=
    Finset.sum_range_sub' (fun i => φ (j i)) r
  rw [hj0, hjr] at htel
  rw [← htel]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [le_div_iff₀ (hpos i (Finset.mem_range.mp hi)), mul_comm]
  exact edge_current_le_one hrow hrev hC hφ (j i) (j (i + 1))

/-! ## Lemma 12(a): the maximum principle -/

/-- Lemma 12(a): the potential is largest at the source, `φ_j ≤ φ_k`. -/
theorem potential_le_source (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) (hC : ∀ a b, 0 ≤ s a * O a b)
    (hker : ∀ v : ι → ℝ, (∀ j, lap s O v j = 0) → ∀ i j, v i = v j) {k l : ι}
    {φ : ι → ℝ} (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (j : ι) : φ j ≤ φ k := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ φ ⟨k, Finset.mem_univ k⟩
  have hmax : ∀ i, φ i ≤ φ m := fun i => hm i (Finset.mem_univ i)
  -- at a maximizer other than `k`, every neighbour is a maximizer
  have hprop : ∀ i, φ i = φ m → i ≠ k → ∀ b, s i * O i b ≠ 0 → φ b = φ m := by
    intro i hi hik b hb
    have hlap := hφ i
    rw [lap_eq_sum hrow] at hlap
    have hterm : ∀ b ∈ Finset.univ, 0 ≤ s i * O i b * (φ i - φ b) := fun b _ =>
      mul_nonneg (hC i b) (by rw [hi]; linarith [hmax b])
    have hle : unitCurrent k l i ≤ 0 := by
      unfold unitCurrent
      rw [ite_eq_right hik]
      split_ifs <;> norm_num
    have hsum_le : ∑ b, s i * O i b * (φ i - φ b) ≤ 0 := by rw [hlap]; exact hle
    have hsum0 : ∑ b, s i * O i b * (φ i - φ b) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hterm)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h hb
    · linarith
  by_contra hcon
  push Not at hcon
  have hk : φ k ≠ φ m := by
    intro h
    linarith [hmax j]
  -- the indicator of the maximizers is harmonic
  have hvlap : ∀ i, lap s O (fun i => if φ i = φ m then (1 : ℝ) else 0) i = 0 := by
    intro i
    rw [lap_eq_sum hrow]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hi : φ i = φ m
    · have hik : i ≠ k := fun h => hk (h ▸ hi)
      by_cases hb : s i * O i b = 0
      · rw [hb, zero_mul]
      · have hbm := hprop i hi hik b hb
        simp [hi, hbm]
    · by_cases hbm : φ b = φ m
      · have hbk : b ≠ k := fun h => hk (h ▸ hbm)
        have hCbi : s b * O b i = 0 := by
          by_contra hne
          exact hi (hprop b hbm hbk i hne)
        have hCib : s i * O i b = 0 := by rw [hrev i b]; exact hCbi
        rw [hCib, zero_mul]
      · simp [hi, hbm]
  have hconst := hker _ hvlap m k
  simp [hk] at hconst

/-- Lemma 12(a): the potential is smallest at the sink, `φ_l ≤ φ_j`. -/
theorem sink_le_potential (hrow : ∀ j, ∑ i, O j i = 1)
    (hrev : ∀ i j, s i * O i j = s j * O j i) (hC : ∀ a b, 0 ≤ s a * O a b)
    (hker : ∀ v : ι → ℝ, (∀ j, lap s O v j = 0) → ∀ i j, v i = v j) {k l : ι}
    {φ : ι → ℝ} (hφ : ∀ j, lap s O φ j = unitCurrent k l j) (j : ι) : φ l ≤ φ j := by
  have hneg : ∀ i, lap s O (-φ) i = unitCurrent l k i := by
    intro i
    rw [lap_neg, hφ, unitCurrent_swap l k i]
    ring
  have h := potential_le_source hrow hrev hC hker hneg j
  simp only [Pi.neg_apply] at h
  linarith

end

end BridgeBounds

end
