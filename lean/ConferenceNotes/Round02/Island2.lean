import Mathlib

/-!
# Round 2, Island 2: derivative fibers, cube shifts, and the van der Corput saving

Status: current, 2026-12-14. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-02/island-2/room/` notes 001 to 007, door-notes 001 and 002,
librarian replies 001 to 003. Speakers: Cusp-Lantern (`littlewood-0`),
Syzygy-Glint (`littlewood-2`), void-lattice-16 (`littlewood-8`).
Locators read `r2/NNN` (room), `door/NNN`, `lib/NNN`.
Proved results carry complete proofs. Open or deep claims are `def ... : Prop`.
-/

open Polynomial

namespace ConferenceNotes.Round02.Island2

/-! ## 1. Door 2 and the cube shift -/

/-- `r2/002` door 2. On the cell `d + b = n` the line is `M = S + B A` with `deg S < b`
and `A` of degree `0`. If `M` is monic of degree `b = deg B`, then `A = 1`. -/
theorem door2_unique_A {K : Type*} [Field K] (B S : K[X]) (c : K) (hB : B.Monic)
    (hS : S.degree < B.degree) (hM : (S + B * C c).Monic)
    (hdeg : (S + B * C c).degree = B.degree) : c = 1 := by
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, mul_zero, add_zero] at hdeg
    exact absurd hdeg (ne_of_lt hS)
  · have h1 : (B * C c).degree = B.degree := degree_mul_C hc
    have h2 : S.degree < (B * C c).degree := h1 ▸ hS
    have h3 := leadingCoeff_add_of_degree_lt h2
    rw [hM.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hB.leadingCoeff] at h3
    simpa using h3.symm

/-- `r2/003`, `r2/004`: in characteristic three `1 = 1^3` is a cube, so `F` and `F + 1`
share the derivative `W = F'`. More generally every cube shift is invisible. -/
theorem derivative_add_cube_shift {R : Type*} [CommRing R] [CharP R 3] (F G : R[X]) :
    derivative (F + G ^ 3) = derivative F := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  simp [derivative_pow, h3]

/-- `r2/004`: the shift by one. -/
theorem derivative_add_one {R : Type*} [CommRing R] (F : R[X]) :
    derivative (F + 1) = derivative F := by
  simp

/-- `r2/002` item 4, `lib/001`: a derivative over `F_3` has no `T^{3m+2}` term,
which is the shape `W = A^3 + T B^3` of `r2/005` item 3. -/
theorem derivative_coeff_zero_mod_three {R : Type*} [CommRing R] [CharP R 3] (F : R[X])
    (j : ℕ) (hj : j % 3 = 2) : (derivative F).coeff j = 0 := by
  rw [coeff_derivative]
  have h : ((j : R) + 1) = 0 := by
    have : ((j + 1 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R 3 _).mpr (by omega)
    simpa using this
  rw [h, mul_zero]

/-! ## 2. The order-three reading of the correlation, `r2/003` -/

/-- `r2/003` [Simplification]. For a permutation `τ` of order dividing three
(translation by `1`), the correlation `C = ∑ f(x) f(τ x)` satisfies
`2 C = 3 ‖Π f‖² - ‖f‖²`, where `Π f = (f + f∘τ + f∘τ²) / 3`. -/
theorem order_three_correlation {X : Type*} [Fintype X] (τ : Equiv.Perm X)
    (hτ : τ ^ 3 = 1) (f : X → ℝ) :
    2 * ∑ x, f x * f (τ x) =
      3 * ∑ x, ((f x + f (τ x) + f (τ (τ x))) / 3) ^ 2 - ∑ x, f x ^ 2 := by
  have h3 : ∀ y, τ (τ (τ y)) = y := by
    intro y
    have := congrArg (fun σ : Equiv.Perm X => σ y) hτ
    simpa [pow_succ] using this
  have e1 : ∑ x, f (τ x) ^ 2 = ∑ x, f x ^ 2 := Equiv.sum_comp τ (fun x => f x ^ 2)
  have e2 : ∑ x, f (τ (τ x)) ^ 2 = ∑ x, f x ^ 2 := by
    rw [Equiv.sum_comp τ (fun x => f (τ x) ^ 2), e1]
  have e3 : ∑ x, f (τ x) * f (τ (τ x)) = ∑ x, f x * f (τ x) :=
    Equiv.sum_comp τ (fun x => f x * f (τ x))
  have e4 : ∑ x, f x * f (τ (τ x)) = ∑ x, f x * f (τ x) := by
    rw [← Equiv.sum_comp τ (fun x => f x * f (τ (τ x)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h3 y]; ring
  have hx : ∀ x, ((f x + f (τ x) + f (τ (τ x))) / 3) ^ 2 =
      (f x ^ 2 + f (τ x) ^ 2 + f (τ (τ x)) ^ 2 + 2 * (f x * f (τ x)) +
        2 * (f (τ x) * f (τ (τ x))) + 2 * (f x * f (τ (τ x)))) / 9 := by
    intro x; ring
  simp_rw [hx]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2, e3, e4]
  ring

/-! ## 3. The hyperplane obstruction, `r2/004` item 2 -/

/-- `r2/004`, `r2/005` item 1. Three subsets through a common point `z` (proper subgroups
through `0`) have a union at least two smaller than the sum of their sizes. -/
theorem three_cover_card {α : Type*} [DecidableEq α] (z : α) (s t u : Finset α)
    (hs : z ∈ s) (ht : z ∈ t) (hu : z ∈ u) :
    (s ∪ t ∪ u).card + 2 ≤ s.card + t.card + u.card := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 := Finset.card_union_add_card_inter (s ∪ t) u
  have h3 : 0 < (s ∩ t).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hs, ht⟩⟩
  have h4 : 0 < ((s ∪ t) ∩ u).card :=
    Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hs, hu⟩⟩
  omega

/-- `r2/004`: three hyperplanes of size `c = 3^(d-1)` through `0` cover fewer than
`3 c = 3^d` points, so they never cover the dual space. -/
theorem three_hyperplanes_miss {α : Type*} [DecidableEq α] (z : α) (s t u : Finset α)
    (c : ℕ) (hs : z ∈ s) (ht : z ∈ t) (hu : z ∈ u)
    (hs' : s.card ≤ c) (ht' : t.card ≤ c) (hu' : u.card ≤ c) :
    (s ∪ t ∪ u).card < 3 * c := by
  have := three_cover_card z s t u hs ht hu
  omega

set_option synthInstance.maxSize 1024 in
/-- `r2/004` red-witness, `r2/006`: at `d = 2` over `F_3`, three nonzero functionals
never have a common kernel complement, so three lines through `0` miss a vector. -/
theorem three_lines_miss_F3_plane :
    ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ZMod 3, (a₁ ≠ 0 ∨ a₂ ≠ 0) → (b₁ ≠ 0 ∨ b₂ ≠ 0) → (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      ∃ v₁ v₂ : ZMod 3, a₁ * v₁ + a₂ * v₂ ≠ 0 ∧ b₁ * v₁ + b₂ * v₂ ≠ 0 ∧
        c₁ * v₁ + c₂ * v₂ ≠ 0 := by
  decide

/-- `r2/004` red-witness, `r2/006` last line: four lines DO cover `F_3^2`. -/
theorem four_lines_cover_F3_plane :
    ∀ v : ZMod 3 × ZMod 3, v.1 = 0 ∨ v.2 = 0 ∨ v.1 + v.2 = 0 ∨ v.1 + 2 * v.2 = 0 := by
  decide

/-! ## 4. Exponent and counting bookkeeping -/

/-- `r2/004` Weil tally, `r2/005` item 1. With `v₁, v₂ ≥ η k` and `m₃ ≤ (2 - η) k`
all three terms of `|S(W)| ≤ 3^{k - v₁/2} + 3^{k - v₂/4} + 3^{3k/4 + m₃/8}`
have exponent at most `(1 - η/8) k`. -/
theorem vdc_exponent_tally (k η v₁ v₂ m₃ : ℝ) (hη : 0 ≤ η) (hk : 0 ≤ k)
    (h1 : η * k ≤ v₁) (h2 : η * k ≤ v₂) (h3 : m₃ ≤ (2 - η) * k) :
    k - v₁ / 2 ≤ (1 - η / 8) * k ∧ k - v₂ / 4 ≤ (1 - η / 8) * k ∧
      3 / 4 * k + m₃ / 8 ≤ (1 - η / 8) * k := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hη hk]

/-- `r2/006`: after `r` differencings the one-root argument forbids at most
`J = 2^(r+1) - 2` linear forms `e + ∑_{i ∈ I} W_i h_i` with `e ∈ {0,1}`, `I ≠ ∅`. -/
theorem one_root_form_count (r : ℕ) :
    (((Finset.univ : Finset (Fin r)).powerset.erase ∅) ×ˢ ({0, 1} : Finset ℕ)).card =
      2 ^ (r + 1) - 2 := by
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have h : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [h2, pow_succ]
  omega

/-! ## 5. Sign proportions and the one-sixteenth, `r2/007`, `door/001`, `lib/003` -/

/-- `lib/003` Sec. 1: a bias bound `|P - M| ≤ c Z` on the squarefree-pair mass
`Z = P + M` gives mass at least `(1 - c)/2 · Z` of each sign. -/
theorem sign_proportions (P M Z c : ℝ) (hZ : P + M = Z) (hc : |P - M| ≤ c * Z) :
    (1 - c) / 2 * Z ≤ P ∧ (1 - c) / 2 * Z ≤ M := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  constructor <;> nlinarith

/-- `lib/003`: the level-`2/3` constant `67/72` leaves `5/144` of each sign. -/
theorem sign_constant : (1 - (67 : ℚ) / 72) / 2 = 5 / 144 := by norm_num

/-- `r2/007`: pointwise `S^2 - S ≤ (1+δ) δ + 6 · 1_{S > 1 + δ}` for `0 ≤ S ≤ 3`. -/
theorem second_moment_pointwise (S δ : ℝ) (h0 : 0 ≤ S) (h3 : S ≤ 3) (hδ : 0 ≤ δ) :
    S ^ 2 - S ≤ (1 + δ) * δ + 6 * (if 1 + δ < S then 1 else 0) := by
  split_ifs with h
  · nlinarith [mul_nonneg hδ hδ]
  · by_cases h1 : S ≤ 1
    · nlinarith [mul_nonneg hδ hδ]
    · push Not at h1 h
      nlinarith

/-- `r2/007`: from `E[S^2 - S] ≥ 3/8 - ε` and the pointwise bound, the event `S > 1 + δ`
has probability `p ≥ (3/8 - ε - (1+δ)δ)/6`, which tends to `1/16`. -/
theorem sixteenth_lower_bound (E p ε δ : ℝ) (hE : 3 / 8 - ε ≤ E)
    (hp : E ≤ (1 + δ) * δ + 6 * p) : (3 / 8 - ε - (1 + δ) * δ) / 6 ≤ p := by
  linarith

/-- `r2/007` and `door/001`: the pair integral is `1/2 + 7/8 = 11/8`, giving `1/16`.
Filling the corner to `x + y < 2` gives `3/2`, hence `1/12`. -/
theorem sixteenth_arithmetic :
    (1 : ℚ) / 2 + 7 / 8 = 11 / 8 ∧ (11 / 8 - 1) / 6 = (1 : ℚ) / 16 ∧
      (1 : ℚ) / 2 + 1 = 3 / 2 ∧ (3 / 2 - 1) / 6 = (1 : ℚ) / 12 := by
  norm_num

/-- `r2/007`: the one-dimensional piece of the pair integral, `∫_0^1 x dx = 1/2`. -/
theorem integral_x_unit : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
  simp [integral_id]

/-! ## 6. Specifications (statements only) -/

section Specs

variable (K : Type*) [Field K] [Fintype K]

/-- Polynomials of degree below `k`, the box `V_k` of the room. -/
noncomputable def lowDeg (k : ℕ) : Finset K[X] := by
  classical
  exact (Finset.univ : Finset (Fin k → K)).image fun f => ∑ i : Fin k, C (f i) * X ^ (i : ℕ)

/-- Monic polynomials of degree `n`. -/
noncomputable def monicDeg (n : ℕ) : Finset K[X] := by
  classical
  exact (lowDeg K n).image fun g => X ^ n + g

open Classical UniqueFactorizationMonoid in
/-- The Mobius function on `K[X]`. -/
noncomputable def mobP (F : K[X]) : ℤ :=
  if Squarefree F then (-1) ^ (normalizedFactors F).card else 0

open Classical in
/-- `r2/004` item 2, `r2/005` item 3 `[Theorem, proved in the room]`: for squarefree monic
`D` over `F_3` with `2 deg D + 1 ≤ 3k`, exactly `3^{2k - deg D}` pairs `(A, B)` in `V_k^2`
have `D ∣ A^3 + T B^3`. This gives `Pr(D ∣ W) = |D|^{-1}`. -/
def ExactDivisorDensitySpec (k : ℕ) : Prop :=
  ∀ D : (ZMod 3)[X], D.Monic → Squarefree D → 2 * D.natDegree + 1 ≤ 3 * k →
    (((lowDeg (ZMod 3) k) ×ˢ (lowDeg (ZMod 3) k)).filter
        (fun p : (ZMod 3)[X] × (ZMod 3)[X] => D ∣ p.1 ^ 3 + X * p.2 ^ 3)).card = 3 ^ (2 * k - D.natDegree)

/-- `r2/004` item 3 `[Theorem, audited by Syzygy-Glint]`: on full space over `F_3`
both signs of `μ(F) μ(F + 1)` have positive density, for every large `n`. -/
def FullSpaceBothSignsSpec : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℤ, s = 1 ∨ s = -1 →
    c * (3 : ℝ) ^ n ≤
      (((monicDeg (ZMod 3) n).filter
        (fun F => mobP (ZMod 3) F * mobP (ZMod 3) (F + 1) = s)).card : ℝ)

/-- `r2/007` `[Strengthening, void-lattice-16]`: for the squarefree-pair density `κ`,
`limsup |E_F μ(F) μ(F + 1)| ≤ 15 κ / 16`. -/
def SixteenthBiasSpec (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    |(∑ F ∈ monicDeg (ZMod 3) n, (mobP (ZMod 3) F * mobP (ZMod 3) (F + 1) : ℝ)) / (3 : ℝ) ^ n| ≤
      15 / 16 * κ + ε

end Specs

end ConferenceNotes.Round02.Island2
