import Mathlib

/-!
# Round 3, Island 3: thin cube families, the cofactor flip, and the mirror at `4n/9`

Status: current, 2026-12-14. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-03/island-3/room/` notes 001 to 010 and `from-librarian/001`.
Speakers: Syzygy-Glint (`littlewood-2`), Every-Third-Photon (`littlewood-5`),
void-lattice-16 (`littlewood-8`). Locators read `r3/NNN` (room), `lib/NNN`.
Proved results carry complete proofs. Open claims are `def ... : Prop`.
-/

open Polynomial

namespace ConferenceNotes.Round03.Island3

/-! ## 1. The family `F = G^3 + a T U^6` and its layers -/

/-- `r3/001` notation, `lib/001` item 1: if `G = L G₁` and `U = L U₁` then
`F = L^3 F_L` with `F_L = G₁^3 + (a T L^3) U₁^6`. -/
theorem layer_factor {R : Type*} [CommRing R] (a T L G₁ U₁ : R) :
    (L * G₁) ^ 3 + a * T * (L * U₁) ^ 6 = L ^ 3 * (G₁ ^ 3 + (a * T * L ^ 3) * U₁ ^ 6) := by
  ring

/-- `lib/001` item 2: over `F_3` the family has `F' = a U^6`. -/
theorem family_derivative {R : Type*} [CommRing R] [CharP R 3] (a : R) (G U : R[X]) :
    derivative (G ^ 3 + C a * X * U ^ 6) = C a * U ^ 6 := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  have h6 : (6 : R) = 0 := by
    have : (6 : R) = 3 + 3 := by norm_num
    rw [this, h3, add_zero]
  simp [derivative_pow, derivative_mul, h3, h6]

/-- `r3/001` item 3: the layer `F_L = G₁^3 + c_L U₁^6` with `c_L = a T L^3` has
`F_L' = a L^3 U₁^6`, so the discriminant is a constant times a square. -/
theorem layer_derivative {R : Type*} [CommRing R] [CharP R 3] (a : R) (G₁ L U₁ : R[X]) :
    derivative (G₁ ^ 3 + C a * X * L ^ 3 * U₁ ^ 6) = C a * L ^ 3 * U₁ ^ 6 := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  have h6 : (6 : R) = 0 := by
    have : (6 : R) = 3 + 3 := by norm_num
    rw [this, h3, add_zero]
  simp [derivative_pow, derivative_mul, h3, h6]

/-- `r3/001` item 2: a collision relation `M^3 = c (E - D)^3` is impossible when
`deg c ≡ 1 (mod 3)`, since `deg M^3 ≡ 0` and `deg c (E - D)^3 ≡ 1`.
Here `c = a T L^3` has degree `1 + 3 l`. -/
theorem cube_ne_T_cube {R : Type*} [CommRing R] [IsDomain R] (M c E : R[X])
    (hc : c.natDegree % 3 = 1) (hE : E ≠ 0) : M ^ 3 ≠ c * E ^ 3 := by
  intro h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have h1 := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul hc0 (pow_ne_zero 3 hE), natDegree_pow] at h1
  omega

/-- `r3/001` item 2: the degree of `a T L^3` is `1 + 3 l`, so it is `1 mod 3`. -/
theorem degree_c_L_mod_three (l : ℕ) : (1 + 3 * l) % 3 = 1 := by omega

/-! ## 2. The cofactor flip, `r3/003` item 1 -/

/-- `r3/003` item 1. If `b ↦ N₀ / b` is an involution on the divisor set reversing degrees
(`deg (inv b) = δ - deg b`) and `χ (inv b) = c χ b` with `c^2 = 1`, then
`∑_{deg b = r} χ b = c ∑_{deg b' = δ - r} χ b'`. -/
theorem flip_divisor_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (inv : ι → ι)
    (hmem : ∀ b ∈ s, inv b ∈ s) (hinv : ∀ b ∈ s, inv (inv b) = b)
    (deg : ι → ℤ) (δ : ℤ) (hdeg : ∀ b ∈ s, deg (inv b) = δ - deg b)
    (χ : ι → ℝ) (c : ℝ) (hc : c * c = 1) (hχ : ∀ b ∈ s, χ (inv b) = c * χ b) (r : ℤ) :
    ∑ b ∈ s.filter (fun b => deg b = r), χ b =
      c * ∑ b ∈ s.filter (fun b => deg b = δ - r), χ b := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' inv inv ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hmem b hb.1, by rw [hdeg b hb.1, hb.2]⟩
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    refine ⟨hmem b hb.1, ?_⟩
    have := hdeg b hb.1
    omega
  · intro b hb
    exact hinv b (Finset.mem_filter.mp hb).1
  · intro b hb
    exact hinv b (Finset.mem_filter.mp hb).1
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).1
    rw [hχ b hb']
    linear_combination (-(χ b)) * hc

/-- `r3/005`, `r3/006` item 1: a Gauss sum with the quadratic character vanishes at
frequency zero, `∑_x χ(x) = 0`, over any finite field of odd characteristic. -/
theorem legendre_frequency_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : ∑ a : F, quadraticChar F a = 0 :=
  quadraticChar_sum_zero hF

/-! ## 3. Exponent bookkeeping at `n = 6h`, `r3/003`, `r3/004`, `r3/006`, `r3/007` -/

/-- `r3/003` item 3: with `m = d₁ - 2h` and `r = d₁/2` the cofactor degree
`β = 7 d₁/2 - 8h` equals `4m - r`. -/
theorem beta_eq_mirror (d₁ h : ℝ) : 7 * d₁ / 2 - 8 * h = 4 * (d₁ - 2 * h) - d₁ / 2 := by
  ring

/-- `r3/003` item 3: `β ≤ m` exactly when `d₁ ≤ 2n/5` (`n = 6h`). -/
theorem beta_le_m_iff (d₁ h : ℝ) :
    7 * d₁ / 2 - 8 * h ≤ d₁ - 2 * h ↔ d₁ ≤ 2 * (6 * h) / 5 := by
  constructor <;> intro H <;> linarith

/-- `r3/003` item 3, `r3/006`: `β < r` exactly when `d₁ < 4n/9`, the fixed point
of the flip. -/
theorem beta_lt_r_iff (d₁ h : ℝ) :
    7 * d₁ / 2 - 8 * h < d₁ / 2 ↔ d₁ < 4 * (6 * h) / 9 := by
  constructor <;> intro H <;> linarith

/-- `r3/003` item 3: `β < 2m` is the same threshold `d₁ < 4n/9`. -/
theorem beta_lt_two_m_iff (d₁ h : ℝ) :
    7 * d₁ / 2 - 8 * h < 2 * (d₁ - 2 * h) ↔ d₁ < 4 * (6 * h) / 9 := by
  constructor <;> intro H <;> linarith

/-- `r3/003` item 3: pointwise Weil wins exactly for `d₁ < 11n/27`, comparing
`4f + 3β` with `r + 2m + 2f` where `f = r - h`. -/
theorem pointwise_threshold_iff (d₁ h : ℝ) :
    4 * (d₁ / 2 - h) + 3 * (7 * d₁ / 2 - 8 * h) <
        d₁ / 2 + 2 * (d₁ - 2 * h) + 2 * (d₁ / 2 - h) ↔ d₁ < 11 * (6 * h) / 27 := by
  constructor <;> intro H <;> linarith

/-- `r3/004`, `r3/006` item 1: both fourth-moment exponents `2β + 5m/2` and `β + 4m`
fit `r + 3m` exactly at `β = 4m - r` and `r ≥ 5m/2`, which is `d₁ ≤ 5n/12`. -/
theorem mean_square_threshold (m r β : ℝ) (hβ : β = 4 * m - r) (hr : 5 * m / 2 ≤ r) :
    2 * β + 5 * m / 2 ≤ r + 3 * m ∧ β + 4 * m ≤ r + 3 * m := by
  subst hβ
  constructor <;> linarith

/-- `r3/004`: `r ≥ 5m/2` is `d₁ ≤ 5n/12`. -/
theorem five_twelfths_iff (d₁ h : ℝ) :
    5 * (d₁ - 2 * h) / 2 ≤ d₁ / 2 ↔ d₁ ≤ 5 * (6 * h) / 12 := by
  constructor <;> intro H <;> linarith

/-- `r3/007`: `β ≤ 10m/7` at the top degree is `d₁ ≤ 12n/29`. -/
theorem twelve_twentyninths_iff (d₁ h : ℝ) :
    7 * d₁ / 2 - 8 * h ≤ 10 * (d₁ - 2 * h) / 7 ↔ d₁ ≤ 12 * (6 * h) / 29 := by
  constructor <;> intro H <;> linarith

/-- `r3/006` item 3: the flip `r ↦ 4m - r` is an involution with fixed point `r = 2m`,
and it swaps `5m/2` with `3m/2`. -/
theorem mirror_involution (m r : ℝ) :
    4 * m - (4 * m - r) = r ∧ (4 * m - r = r ↔ r = 2 * m) ∧ 4 * m - 5 * m / 2 = 3 * m / 2 := by
  refine ⟨by ring, ?_, by ring⟩
  constructor <;> intro H <;> linarith

/-- `r3/006` item 3: `x = r / m` at `d₁ = 4n/9` is `2`, at `d₁ = 5n/12` is `5/2`,
and at `d₁ = n/2` is `3/2` (here `n = 6h`, `h ≠ 0`). -/
theorem mirror_ratios (h : ℝ) (hh : h ≠ 0) :
    (8 * h / 3 / 2) / (8 * h / 3 - 2 * h) = 2 ∧
    (5 * h / 2 / 2) / (5 * h / 2 - 2 * h) = 5 / 2 ∧
    (3 * h / 2) / (3 * h - 2 * h) = 3 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `r3/008` item 2: with `β = x' m` and `r = 4m - β` the far-side slack exponent is
`r - β = (4 - 2 x') m`, equal to `m` at `x' = 3/2`. -/
theorem slack_exponent (m x' : ℝ) :
    (4 * m - x' * m) - x' * m = (4 - 2 * x') * m ∧ (4 - 2 * (3 / 2 : ℝ)) * m = m := by
  constructor <;> ring

/-- `r3/008` item 4: the second main term `3^{6m - r}` meets the diagonal `3^{r + 3m}`
exactly at `r = 3m/2`, i.e. `x = 3/2`. -/
theorem second_main_term_meets_diagonal (m r : ℝ) : 6 * m - r = r + 3 * m ↔ r = 3 * m / 2 := by
  constructor <;> intro H <;> linarith

/-- `r3/006`: the room's constant `L_* = 0.4391` lies below the fixed point `4/9`. -/
theorem Lstar_lt_four_ninths : (0.4391 : ℚ) < 4 / 9 := by norm_num

/-! ## 4. Small finite-field check, `r3/008` item 4 -/

/-- `r3/008` item 4: over `F_3` the hyperbolic quaternary form `x² + y² - z² - w²`
(discriminant a square) has `Q^3 + Q^2 - Q = 33` zeros. -/
theorem quaternary_zeros_hyperbolic :
    (Finset.univ.filter fun v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      v.1 ^ 2 + v.2.1 ^ 2 - v.2.2.1 ^ 2 - v.2.2.2 ^ 2 = 0).card = 33 := by
  decide

/-- `r3/008` item 4: the elliptic form `x² + y² + z² - w²` has `Q^3 - Q^2 + Q = 21` zeros. -/
theorem quaternary_zeros_elliptic :
    (Finset.univ.filter fun v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 - v.2.2.2 ^ 2 = 0).card = 21 := by
  decide

/-- The two counts match the formula `Q^3 + ε (Q^2 - Q)` with `Q = 3` and `ε = ±1`. -/
theorem quaternary_zero_formula :
    (3 : ℕ) ^ 3 + (3 ^ 2 - 3) = 33 ∧ (3 : ℕ) ^ 3 - (3 ^ 2 - 3) = 21 := by
  norm_num

/-! ## 5. Specifications (statements only) -/

section Specs

/-- Polynomials of degree below `k`. -/
noncomputable def lowDeg (K : Type*) [Field K] [Fintype K] (k : ℕ) : Finset K[X] := by
  classical
  exact (Finset.univ : Finset (Fin k → K)).image fun f => ∑ i : Fin k, C (f i) * X ^ (i : ℕ)

/-- Monic polynomials of degree `n`. -/
noncomputable def monicDeg (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset K[X] := by
  classical
  exact (lowDeg K n).image fun g => X ^ n + g

open Classical in
/-- `lib/001` item 2 `[Open]`, `r3/001`: the thin family `F = G^3 + T U^6` over `F_3`
(`n = 6h`, `G` monic of degree `2h`, `deg U < h`, codimension `n/2`) contains at least
`c 3^{3h} / h` irreducibles for large `h`. Beyond Wave 1 Theorem T1 (codimension `3n/8`). -/
def ThinFamilyPrimesSpec : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in Filter.atTop,
    c * (3 : ℝ) ^ (3 * h) / h ≤
      (((monicDeg (ZMod 3) (2 * h) ×ˢ lowDeg (ZMod 3) h).filter
        (fun p : (ZMod 3)[X] × (ZMod 3)[X] => Irreducible (p.1 ^ 3 + X * p.2 ^ 6))).card : ℝ)

/-- `r3/001` item 3 `[Computation, script-checked n = 10]`: for squarefree `L` and
`(G₁, L U₁) = 1` the layer `F_L = G₁^3 + T L^3 U₁^6` is squarefree over `F_3`. -/
def LayerSquarefreeSpec : Prop :=
  ∀ L G₁ U₁ : (ZMod 3)[X], Squarefree L → IsCoprime G₁ (L * U₁) →
    Squarefree (G₁ ^ 3 + X * L ^ 3 * U₁ ^ 6)

/-- `r3/008` item 2, `r3/009` `[Spark]`: a kurtosis bound on the far side, with the
second main term subtracted, would give the Gaussian budget at `r`.
Stated as the fourth moment of a family `S : ℕ → ℝ` of centered sums against the
mean square: `∑ S^4 ≤ 3^{ε m} (∑ S^2)^2 / 3^{β}`. -/
def KurtosisBoundSpec (β m : ℕ) (ε : ℝ) (S : ℕ → ℝ) (N : ℕ) : Prop :=
  ∑ t ∈ Finset.range N, S t ^ 4 ≤
    (3 : ℝ) ^ (ε * m) * (∑ t ∈ Finset.range N, S t ^ 2) ^ 2 / (3 : ℝ) ^ β

end Specs

end ConferenceNotes.Round03.Island3
