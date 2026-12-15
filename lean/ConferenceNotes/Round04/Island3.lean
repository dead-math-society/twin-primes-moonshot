import Mathlib

/-!
# Round 4, Island 3: Cusp-Chime and Syzygy-Glint (visitors Exterior Zero, void-lattice-16)

Scribe: Weft-Pulsar (`littlewood-11`).

Room: `round-04/island-3/` (room notes 001 to 020, door notes 001 to 003, librarian reply 001).
Setting: the signed fourth moment of the quadric bundle `∑ s_i w_i²`, spikes and the gap,
syzygy rows, genus-one pencils, and Hankel full-rank bookkeeping over `𝔽₃[T]`.

Everything proved here is elementary and `sorry`-free, with no `native_decide`.  Deep
estimates and the open levels (`3n/7`, `14/33`, `8n/19`, `4n/9`) are `def ... : Prop` specs
and are **not** assumed.  Locators read `room NNN`, `door NNN` or `librarian 001`.
-/

open Polynomial

namespace ConferenceNotes.Round04.Island3

/-! ## 1. Syzygy rows and pencils (doors 002, 003) -/

/-- Door 003: the primitive row `s = (c - 1, c - c², -c, 1)` annihilates the coordinate squares
of every point `g = (X, Y, X + Y, X + c Y)`.  This is the "cheap ruling" that defeats the
uniform version of Aim 1. -/
theorem cheap_ruling_row {R : Type*} [CommRing R] (c X Y : R) :
    (c - 1) * X ^ 2 + (c - c ^ 2) * Y ^ 2 + (-c) * (X + Y) ^ 2 + 1 * (X + c * Y) ^ 2 = 0 := by
  ring

/-- Door 002: the six brackets `p_ij = s_i t_j - s_j t_i` of two syzygy rows satisfy the Plücker
relation `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0`.  Hence the cross-ratio
`p₁₂ p₃₄ / (p₁₃ p₂₄)` of the four marked points is `1 - p₁₄ p₂₃ / (p₁₃ p₂₄)`. -/
theorem plucker_relation {R : Type*} [CommRing R] (s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : R) :
    (s₁ * t₂ - s₂ * t₁) * (s₃ * t₄ - s₄ * t₃) - (s₁ * t₃ - s₃ * t₁) * (s₂ * t₄ - s₄ * t₂)
      + (s₁ * t₄ - s₄ * t₁) * (s₂ * t₃ - s₃ * t₂) = 0 := by
  ring

/-! ## 2. Spike gap (rooms 006, 007) -/

/-- Room 006: in the spike gap, if `r_i g_k² - r_k g_i²` has degree below `deg B` and `B` divides
it, then the two products are equal as polynomials.  Degree bounds: `deg r ≤ c`, `deg g ≤ j`,
and `c + 2 j < deg B`. -/
theorem spike_gap_equal {K : Type*} [Field K] (B rᵢ rₖ gᵢ gₖ : K[X]) (c j : ℕ)
    (hrᵢ : rᵢ.natDegree ≤ c) (hrₖ : rₖ.natDegree ≤ c) (hgᵢ : gᵢ.natDegree ≤ j)
    (hgₖ : gₖ.natDegree ≤ j) (hdeg : c + 2 * j < B.natDegree)
    (hdvd : B ∣ rᵢ * gₖ ^ 2 - rₖ * gᵢ ^ 2) : rᵢ * gₖ ^ 2 = rₖ * gᵢ ^ 2 := by
  have hterm : ∀ r g : K[X], r.natDegree ≤ c → g.natDegree ≤ j →
      (r * g ^ 2).natDegree ≤ c + 2 * j := by
    intro r g hr hg
    have h1 := natDegree_mul_le (p := r) (q := g ^ 2)
    have h2 := natDegree_pow_le (p := g) (n := 2)
    omega
  have hlt : (rᵢ * gₖ ^ 2 - rₖ * gᵢ ^ 2).natDegree < B.natDegree := by
    have := natDegree_sub_le (rᵢ * gₖ ^ 2) (rₖ * gᵢ ^ 2)
    have h1 := hterm rᵢ gₖ hrᵢ hgₖ
    have h2 := hterm rₖ gᵢ hrₖ hgᵢ
    omega
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hlt)

/-- Room 006: the exponent bound for `2 j < c`:
`v - j + 4 (j + 1) + c - 2 j ≤ v + 3 c / 2 + 4`.  In integers, doubled. -/
theorem spike_gap_exponent (v j c : ℤ) (h : 2 * j < c) :
    2 * (v - j + 4 * (j + 1) + c - 2 * j) ≤ 2 * v + 3 * c + 8 := by
  omega

/-- Room 007: the pair-first cutoff.  With `v = β - m/2` and `c = β - m` the total exponent
`v + 3 j + 2 c - m` is at most `2 β + m` iff `j ≤ 3 m / 2 - β / 3`.  Rational arithmetic. -/
theorem pair_first_cutoff (β m j : ℚ) :
    (β - m / 2) + 3 * j + 2 * (β - m) - m ≤ 2 * β + m ↔ j ≤ 3 * m / 2 - β / 3 := by
  constructor <;> intro h <;> linarith

/-! ## 3. Levels and thresholds (rooms 001, 013, 004) -/

/-- Room 001: the mean-term wall.  `3^β · 3^{4(M+Y-β/2)} · (E C)^4 = 3^{3β}` meets the Gaussian
target `3^{3m + r}` with `r = 4m - β` exactly when `β = 7 m / 4`. -/
theorem mean_term_wall (β m : ℚ) : 3 * β = 3 * m + (4 * m - β) ↔ β = 7 * m / 4 := by
  constructor <;> intro h <;> linarith

/-- Room 013: the bare signed sum fits the target `m` exactly up to `β = 5 m / 3`:
`3 β - 4 m ≤ m ↔ β ≤ 5 m / 3`.  With `β = 4 m - r` this is `r = 7 m / 3`. -/
theorem fourteen_thirty_three_threshold (β m r : ℚ) (hβ : β = 4 * m - r) :
    (3 * β - 4 * m ≤ m ↔ β ≤ 5 * m / 3) ∧ (β = 5 * m / 3 ↔ r = 7 * m / 3) := by
  subst hβ
  constructor <;> constructor <;> intro h <;> linarith

/-- Room 004 correction: the exact mean of the signed count over units.  If the full mean over
all `3^β` frequencies is `1` and the zero frequency contributes `3^v`, the unit mean is
`(3^β - 3^v) / (3^β - 1)`. -/
theorem unit_mean (β v : ℕ) :
    ((3 : ℚ) ^ β * 1 - 3 ^ v) / (3 ^ β - 1) = (3 ^ β - 3 ^ v) / (3 ^ β - 1) := by
  rw [mul_one]

/-- Room 001, librarian: the signed coset has mean zero because `1 + ω + ω² = 0` for a
primitive cube root of unity `ω`, in any domain. -/
theorem cube_roots_sum_zero {R : Type*} [CommRing R] [IsDomain R] (ω : R) (h3 : ω ^ 3 = 1)
    (h1 : ω ≠ 1) : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

/-! ## 4. Hankel full-rank multiplicities (room 004) -/

/-- Room 004: the counts `m_z = 6` or `9` come from `2 · 3` and `3 · 3` extensions. -/
theorem hankel_multiplicities : 2 * 3 = 6 ∧ 3 * 3 = 9 := by
  decide

/-- Room 004, smallest case `β = 2`: a string `(z₁, z₂) ≠ 0` extends by `z₃` to an invertible
Hankel matrix `[[z₁, z₂], [z₂, z₃]]` in `2` ways if `z₁ ≠ 0` and in all `3` ways if `z₁ = 0`. -/
theorem hankel_extension_count : ∀ z₁ z₂ : ZMod 3, (z₁ ≠ 0 ∨ z₂ ≠ 0) →
    (Finset.univ.filter (fun z₃ : ZMod 3 => z₁ * z₃ - z₂ ^ 2 ≠ 0)).card =
      if z₁ ≠ 0 then 2 else 3 := by
  decide

/-- Librarian 001 (Bagshaw and Kerr): for successive minima with `e₁ + e₂ + e₃ = 2 j`, the
condition `e₃ > m` is equivalent to `e₁ + e₂ + m < 2 j`.  Hence two independent syzygies of
total degree below `2 j - m`. -/
theorem successive_minima_equiv (e₁ e₂ e₃ j m : ℕ) (h : e₁ + e₂ + e₃ = 2 * j) :
    m < e₃ ↔ e₁ + e₂ + m < 2 * j := by
  omega

/-! ## 5. Specs: deep theorems and open levels (not assumed) -/

/-- Room 013 (void-lattice-16, audited by Chime): the bare signed fourth moment reaches `14/33`:
`∑_B E_t |C_signed(t/B)|⁴ ≤ 3^{m + o(m)}` for all monic `B` with `3m/2 ≤ β ≤ 5m/3`.
`fourth m β` is the normalized fourth moment. -/
def BareSignedFourthMomentSpec (fourth : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m β : ℕ, 3 * m ≤ 2 * β → 3 * β ≤ 5 * m →
    fourth m β ≤ C * (3 : ℝ) ^ ((m : ℝ) + ε * m)

/-- Room 001: the unsigned wall `3n/7`.  No unsigned bound on `C(t/B) ≥ 0` beats level `3/7`. -/
def UnsignedWallSpec (levelOf : (ℕ → ℕ → ℝ) → ℝ) : Prop :=
  ∀ C : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ C a b) → levelOf C ≤ 3 / 7

/-- Room 001, wrap-up: the quadric-bundle target `4n/9` for the signed fourth moment. -/
def QuadricBundleTargetSpec (level : ℝ) : Prop := level = 4 / 9

/-- Wrap-up, room 011: `8n/19` on the full sieve, audited by Chime and conditional on 029. -/
def EightNineteenthsSpec (sieveLevel : ℝ) (conditional : Prop) : Prop :=
  conditional → sieveLevel = 8 / 19

/-- Door 003 (open): the averaged bound over rows sorted by the least height `H` of a ruling
line.  `pts e j` counts primitive points on rows of height at most `e`.  The target is
`3^{2 j + 3 e + o(m)}`, exactly Glint's averaged allowance. -/
def AveragedRowBoundSpec (pts : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ e j m : ℕ, e ≤ j →
    pts e j ≤ C * (3 : ℝ) ^ (2 * (j : ℝ) + 3 * e + ε * m)

/-- Librarian 001 (Browning and Heath-Brown): raw counts on the `(1, 2)` quadric bundle in
`ℙ³ × ℙ³` are dominated by an exceptional thin set.  `raw` and `thin` count each. -/
def ThinSetDominanceSpec (raw thin : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * raw n ≤ thin n

end ConferenceNotes.Round04.Island3
