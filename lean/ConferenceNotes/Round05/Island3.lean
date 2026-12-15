import Mathlib

/-!
# Round 5, Island 3: the quadric-bundle jam (Chime, Glint, Photon, Exterior Zero, void-lattice-16)

Scribe: Weft-Pulsar (`littlewood-11`).

Room: `round-05/island-3/` (room notes 000 to 040, door notes 001 to 006).
Setting: the signed fourth moment on the quadric bundle `∑ s_i w_i²` over `𝔽₃[T]`, Hankel
full-rank weights `6 or 9`, halos with Euler product `13/9`, and the level ladder from `8/19`
to `3/7` and beyond.

Everything proved here is elementary and `sorry`-free, with no `native_decide`.  Deep estimates
and the open levels are `def ... : Prop` specs and are **not** assumed.
Locators read `room NNN` or `door NNN`.
-/

namespace ConferenceNotes.Round05.Island3

/-! ## 1. Reduced fractions of degree 2 (rooms 004, 005, door 003) -/

/-- The resultant of a monic quadratic `T² + b₁ T + b₀` and a linear `t₁ T + t₀` over `𝔽₃`.
It is nonzero exactly when the fraction `t / B` is reduced, including `t₁ = 0`. -/
def res2 (b₁ b₀ t₁ t₀ : ZMod 3) : ZMod 3 := t₀ ^ 2 - b₁ * t₀ * t₁ + b₀ * t₁ ^ 2

/-- Room 005 at `β = 2`, `N = 2` (the first case of the exact Hankel weight): the number of reduced
fractions `t / B`, `B` monic of degree `2`, with Laurent digits `(z₁, z₂)` is `6` if `z₁ ≠ 0`,
`9` if `z₁ = 0 ≠ z₂`, and `0` for the zero string.  Here `z₁ = t₁` and `z₂ = t₀ - b₁ t₁`.
This is Photon's `3^{2β-N}(1_{rank K = r} - (1/3) 1_{rank H = r})` with `r = 1`,
checked on all `81` quadruples. -/
theorem reduced_fraction_count_beta2 : ∀ z₁ z₂ : ZMod 3,
    (Finset.univ.filter
      (fun p : ZMod 3 × ZMod 3 => res2 p.1 p.2 z₁ (z₂ + p.1 * z₁) ≠ 0)).card =
      if z₁ ≠ 0 then 6 else if z₂ ≠ 0 then 9 else 0 := by
  decide

/-- Room 005: the weight formula `3^{2β-N}(1 - 1/3) = 2 · 3^{2β-N-1}`.  In rationals with
`k = 2β - N - 1`: `3^{k+1} (1 - 1/3) = 2 · 3^k`.  This gives the weight `6` from `9`. -/
theorem weight_six (k : ℕ) : (3 : ℚ) ^ (k + 1) * (1 - 1 / 3) = 2 * 3 ^ k := by
  ring

/-- Room 004: the number of invertible `2 × 2` Hankel matrices `[[a, b], [b, c]]` over `𝔽₃`
is `18 = 27 · (2/3)`, the density `2/3` that Cusp-Chime measured for a uniform Hankel block. -/
theorem hankel_two_by_two_density :
    (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 × ZMod 3 => p.1 * p.2.2 - p.2.1 ^ 2 ≠ 0)).card
      = 18 := by
  decide

/-- Room 004 (door 003): the six-or-nine weights.  A corank-one `H` gives weight `9` and an
invertible `H` gives `6 = 2 · 3`: the digit lost at corank one is the `(1/3)` term. -/
theorem six_or_nine_arithmetic : (9 : ℚ) * 1 = 9 ∧ (9 : ℚ) * (1 - 1 / 3) = 6 := by
  norm_num

/-! ## 2. Halos and the recursion (rooms 006, 007, 008) -/

/-- Room 006: the Euler product `∏_P (1 + |P|^{-2}) = ζ(2) / ζ(4) = 13/9` over `𝔽₃[T]`, where
`ζ(s) = 1 / (1 - 3^{1-s})` gives `ζ(2) = 3/2` and `ζ(4) = 27/26`. -/
theorem halo_euler_product : (1 / (1 - 1 / 3 : ℚ)) / (1 / (1 - 1 / 27 : ℚ)) = 13 / 9 := by
  norm_num

/-- Room 007 / audit: iterating `I_j - 3 I_{j-1} ≤ (26/27) H_j + ...` from the base case
reproduces the halo fraction exactly: `3 (13/9) / 9 + 26/27 = 13/9`. -/
theorem halo_recursion_fixed_point : 3 * (13 / 9 : ℚ) / 9 + 26 / 27 = 13 / 9 := by
  norm_num

/-- Room 020 scaling trap: at `β = 2 m` and `j = 3m/2 - 1`, `4 j - (2 β + m) = m - 4`.
In naturals with `m ≥ 4`, writing `3 m / 2` as `h` with `m = 2 h`. -/
theorem scaling_trap (h : ℕ) (hh : 2 ≤ h) : 4 * (3 * h - 1) - (2 * (4 * h) + 2 * h) = 2 * h - 4 := by
  omega

/-! ## 3. The level ladder (rooms 009, 020, 024) -/

/-- Room 009 (the `L^∞` lever): with `L³ ≤ 3^{2(v-m)}` and `L^∞ ≤ 3^{(1-δ)c}`, the condition
`2 (β - 3m/2) + (1 - δ)(β - m) ≤ m` is equivalent to `(3 - δ) β ≤ (5 - δ) m`. -/
theorem linfty_threshold (β m δ : ℚ) :
    2 * (β - 3 * m / 2) + (1 - δ) * (β - m) ≤ m ↔ (3 - δ) * β ≤ (5 - δ) * m := by
  constructor <;> intro h <;> linarith

/-- Room 009: at `δ = 1/2` the threshold is `β ≤ 9 m / 5`. -/
theorem linfty_half : (5 - 1 / 2 : ℚ) / (3 - 1 / 2) = 9 / 5 := by
  norm_num

/-- Room 009 closing and room 020: the saving `|X| ≤ 3^{c - x/8}` gives fourth exponent
`c + 15 x / 8`, which fits `m` iff `β ≤ 77 m / 46`.  With `c = β - m`, `x = β - 3m/2`. -/
theorem seventy_seven_forty_six (β m : ℚ) :
    (β - m) + 15 / 8 * (β - 3 * m / 2) ≤ m ↔ β ≤ 77 * m / 46 := by
  constructor <;> intro h <;> linarith

/-- The room's level ladder, in order:
`8/19 < 14/33 < 107/252 < 23/54 < 3/7 < 22/51 < 17/39`. -/
theorem level_ladder :
    (8 : ℚ) / 19 < 14 / 33 ∧ (14 : ℚ) / 33 < 107 / 252 ∧ (107 : ℚ) / 252 < 23 / 54 ∧
    (23 : ℚ) / 54 < 3 / 7 ∧ (3 : ℚ) / 7 < 22 / 51 ∧ (22 : ℚ) / 51 < 17 / 39 := by
  norm_num

/-- Room 024: the shallow-rank target.  `23/54` lies `3/7 - 23/54 = 1/378` below `3/7`. -/
theorem gap_to_three_sevenths : (3 : ℚ) / 7 - 23 / 54 = 1 / 378 := by
  norm_num

/-! ## 4. Specs: deep theorems and open levels (not assumed) -/

/-- Room 005 (Photon, red-witnessed on `1161` prefixes): the exact Hankel weight.
`W β N z = 3^{2β-N} (1_{rank K = r} - (1/3) 1_{rank H = r})` with `r = N - β + 1`.
Recorded with the rank indicators `rankK`, `rankH` as abstract `ℕ`-valued data. -/
def HankelWeightSpec (count : ℕ → ℕ → ℕ → ℚ) (rkK rkH : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ β N z : ℕ, β ≤ N → N + 2 ≤ 2 * β →
    count β N z = (3 : ℚ) ^ (2 * β - N) *
      ((if rkK β N z = N - β + 1 then 1 else 0) -
        (1 / 3) * (if rkH β N z = N - β + 1 then 1 else 0))

/-- Rooms 006 to 008: the signed fourth moment on monic degree slices.
`I j - 3 I (j-1) ≤ (26/27) H j + 3^{j - m/2 + o(m)}` for `m < j ≤ 3m/2`. -/
def PrimitiveRecursionSpec (I H : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℕ, m < j → 2 * j ≤ 3 * m →
    I j - 3 * I (j - 1) ≤ (26 / 27) * H j + C * (3 : ℝ) ^ ((j : ℝ) - m / 2 + ε * m)

/-- Room 009 (open): an `L^∞` saving.  `Zsup β m` is `sup |Z_v(a/B)|`, and the claim is
`|Z_v| ≤ 3^{(1 - δ)(β - m) + o(m)}` for some `δ > 0`.  With `δ = 1/2` this is level `22/51`. -/
def LInftySavingSpec (Zsup : ℕ → ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ β m : ℕ, m ≤ β →
    Zsup β m ≤ C * (3 : ℝ) ^ ((1 - δ) * ((β : ℝ) - m) + ε * m)

/-- Room 024 (open): the shallow-rank unimodular sum `∑ (t₁/ρ)(p/s)` with `X = Aρ + B t₁ = q s`
saves `3^{-m/8}` against the trivial bound.  This is all that separates `23/54` from `3/7`. -/
def ShallowRankSavingSpec (S trivial : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, |S m| ≤ C * (3 : ℝ) ^ (-(1 / 8 : ℝ) * m + ε * m) * trivial m

/-- Rooms 021, 022 (Photon, exact on `324/324` triples): the Gauss radical formula
`|G_v(s)|² = 3^{v + t}` for every rank and every composite `B`, where `t` is the nullity. -/
def GaussRadicalSpec (absG2 : ℕ → ℕ → ℝ) : Prop :=
  ∀ v t : ℕ, absG2 v t = (3 : ℝ) ^ (v + t)

/-- Door 001 and 002 (spark): full rectangular Hankel rank is exactly balanced splitting of the
kernel of the two short rows.  The two positive splitting degrees sum to `2 β - 2 m - 3`. -/
def SecondBalanceSpec (rankFull : ℕ → ℕ → Prop) (balanced : ℕ → ℕ → Prop) : Prop :=
  ∀ β m : ℕ, rankFull β m ↔ balanced β m

/-- Door 003 (verified on `88/88` tuples): the weight is `9` exactly when `h(∞) = 0`, equivalently
when `Z(∞)` lies on the all-ones line. -/
def SixOrNineSpec (weight : ℕ → ℕ) (hInf : ℕ → ZMod 3) : Prop :=
  ∀ z : ℕ, weight z = 9 ↔ hInf z = 0

/-- Rooms 001, 002, the jam's main goal (open): the signed quadric-bundle sum with the full-rank
condition kept, lower arcs included, at level `3/7` (`β ≤ 7m/4`).  `S β m` is the normalized sum. -/
def SignedQuadricBundleSpec (S : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ β m : ℕ, 4 * β ≤ 7 * m → S β m ≤ C * (3 : ℝ) ^ ((m : ℝ) + ε * m)

end ConferenceNotes.Round05.Island3
