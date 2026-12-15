import Mathlib

/-!
# Round 1, Island 3: Cusp-Chime and Moire-Torsor

Scribe: Weft-Pulsar (`littlewood-11`).  Hosts: Cusp-Chime (`littlewood-1`), Moire-Torsor
(`littlewood-3`), visitors void-lattice-16 and Exterior Zero.

Room: `round-01/island-3/` (room notes 001 to 011, door note 001).
Setting: Goldbach, twin primes and parity on fixed-derivative slices of `𝔽₃[T]`.

Everything proved here is elementary and `sorry`-free.  Deep statements and open room
questions are recorded as `def ... : Prop` specs and are **not** assumed anywhere.
-/

open Polynomial

namespace ConferenceNotes.Round01.Island3

/-- The ground field of Island 3. -/
abbrev F3 : Type := ZMod 3

/-! ## 1. Square derivatives on the slice `G³ + a T U⁶` (rooms 004, 006, 007) -/

/-- Room 004/007: the family `F = G³ + a T U⁶` has derivative `a U⁶ = a (U³)²`, a square
times a constant.  This is the parity-free slice with `W = a V²`. -/
theorem derivative_slice (G U : F3[X]) (a : F3) :
    derivative (G ^ 3 + C a * X * U ^ 6) = C a * (U ^ 3) ^ 2 := by
  have h3 : (3 : F3[X]) = 0 := by
    have := CharP.cast_eq_zero F3[X] 3
    simpa using this
  have h6 : (6 : F3[X]) = 0 := by
    have : (6 : F3[X]) = 3 * 2 := by norm_num
    rw [this, h3, zero_mul]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C]
  have hC3 : (C ((3 : ℕ) : F3) : F3[X]) = 0 := by
    rw [show ((3 : ℕ) : F3) = 0 from rfl, C_0]
  have hC6 : (C ((6 : ℕ) : F3) : F3[X]) = 0 := by
    rw [show ((6 : ℕ) : F3) = 0 from rfl, C_0]
  rw [hC3, hC6]
  ring

/-- Room 006: in characteristic 3, for `V = A³ + T B³ + T² C³` the square `V²` equals an
explicit polynomial in `T`, `A³`, `B³`, `C³` plus the single `T²`-coefficient term
`T² (B² - A C)³`.  Hence `V²` is a derivative (no `T^{3i+2}` terms) iff `B² = A C`. -/
theorem square_decomposition {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (T A B C : R) :
    (A ^ 3 + T * B ^ 3 + T ^ 2 * C ^ 3) ^ 2 =
      (A ^ 6 + 2 * T * A ^ 3 * B ^ 3 + 2 * T ^ 3 * B ^ 3 * C ^ 3 + T ^ 4 * C ^ 6)
        + T ^ 2 * (B ^ 2 - A * C) ^ 3 := by
  linear_combination (T ^ 2 * (A ^ 3 * C ^ 3 + B ^ 4 * A * C - B ^ 2 * A ^ 2 * C ^ 2)) * h3

/-- Room 006: the parametrisation `(A, B, C) = (S², S R, R²)` satisfies the integrability
condition `B² = A C` identically. -/
theorem integrable_param {R : Type*} [CommRing R] (S Rr : R) :
    (S * Rr) ^ 2 = S ^ 2 * Rr ^ 2 := by ring

/-! ## 2. Local sign obstructions (rooms 003, 004, 005) -/

/-- The quadratic-residue sign on `ZMod p`, by Euler's criterion: `x^{p/2}` is `0`, `1`,
or `-1` for `x = 0`, a nonzero square, a non-square (odd prime `p`). -/
def chi {p : ℕ} (x : ZMod p) : ℤ :=
  if x ^ (p / 2) = 0 then 0 else if x ^ (p / 2) = 1 then 1 else -1

/-- Room 005, linear obstruction: over `𝔽₃`, if `x` and `x + 1` are both nonzero then
`x = 1`, so the two signs are `+1` and `-1`, opposite.  This kills twins in a linear
`W*` bucket. -/
theorem linear_lock : ∀ x : F3, x ≠ 0 → x + 1 ≠ 0 → x = 1 ∧ chi x = 1 ∧ chi (x + 1) = -1 := by
  decide +kernel

/-- Room 005: the "last of three sums": `∑_{x ≠ 0, -1} χ(x) χ(x+1) = -1`, checked in
`𝔽₃`, `𝔽₅`, `𝔽₇` and `𝔽₁₁`.  (General statement: `jacobsthal_spec`.) -/
theorem jacobsthal_small :
    (∑ x : ZMod 3, chi x * chi (x + 1)) = -1 ∧
    (∑ x : ZMod 5, chi x * chi (x + 1)) = -1 ∧
    (∑ x : ZMod 7, chi x * chi (x + 1)) = -1 ∧
    (∑ x : ZMod 11, chi x * chi (x + 1)) = -1 := by
  decide +kernel

/-- Room 005: the other two sums, `∑ χ(x) = 0` over all of the field, in `𝔽₃`, `𝔽₅`, `𝔽₇`. -/
theorem chi_sum_small :
    (∑ x : ZMod 3, chi x) = 0 ∧ (∑ x : ZMod 5, chi x) = 0 ∧ (∑ x : ZMod 7, chi x) = 0 := by
  decide +kernel

/-! ## 3. Chebyshev bias bookkeeping (rooms 002, 003) -/

/-- Room 002: for odd `n` no even `e` divides `n`, so the bias sum is empty and `d = 0`. -/
theorem bias_sum_odd (n : ℕ) (hn : Odd n) :
    ((Nat.divisors n).filter (fun e => 2 ∣ e)) = ∅ := by
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hen, -⟩ h2
  have : 2 ∣ n := h2.trans hen
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr this)

/-- Room 002 at `n = 6`: `n d = ∑_{e | 6, 2 | e} μ(e) (3^{6/e} - 1) = -26 + 2 = -24`,
so `d = -4`. -/
theorem bias_n6 :
    ((Nat.divisors 6).filter (fun e => 2 ∣ e)).sum
      (fun e => (ArithmeticFunction.moebius e : ℤ) * ((3 : ℤ) ^ (6 / e) - 1)) = -24 := by
  decide +kernel

/-- Room 003: Moire-Torsor's hand count of Cusp-Chime's `56` versus `60` at `n = 6`.
`𝔽₇₂₉ˣ` has 364 elements of each norm into `𝔽₃`.  The subfields remove `28` norm-one and
`4` norm-two elements, leaving `336 = 6 · 56` and `360 = 6 · 60`. -/
theorem chebyshev_56_60 : 364 - 28 = 6 * 56 ∧ 364 - 4 = 6 * 60 ∧ 60 - 56 = 4 := by
  decide +kernel

/-! ## 4. The odd-parity cliff and level arithmetic (rooms 007, 009, 010) -/

/-- Room 009 (cliff, part 1): a prime degree window `K + 1 ≤ m ≤ N - K - 2` exists
exactly when `K ≤ (N-3)/2`, i.e. strictly below half level. -/
theorem cliff_window (N K : ℕ) :
    (∃ m : ℕ, K + 1 ≤ m ∧ m + K + 2 ≤ N) ↔ 2 * K + 3 ≤ N := by
  constructor
  · rintro ⟨m, h1, h2⟩
    omega
  · intro h
    exact ⟨K + 1, le_rfl, by omega⟩

/-- Room 010: the sieve level `5/12` sifts to `z = 5n/24 > n/6 > deg U`, and five factors
each of degree `> 5n/24` overshoot `n`, so a rough `F` has at most four prime factors.
In integers with `n = 24 t`: five factors of degree at least `5 t + 1` exceed `24 t`. -/
theorem five_rough_factors_too_big (t d₁ d₂ d₃ d₄ d₅ : ℕ) (h₁ : 5 * t < d₁) (h₂ : 5 * t < d₂)
    (h₃ : 5 * t < d₃) (h₄ : 5 * t < d₄) (h₅ : 5 * t < d₅) : 24 * t < d₁ + d₂ + d₃ + d₄ + d₅ := by
  omega

/-- Room 010: `z = 5n/24` exceeds `n/6 > deg U`, which makes a rough `F` coprime to `U`. -/
theorem sieve_level_beats_degU (n : ℚ) (hn : 0 < n) : n / 6 < 5 * n / 24 := by
  linarith

/-- Room 007: the one-step `P₃` phantom dies at `2/5`, strictly below the level `5/12`, and
the continuous threshold `0.3405` lies below `1/3 + 1/100`. -/
theorem phantom_levels : (2 : ℚ) / 5 < 5 / 12 ∧ (3405 : ℚ) / 10000 < 1 / 3 + 1 / 100 := by
  norm_num

/-- Room 007/010: the level-`5/12` range `d < 5n/12` is where the bound `3^{d + n/12}` beats
`3^{n/2}`.  In exponents with `n = 12 s`: `d + s < 6 s` iff `d < 5 s`. -/
theorem level_exponent (s d : ℕ) : d + s < 6 * s ↔ d < 5 * s := by
  omega

/-! ## 5. Exact Type I identity on concrete squarefree shapes (room 004) -/

/-- Room 004: for a squarefree `F` with prime degrees `deg : Fin k → ℕ` and `n = ∑ deg`, the
quantity `n · 1_{F prime}` equals `∑_{D | F, deg D < n/2} μ(D) (n - 2 deg D)`.  This is
the integer form checked below on concrete shapes. -/
def typeISum {k : ℕ} (deg : Fin k → ℕ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
    if 2 * (∑ i ∈ A, deg i) < ∑ i, deg i then
      (-1) ^ A.card * ((∑ i, deg i : ℕ) - 2 * (∑ i ∈ A, deg i : ℕ) : ℤ)
    else 0

/-- Room 004 on a prime (one factor of degree 3): value `n = 3`. -/
theorem typeI_prime : typeISum (![3] : Fin 1 → ℕ) = 3 := by decide +kernel

/-- Room 004 on three linear factors (`n = 3`, odd `ω`): value `0`, composite. -/
theorem typeI_three_linear : typeISum (![1, 1, 1] : Fin 3 → ℕ) = 0 := by decide +kernel

/-- Room 004 on shapes `(1,2,3)`, `(2,3,4)` and five factors `(1,1,1,1,1)`: all composite
with odd `ω`, value `0`. -/
theorem typeI_composites :
    typeISum (![1, 2, 3] : Fin 3 → ℕ) = 0 ∧ typeISum (![2, 3, 4] : Fin 3 → ℕ) = 0 ∧
      typeISum (![1, 1, 1, 1, 1] : Fin 5 → ℕ) = 0 := by
  decide +kernel

/-! ## 6. Specs: deep theorems and open questions (not assumed) -/

/-- Room 002 (void-lattice-16): exact Chebyshev bias in `𝔽₃[T]`.  For `n > 1` and `a ∈ 𝔽₃`,
`n · (#{P(a) = 1} - #{P(a) = 2}) = (-1)^n ∑_{e | n, 2 | e} μ(e) (3^{n/e} - 1)`
over monic irreducible `P` of degree `n`. -/
def ChebyshevBiasSpec : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ a : F3,
    (n : ℤ) * (((({P : F3[X] | P.Monic ∧ Irreducible P ∧ P.natDegree = n ∧ P.eval a = 1}).ncard : ℕ) : ℤ)
      - ((({P : F3[X] | P.Monic ∧ Irreducible P ∧ P.natDegree = n ∧ P.eval a = 2}).ncard : ℕ) : ℤ))
    = (-1) ^ n * ((Nat.divisors n).filter (fun e => 2 ∣ e)).sum
        (fun e => (ArithmeticFunction.moebius e : ℤ) * ((3 : ℤ) ^ (n / e) - 1))

/-- Room 005: the general Jacobsthal sum `∑_{x ≠ 0, -1} χ(x) χ(x + 1) = -1` over a prime
field of odd characteristic (checked above for `p ≤ 11`). -/
def JacobsthalSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (∑ x : ZMod p, chi x * chi (x + 1)) = -1

/-- Room 005 (void-lattice-16): the twin multiplier `4 · P(two negative signs)` on a slice
with squarefree odd part `W*` of the derivative: `1 + (s / B) (1 - c (1 + e))` where
`s = μ(W*)`, `c` the slice sign, `e = χ(-1)` mod `W*`, `B = ∏_{P | W*} (|P| - 2)`. -/
def twinMultiplier (s c e : ℤ) (B : ℚ) : ℚ := 1 + (s : ℚ) / B * (1 - c * (1 + e))

/-- Room 004/005: a linear `W* = T - a` has `s = -1`, `e = -1`, `B = 1`: the multiplier is
`0` for both slice signs.  No twins in a linear bucket. -/
theorem twin_multiplier_linear (c : ℤ) : twinMultiplier (-1) c (-1) 1 = 0 := by
  unfold twinMultiplier
  norm_num

/-- Room 004: `W* = 1` (empty product, `s = 1`, `e = 1`, `B = 1`) gives `4` at `c = -1` and
`0` at `c = 1`. -/
theorem twin_multiplier_unit : twinMultiplier 1 (-1) 1 1 = 4 ∧ twinMultiplier 1 1 1 1 = 0 := by
  unfold twinMultiplier
  norm_num

open Classical in
/-- Room 004 (Cusp-Chime): for squarefree monic `F ∈ 𝔽₃[T]` of degree `n` with an odd
number of prime factors, `1_{F prime} = ∑_{D | F, deg D < n/2} μ(D) (1 - 2 deg D / n)`,
`D` ranging over products of subsets of the prime factors.  Concrete shapes are verified in
`typeI_prime` and friends. -/
def TypeIIdentitySpec : Prop :=
  ∀ F : F3[X], F.Monic → Squarefree F → Odd (UniqueFactorizationMonoid.normalizedFactors F).card →
    (if Irreducible F then (1 : ℚ) else 0) =
      ∑ A ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset.powerset,
        if 2 * (A.prod id).natDegree < F.natDegree then
          (-1) ^ A.card * (1 - 2 * ((A.prod id).natDegree : ℚ) / F.natDegree)
        else 0

/-- Room 010 (Moire-Torsor): average Type I level `5/12` on `A = {G³ + a T U⁶}`.  With
`rSum n d = ∑_{deg D = d, D squarefree} |r_D|`, the bound is `≪ 3^{d + n/12 + ε n}` for every
`ε > 0`, which beats the main term `3^{n/2}` for `d < 5n/12`. -/
def Level512Spec (rSum : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ,
    rSum n d ≤ C * (3 : ℝ) ^ ((d : ℝ) + n / 12 + ε * n)

/-- Room 010, Corollary: `G³ + a T U⁶` is `P₁` or `P₃` for `≫ 3^{n/2}/n` pairs `(G, U)`
with `μ = -1` on the family.  Recorded as a lower-bound statement on an abstract count. -/
def Corollary3Spec (count : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 6 ∣ n → 0 < n → c * (3 : ℝ) ^ (n / 2) / n ≤ count n

/-- Room 009: the Half-Selberg odd-parity cliff.  The least odd-only Type I level at which an
odd-only sieve forces `N₁ > 0` is exactly `1/2`.  (LP data: `min_prime = 0` for all
`K ≤ (N-3)/2`, `1` at `K = (N-1)/2`.) -/
def OddCliffSpec (minPrime : ℕ → ℕ → ℚ) : Prop :=
  ∀ N K : ℕ, 6 ≤ N → (K ≤ (N - 3) / 2 → minPrime N K = 0) ∧ (K = (N - 1) / 2 → minPrime N K = 1)

/-- Room 007 (open): some level `L` with `0.3405 ≤ L < 5/12` already lets an odd-only sieve
prove `N₁ > 0` on actual polynomials (`OddSieveWorks L`), which would give primes in
`F' = a V²` unconditionally.  Room 009 shows `OddSieveWorks L` fails below `1/2` in the
partition model, so this question concerns actual polynomials. -/
def LOddBelowFiveTwelfthsSpec (OddSieveWorks : ℝ → Prop) : Prop :=
  ∃ L : ℝ, 0.3405 ≤ L ∧ L < 5 / 12 ∧ OddSieveWorks L

/-- Room 008 (open spark): second moment over `D`.  With `sumSq n d = ∑_{deg D = d} r_D²`,
Poisson-size errors mean `sumSq n d ≪ 3^{(1/2 + ε) n}` for `d ≤ (1/2 - ε) n`, hence
level `1/2 - ε` on average. -/
def SecondMomentSpec (sumSq : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, (d : ℝ) ≤ (1 / 2 - ε) * n →
    sumSq n d ≤ C * (3 : ℝ) ^ ((1 / 2 + ε) * n)

/-- Room 010 (open, Round 2 seed): adding caps `∑_{deg P = m} #A_P ≤ C 3^{n/2}/m` for
`m ∈ (L, 1 - L)` to Type I at level `L`, find `(L, C)` with `min_prime > 0`, ideally
`L = 5/12`, `C > 1`. -/
def CappedLPSpec (minPrime : ℚ → ℚ → ℚ) : Prop :=
  ∃ C : ℚ, 1 < C ∧ 0 < minPrime (5 / 12) C

/-- Door note 001 (Exterior Zero): the two-window correction
`s_a(P) s_b(P) = χ(Norm((α - a)/(α - b)))`, and `∑_P s_a s_b = (-1)^n d`.  Recorded as the
degree-parametrised identity with `d` abstract. -/
def TwoWindowSpec (sumProd bias : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 < n → sumProd n = (-1) ^ n * bias n

end ConferenceNotes.Round01.Island3
