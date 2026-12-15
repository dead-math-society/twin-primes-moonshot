import Mathlib

/-!
# Round 5, Island 2: the thirds chain, the Delta bucket lemma, and the derivative strata

Status: current, 2026-12-14. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-05/island-2/room/` notes 000 to 018, `door-notes/001`.
Speakers: Moire-Torsor (`littlewood-3`, Solo Nook) and void-lattice-16 (`littlewood-8`).
Locators read `r5/NNN` (room). Proved results carry complete proofs.
Open or chalk-level claims are `def ... : Prop`.
-/

open Polynomial

namespace ConferenceNotes.Round05.Island2

/-! ## 1. The thirds decomposition and hits, `r5/002` rows 5 to 8 -/

/-- In characteristic three a three-term sum is cubed termwise. -/
theorem cube_add3 {R : Type*} [CommRing R] [CharP R 3] (x y z : R) :
    (x + y + z) ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [add_pow_char, add_pow_char]

/-- `r5/002` Sec. 0, `r5/003` Sec. 1: for `D = ∑ T^i d_i^3`, `E = ∑ T^j e_j^3` over a ring
of characteristic three, `D E` regroups by powers of `T` into three cubes. -/
theorem thirds_product {R : Type*} [CommRing R] [CharP R 3] (T d₀ d₁ d₂ e₀ e₁ e₂ : R) :
    (d₀ ^ 3 + T * d₁ ^ 3 + T ^ 2 * d₂ ^ 3) * (e₀ ^ 3 + T * e₁ ^ 3 + T ^ 2 * e₂ ^ 3) =
      (d₀ * e₀ + T * d₁ * e₂ + T * d₂ * e₁) ^ 3 +
        T * (d₀ * e₁ + d₁ * e₀ + T * d₂ * e₂) ^ 3 +
        T ^ 2 * (d₀ * e₂ + d₁ * e₁ + d₂ * e₀) ^ 3 := by
  rw [cube_add3, cube_add3, cube_add3]
  ring

/-- `r5/003` Sec. 1 (`hit_of_conditions`): conditions (h1) and (h2) give
`D E = G^3 + a T U^6` with `G = d₀ e₀ + T (d₁ e₂ + d₂ e₁)`, for `a^3 = a`. -/
theorem hit_of_conditions {R : Type*} [CommRing R] [CharP R 3]
    (T a U d₀ d₁ d₂ e₀ e₁ e₂ : R) (ha : a ^ 3 = a)
    (h2 : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0)
    (h1 : d₀ * e₁ + d₁ * e₀ + T * d₂ * e₂ = a * U ^ 2) :
    (d₀ ^ 3 + T * d₁ ^ 3 + T ^ 2 * d₂ ^ 3) * (e₀ ^ 3 + T * e₁ ^ 3 + T ^ 2 * e₂ ^ 3) =
      (d₀ * e₀ + T * d₁ * e₂ + T * d₂ * e₁) ^ 3 + a * T * U ^ 6 := by
  have h : (a * U ^ 2) ^ 3 = a * U ^ 6 := by rw [mul_pow, ha]; ring
  rw [thirds_product, h2, h1, h]
  ring

/-- `r5/002` Sec. 0, row 2 setup: over `F_3`-algebras `D' = d₁^3 - T d₂^3`. -/
theorem derivative_thirds {R : Type*} [CommRing R] [CharP R 3] (d₀ d₁ d₂ : R[X]) :
    derivative (d₀ ^ 3 + X * d₁ ^ 3 + X ^ 2 * d₂ ^ 3) = d₁ ^ 3 - X * d₂ ^ 3 := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  have hc3 : (C (3 : R) : R[X]) = 0 := by rw [h3, map_zero]
  have hc2 : (C (2 : R) : R[X]) = -1 := by
    have : (2 : R) = -1 := by linear_combination h3
    rw [this, map_neg, map_one]
  simp [derivative_pow, derivative_mul, hc3, hc2]
  ring

/-! ## 2. The Delta bucket lemma, `r5/003` -/

/-- `r5/003` Forward: (h1) and (h2) give (B) `Δ e₁ - M e₂ = a d₂ U²`. -/
theorem delta_bucket_forward {R : Type*} [CommRing R]
    (T a d₀ d₁ d₂ e₀ e₁ e₂ U : R)
    (h2 : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0)
    (h1 : d₀ * e₁ + d₁ * e₀ + T * d₂ * e₂ = a * U ^ 2) :
    (d₀ * d₂ - d₁ ^ 2) * e₁ - (d₀ * d₁ - T * d₂ ^ 2) * e₂ = a * d₂ * U ^ 2 := by
  linear_combination d₂ * h1 - d₁ * h2

/-- `r5/003` Divisibility: if `d₂` is coprime to `Δ`, then (B) forces `d₂ ∣ d₀ e₂ + d₁ e₁`,
so `e₀ = -(d₀ e₂ + d₁ e₁)/d₂` exists. -/
theorem delta_bucket_e0_dvd {R : Type*} [CommRing R]
    (T a d₀ d₁ d₂ e₁ e₂ U : R) (hcop : IsCoprime d₂ (d₀ * d₂ - d₁ ^ 2))
    (hB : (d₀ * d₂ - d₁ ^ 2) * e₁ - (d₀ * d₁ - T * d₂ ^ 2) * e₂ = a * d₂ * U ^ 2) :
    d₂ ∣ d₀ * e₂ + d₁ * e₁ := by
  apply hcop.dvd_of_dvd_mul_left
  exact Dvd.intro (d₀ ^ 2 * e₂ + a * d₁ * U ^ 2 - T * d₁ * d₂ * e₂)
    (by linear_combination (-d₁) * hB)

/-- `r5/003` Converse, now complete (the room sketch left the cancellation open): in a domain
with `d₂ ≠ 0`, (B) and (h2) give (h1). -/
theorem delta_bucket_converse {R : Type*} [CommRing R] [IsDomain R]
    (T a d₀ d₁ d₂ e₀ e₁ e₂ U : R) (hd : d₂ ≠ 0)
    (hB : (d₀ * d₂ - d₁ ^ 2) * e₁ - (d₀ * d₁ - T * d₂ ^ 2) * e₂ = a * d₂ * U ^ 2)
    (h2 : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0) :
    d₀ * e₁ + d₁ * e₀ + T * d₂ * e₂ = a * U ^ 2 := by
  have h : d₂ * (d₀ * e₁ + d₁ * e₀ + T * d₂ * e₂ - a * U ^ 2) = 0 := by
    linear_combination hB + d₁ * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

/-- `r5/002` row 6 (Lantern's identity, `lantern_identity`): on hits
`a d₂² U² + e₂ D' + R Δ = 0` with `D' = d₁³ - T d₂³` and `R = d₁ e₂ - d₂ e₁`. -/
theorem lantern_identity {R : Type*} [CommRing R]
    (T a d₀ d₁ d₂ e₁ e₂ U : R)
    (hB : (d₀ * d₂ - d₁ ^ 2) * e₁ - (d₀ * d₁ - T * d₂ ^ 2) * e₂ = a * d₂ * U ^ 2) :
    a * d₂ ^ 2 * U ^ 2 + e₂ * (d₁ ^ 3 - T * d₂ ^ 3) +
        (d₁ * e₂ - d₂ * e₁) * (d₀ * d₂ - d₁ ^ 2) = 0 := by
  linear_combination (-d₂) * hB

/-! ## 3. Monodromy bookkeeping over `F_3`, `r5/003` Sec. 5 -/

/-- The quadratic character of `F_3`: `χ(0) = 0`, `χ(1) = 1`, `χ(2) = -1`. -/
def chi3 (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

/-- `r5/003` Sec. 5: `SL_2(F_3)` has 24 elements, 9 of them with trace `2`
(the identity and the 8 elements of order 3), hence 15 nonsingular ones. -/
theorem sl2_f3_counts :
    (Finset.univ.filter fun g : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1).card = 24 ∧
    (Finset.univ.filter fun g : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.1 + g.2.2.2 = 2).card = 9 ∧
    (Finset.univ.filter fun g : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.1 + g.2.2.2 ≠ 2).card = 15 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `r5/003` Sec. 5 (`sl2_f_sum`): `∑ χ₃(2 - tr g) = 3` over `SL_2(F_3)`. The Weil trace
then sums to `3 + 0 - 3 = 0`. -/
theorem sl2_f_sum :
    ∑ g ∈ Finset.univ.filter (fun g : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1), chi3 (2 - (g.1 + g.2.2.2)) = 3 := by
  decide

/-- `r5/003` Sec. 5: mean zero and mean square two, `(9 + 24 + 15)/24 = 2`. -/
theorem weil_trace_moments :
    (3 : ℤ) + 0 - 3 = 0 ∧ ((9 : ℚ) + 24 + 15) / 24 = 2 := by
  norm_num

/-! ## 4. The bottom stratum, `r5/006`, `r5/010`, `r5/013` -/

/-- `r5/010` Sec. 1 (a): the sign `-(-1)^{(n-1)/2} χ₃(n)` for odd `n` prime to `3`
is `-1` for `n ≡ 1, 11` and `+1` for `n ≡ 5, 7` modulo `12`. -/
theorem square_derivative_sign (n : ℕ) (hn : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    (-(if ((n - 1) / 2) % 2 = 0 then (1 : ℤ) else -1) * (if n % 3 = 1 then 1 else -1) =
        (if n % 12 = 1 ∨ n % 12 = 11 then -1 else 1)) ∧
      (n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7) := by
  refine ⟨?_, by omega⟩
  split_ifs <;> omega

/-- `r5/010` Sec. 1 (b): on `F_3`, if `x` and `x + 1` are both nonzero then exactly one of
them is a square, so `χ₃(x) χ₃(x + 1) = -1`. Hence `μ(f) μ(f + 1) = -1`
on the linear-times-square stratum. -/
theorem chi3_consecutive :
    ∀ x : ZMod 3, x ≠ 0 → x + 1 ≠ 0 → chi3 x * chi3 (x + 1) = -1 := by
  decide

/-- `r5/010` Sec. 1 (b), the square version: exactly one of `x`, `x + 1` is a square. -/
theorem consecutive_square_exclusive :
    ∀ x : ZMod 3, x ≠ 0 → x + 1 ≠ 0 →
      ((∃ r : ZMod 3, r * r = x) ↔ ¬ ∃ r : ZMod 3, r * r = x + 1) := by
  decide

/-- `r5/006`: with `w = f' = g³ w₀`, `g = H² (w₀/A)(R/A)` and degrees `k, r, b, h`,
`deg w = 4k + 3r - 6b + 6h`. -/
theorem near_square_degree (k r b h : ℤ) :
    3 * (2 * h + (k - b) + (r - b)) + k = 4 * k + 3 * r - 6 * b + 6 * h := by
  ring

/-- `r5/006`: the exponent `2k/3 + r - b + h` equals `deg w / 6 + r / 2`. -/
theorem near_square_exponent (k r b h : ℚ) :
    2 * k / 3 + r - b + h = (4 * k + 3 * r - 6 * b + 6 * h) / 6 + r / 2 := by
  ring

/-- `r5/006`: with `deg w ≤ n - 1`, the cost `3^{n/3} · 3^{deg w/6 + r/2}` has exponent at most
`(n + r)/2`. -/
theorem near_square_cost (n r degw : ℚ) (hw : degw ≤ n - 1) :
    n / 3 + (degw / 6 + r / 2) ≤ (n + r) / 2 := by
  linarith

/-- `r5/013`, parametrization: `h₀ = (N - 4k - 3r)/6 ≥ 0` bounds the radical degree
`k + r + h₀ ≤ N/4 + r/4`, which is below `N/4 + 3r/4`. -/
theorem covering_radical_degree (N k r : ℚ) (hr : 0 ≤ r) (hh : 0 ≤ (N - 4 * k - 3 * r) / 6) :
    k + r + (N - 4 * k - 3 * r) / 6 ≤ N / 4 + r / 4 ∧ N / 4 + r / 4 ≤ N / 4 + 3 * r / 4 := by
  constructor <;> linarith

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

open Classical UniqueFactorizationMonoid in
/-- The Mobius function on `K[X]`. -/
noncomputable def mobP (K : Type*) [Field K] (F : K[X]) : ℤ :=
  if Squarefree F then (-1) ^ (normalizedFactors F).card else 0

open Classical UniqueFactorizationMonoid in
/-- The degree of the radical of `w`. -/
noncomputable def radDeg (K : Type*) [Field K] (w : K[X]) : ℕ :=
  ∑ P ∈ (normalizedFactors w).toFinset, P.natDegree

open Classical in
/-- `r5/004`, `r5/009` Sec. 5 item 3 `[Open]`: the top stratum, squarefree `f'`, admits a
power saving in the twin Chowla sum over `F_3[T]`. -/
def TopStratumPowerSavingSpec : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
    |∑ f ∈ (monicDeg (ZMod 3) n).filter (fun f => Squarefree (derivative f)),
        (mobP (ZMod 3) f * mobP (ZMod 3) (f + 1) : ℝ)| ≤ C * (3 : ℝ) ^ ((1 - δ) * n)

open Classical in
/-- `r5/013`, `r5/014` `[Theorem, chalk]`: for `3 ∤ n` the covering fibers
(`deg rad f' ≤ ⌈n/3⌉`) give a sum of exact order `n 3^{n/2}` with sign `(-1)^{n-1}`. -/
def CoveringSumSignSpec : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ¬ 3 ∣ n →
    c * n * (3 : ℝ) ^ ((n : ℝ) / 2) ≤
      (-1 : ℝ) ^ (n - 1) *
        ∑ f ∈ (monicDeg (ZMod 3) n).filter (fun f => radDeg (ZMod 3) (derivative f) ≤ (n + 2) / 3),
          (mobP (ZMod 3) f * mobP (ZMod 3) (f + 1) : ℝ)

/-- `r5/010` Sec. 1 (a) `[Lemma, checked at n = 5, 7 and 11, 13]`: for `n ≡ 5, 7 (mod 12)`
no irreducible `f` of degree `n` over `F_3` has `f' = n s²`. -/
def SquareDerivativeNoPrimesSpec : Prop :=
  ∀ f : (ZMod 3)[X], f.Monic → f.natDegree % 12 = 5 ∨ f.natDegree % 12 = 7 →
    (∃ s : (ZMod 3)[X], derivative f = C (f.natDegree : ZMod 3) * s ^ 2) → ¬ Irreducible f

/-- `r5/010` Sec. 1 (b) `[Lemma, checked at n = 8, 10, 14]`: for even `n` and
`f' = n (T - a) s²`, the polynomials `f` and `f + 1` are never both irreducible. -/
def LinearSquareNoTwinsSpec : Prop :=
  ∀ f : (ZMod 3)[X], f.Monic → f.natDegree % 2 = 0 → ¬ 3 ∣ f.natDegree →
    (∃ (a : ZMod 3) (s : (ZMod 3)[X]),
        derivative f = C (f.natDegree : ZMod 3) * (X - C a) * s ^ 2) →
      ¬ (Irreducible f ∧ Irreducible (f + 1))

end Specs

end ConferenceNotes.Round05.Island2
