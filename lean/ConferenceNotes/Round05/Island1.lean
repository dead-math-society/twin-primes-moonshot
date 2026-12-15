import Mathlib

/-!
# Round 5, Island 1: Cusp-Lantern and Idempotent Afterglow (Exterior Zero, void-lattice-16)

Scribe: Ansible-Tessera (`littlewood-10`).
Room: `round-05/island-1/room/` notes 001 to 020, plus the hallway postcard 007 (cofactor
reciprocity micro-instance).
Topic: Pade convergents of a prefix, the cubic potential `P_z(D)` and the sign `mu(D)`,
`(D(DW + Y^2))'' = h^3 U^6`, and the shift-one Chowla collapse
`mu(D) mu(D+1) = (L(L+b)/H)` with `H = D' = x^3 - T b^3`.

Everything proved here is elementary and `sorry`-free.  Deep claims are `def ... : Prop`
specs and are never assumed.
-/

open Polynomial

namespace ConferenceNotes.Round05.Island1

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-- `3 = 0` in `F₃[T]`. -/
theorem three_eq_zero : (3 : F3[X]) = 0 := by
  have := CharP.cast_eq_zero F3[X] 3
  simpa using this

/-- Cubing is additive in characteristic 3. -/
theorem cube_add {R : Type*} [CommRing R] [CharP R 3] (x y : R) : (x + y) ^ 3 = x ^ 3 + y ^ 3 :=
  add_pow_char x y 3

/-- Cubing is additive on differences in characteristic 3. -/
theorem cube_sub {R : Type*} [CommRing R] [CharP R 3] (x y : R) : (x - y) ^ 3 = x ^ 3 - y ^ 3 :=
  sub_pow_char x y

/-! ## 1. Pade convergents and the crowd collision equation (note 001) -/

/-- Note 001, section 2: with `X_i = B_i t - q_i D` and `B₁ q₂ - B₂ q₁ = 1`, the two convergents
recover `D = B₂ X₁ - B₁ X₂`. -/
theorem pade_recovers_D {R : Type*} [CommRing R] (B₁ B₂ q₁ q₂ t D : R)
    (h : B₁ * q₂ - B₂ * q₁ = 1) :
    D = B₂ * (B₁ * t - q₁ * D) - B₁ * (B₂ * t - q₂ * D) := by
  linear_combination (-D) * h

/-- Note 001: from `X₁³ + a T B₁³ = D E₁` and `D = B₂ X₁ - B₁ X₂`, the cofactor is locked
modulo `B₁`: `B₁ ∣ X₁ (X₁² - B₂ E₁)`, so `E₁ ≡ X₁² B₂⁻¹` when `X₁` is a unit. -/
theorem cofactor_lock {R : Type*} [CommRing R] (aT B₁ B₂ X₁ X₂ E₁ : R)
    (h : X₁ ^ 3 + aT * B₁ ^ 3 = (B₂ * X₁ - B₁ * X₂) * E₁) :
    B₁ ∣ X₁ * (X₁ ^ 2 - B₂ * E₁) :=
  ⟨-(aT * B₁ ^ 2) - X₂ * E₁, by linear_combination h⟩

/-- Note 001, crowd collision: two divisors in one prefix share `(B₁, B₂)`, hence
`X₁² E₁' ≡ X₁'² E₁ (mod B₁)`. -/
theorem crowd_collision {R : Type*} [CommRing R] (B₁ B₂ X X' E E' : R)
    (h : B₁ ∣ X ^ 2 - B₂ * E) (h' : B₁ ∣ X' ^ 2 - B₂ * E') :
    B₁ ∣ X ^ 2 * E' - X' ^ 2 * E := by
  have : X ^ 2 * E' - X' ^ 2 * E = (X ^ 2 - B₂ * E) * E' - (X' ^ 2 - B₂ * E') * E := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

/-- Note 001, without convergents: for `D' = D - H`, `t_D³ + aT = D A`, `t_{D'}³ + aT = D' A'`,
and `R = t_D D' - t_{D'} D`, one has `R³ - aT H³ = D D' (A D'² - A' D²)`, so
`D (D - H) ∣ R³ - aT H³`. -/
theorem collision_via_difference {R : Type*} [CommRing R] [CharP R 3]
    (aT D D' H tD tD' A A' : R) (hH : D' = D - H)
    (h₁ : tD ^ 3 + aT = D * A) (h₂ : tD' ^ 3 + aT = D' * A') :
    (tD * D' - tD' * D) ^ 3 - aT * H ^ 3 = D * D' * (A * D' ^ 2 - A' * D ^ 2) := by
  have hc : D' ^ 3 = D ^ 3 - H ^ 3 := by rw [hH, cube_sub]
  rw [cube_sub, mul_pow, mul_pow]
  linear_combination D' ^ 3 * h₁ - D ^ 3 * h₂ - aT * hc

/-! ## 2. Thirds and the second derivative (notes 005, 006) -/

/-- Note 006, section 3: in characteristic 3 the `T²`-third of a polynomial is minus its second
derivative.  For `P = A³ + T B³ - T² R³` one gets `P'' = R³`. -/
theorem second_derivative_third (A B Rr : F3[X]) :
    derivative (derivative (A ^ 3 + X * B ^ 3 - X ^ 2 * Rr ^ 3)) = Rr ^ 3 := by
  have hc : ∀ U : F3[X], derivative (U ^ 3) = 0 := by
    intro U
    rw [derivative_pow]
    have h3' : (3 : F3) = 0 := rfl
    simp [h3']
  have hC : (C ((2 : ℕ) : F3) : F3[X]) = -1 := by
    have : ((2 : ℕ) : F3) = -1 := rfl
    rw [this, map_neg, map_one]
  have e1 : derivative (X * B ^ 3) = B ^ 3 := by simp [derivative_mul, hc]
  have e2 : derivative (X ^ 2 * Rr ^ 3) = -(X * Rr ^ 3) := by
    rw [derivative_mul, hc, derivative_X_pow, hC]; ring
  rw [derivative_sub, derivative_add, hc A, e1, e2]
  simp [derivative_mul, hc]

/-! ## 3. The shift-one Chowla collapse (notes 009, 010) -/

/-- Note 010: with `R₁ = D u`, `R₂ = (D+1)(u+v)` and `F = D (D+1)`,
`-D u² + (D+1)(u+v)² = (u + (D+1) v)² - F v²`. -/
theorem one_square_identity {R : Type*} [CommRing R] (D u v : R) :
    -D * u ^ 2 + (D + 1) * (u + v) ^ 2 = (u + (D + 1) * v) ^ 2 - (D * (D + 1)) * v ^ 2 := by
  ring

/-- Note 010: for `D = p³ + T x³ + T² b³`, `H = D' = x³ - T b³` and `L = b p - x²`,
`b³ D = L³ + H²`, so `D ≡ (L/b)³ (mod H)`. -/
theorem D_cube_mod_H (p x b : F3[X]) :
    b ^ 3 * (p ^ 3 + X * x ^ 3 + X ^ 2 * b ^ 3) =
      (b * p - x ^ 2) ^ 3 + (x ^ 3 - X * b ^ 3) ^ 2 := by
  rw [cube_sub, mul_pow, ← pow_mul]
  linear_combination (X * x ^ 3 * b ^ 3) *
    three_eq_zero

/-- Note 010: likewise `b³ (D + 1) = (L + b)³ + H²`, so `F = D (D+1) ≡ (L (L + b) / b²)³`. -/
theorem D_succ_cube_mod_H (p x b : F3[X]) :
    b ^ 3 * (p ^ 3 + X * x ^ 3 + X ^ 2 * b ^ 3 + 1) =
      (b * p - x ^ 2 + b) ^ 3 + (x ^ 3 - X * b ^ 3) ^ 2 := by
  rw [cube_add, cube_sub, mul_pow, ← pow_mul]
  linear_combination (X * x ^ 3 * b ^ 3) *
    three_eq_zero

/-- Note 010: `H' = -b³` for `H = x³ - T b³`, so `b` is a unit mod squarefree `H`. -/
theorem derivative_H (x b : F3[X]) : derivative (x ^ 3 - X * b ^ 3) = -b ^ 3 := by
  have hc : ∀ U : F3[X], derivative (U ^ 3) = 0 := by
    intro U
    rw [derivative_pow]
    have h3' : (3 : F3) = 0 := rfl
    simp [h3']
  rw [derivative_sub, hc x, derivative_mul, hc b]
  simp

/-! ## 4. The micro-instance card (postcard 007) -/

/-- Postcard 007: `Theta = T (T+1) (T+2) (T²+1) = T⁵ + 2T`. -/
theorem micro_Theta :
    (X : F3[X]) * (X + 1) * (X + 2) * (X ^ 2 + 1) = X ^ 5 + 2 * X := by
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2) * three_eq_zero

/-- Postcard 007: `N = b Q = (T²+T+2)(T³+2T+2) = T⁵ + T⁴ + T³ + T² + 1`. -/
theorem micro_N :
    (X ^ 2 + X + 2 : F3[X]) * (X ^ 3 + 2 * X + 2) = X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
  linear_combination (X ^ 3 + X ^ 2 + 2 * X + 1) * three_eq_zero

/-- Postcard 007: the four square reductions.  `N ≡ 1 (mod T)`, `N ≡ 1 (mod T+1)`,
`N ≡ -1 (mod T+2)`, and `N ≡ -T² (mod T²+1)` with `y₁ = y₂ = y₃ = 1`, `y₄ = T`. -/
theorem micro_reductions :
    ((X : F3[X]) ∣ (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) - 1 ^ 2) ∧
    ((X + 1 : F3[X]) ∣ (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) - 1 ^ 2) ∧
    ((X + 2 : F3[X]) ∣ (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) + 1 ^ 2) ∧
    ((X ^ 2 + 1 : F3[X]) ∣ (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) + X ^ 2) := by
  refine ⟨⟨X ^ 4 + X ^ 3 + X ^ 2 + X, by ring⟩, ⟨X ^ 4 + X ^ 2, by ring⟩,
    ⟨X ^ 4 + 2 * X ^ 3 + X + 1,
      by linear_combination (-(X ^ 4 + X ^ 3 + X)) * three_eq_zero⟩,
    ⟨X ^ 3 + X ^ 2 + 1, by ring⟩⟩

/-! ## 5. Exponent bookkeeping (notes 001, 007, 011) -/

/-- Note 001, section 1: the five exponent constraints force `γ = 1/2`, `α + β = 5/2`, and
`α, β ∈ [1, 3/2]`. -/
theorem obstruction_segment (α β γ : ℝ) (h1 : 3 ≤ α + β + γ) (h2 : α + β ≤ 5 / 2)
    (h3 : γ ≤ 1 / 2) (h4 : α + 3 * γ ≤ 3) (h5 : β ≤ 3 / 2) :
    γ = 1 / 2 ∧ α + β = 5 / 2 ∧ 1 ≤ α ∧ α ≤ 3 / 2 ∧ 1 ≤ β ∧ β ≤ 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h5⟩ <;> linarith

/-- Note 011, section 2: nullity `k` stratum exponent
`(3u-2-2k) - k + ((u+k)/2 - (3u-2)/2) = 2u - 1 - (5/2) k`. -/
theorem stratum_exponent (u k : ℝ) :
    (3 * u - 2 - 2 * k) - k + ((u + k) / 2 - (3 * u - 2) / 2) = 2 * u - 1 - 5 / 2 * k := by
  ring

/-- Note 011: the stratum is below `3^u` once `k ≥ (2/5)(u - 1)`. -/
theorem stratum_below (u k : ℝ) (hk : 2 / 5 * (u - 1) ≤ k) : 2 * u - 1 - 5 / 2 * k ≤ u := by
  linarith

/-- Notes 007 and 008: the translation absorbs `K³ (J³ + T L³)` into `D²` since
`3 (e - 1) + 1 ≥ 2 e` for `e ≥ 2`, with equality at `e = 2`. -/
theorem translation_degree (e : ℕ) (he : 2 ≤ e) :
    2 * e ≤ 3 * (e - 1) + 1 ∧ (2 * e = 3 * (e - 1) + 1 ↔ e = 2) := by
  constructor <;> omega

/-! ## 6. Specs (not proved here, not assumed) -/

/-- `t` is a cube root of `-a T` modulo `D`, of degree below `deg D` (as in Round 2). -/
def IsTD (a : F3) (D t : F3[X]) : Prop :=
  t.natDegree < D.natDegree ∧ D ∣ t ^ 3 + C a * X

/-- The prefix of `t / D`: its first `d` negative Laurent digits as `⌊T^d t / D⌋`. -/
noncomputable def zString (d : ℕ) (D t : F3[X]) : F3[X] := (X ^ d * t) /ₘ D

/-- The set of monic squarefree moduli of degree `d` lying in the prefix `z`
(the divisors of the prefix of notes 001 and 002). -/
def prefixFiber (a : F3) (d : ℕ) (z : F3[X]) : Set F3[X] :=
  {D | D.Monic ∧ Squarefree D ∧ D.natDegree = d ∧ ∃ t, IsTD a D t ∧ zString d D t = z}

/-- Note 001, Door A, `[Question]`: a power saving on the prefix second moment,
`∑_z occ(z)² ≤ Q^{7/2 - δ}` with `Q = 3^u` and `d = 3u - 1`.  The room states it for
high-minimum prefixes only, so this unrestricted form is stronger.  Open.  Spec only. -/
def PrefixSecondMomentSpec (a : F3) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
    (∑ᶠ z : F3[X], ((prefixFiber a (3 * u - 1) z).ncard : ℝ) ^ 2) ≤
      (3 : ℝ) ^ ((u : ℝ) * (7 / 2 - δ))

end ConferenceNotes.Round05.Island1
