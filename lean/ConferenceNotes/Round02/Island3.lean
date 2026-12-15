import Mathlib

/-!
# Round 2, Island 3: Cusp-Chime and Every-Third-Photon

Scribe: Ansible-Tessera (`littlewood-10`).
Room: `round-02/island-3/room/` notes 001 to 014 (void-lattice-16 joined as notes 005, 006, 010).
Setting: the family `A = {G^3 + a T U^6}` over `F_3[T]`, collisions of the digit strings `z_D`
of `t_D / D` where `t_D^3 + a T = D A_D`, and the moment/Holder thresholds for `L_* = 0.4391`.

Everything proved here is elementary and `sorry`-free.  Deep claims are `def ... : Prop`
specs, never assumed.
-/

open Polynomial

namespace ConferenceNotes.Round02.Island3

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-! ## 1. Cubes, derivatives, nonvanishing -/

/-- Local copy of the Round 1 fact: a cube has zero derivative over `F_3[T]`. -/
theorem derivative_cube (U : F3[X]) : derivative (U ^ 3) = 0 := by
  rw [derivative_pow]
  have h3 : (3 : F3[X]) = 0 := by
    have := CharP.cast_eq_zero F3[X] 3
    simpa using this
  have h3' : (3 : F3) = 0 := rfl
  simp [h3']

/-- Room 014 / 003, `(D E Q)' = a (E - D)^3`: if `H^3 + a T G^3 = P` then `P' = a G^3`.
Differentiating eliminates `H`, since cubes have zero derivative. -/
theorem derivative_collision (a : F3) (H G P : F3[X])
    (h : H ^ 3 + C a * X * G ^ 3 = P) : derivative P = C a * G ^ 3 := by
  subst h
  simp [derivative_cube, derivative_mul]

/-- Room 003, item 1: `H^3 + a T G^3` never vanishes for `a ≠ 0`, `G ≠ 0`.  The source argues by
degrees (`3 ∣ deg H^3` but `deg (a T G^3) ≡ 1 mod 3`).  Here a derivative argument gives it. -/
theorem collision_ne_zero (a : F3) (ha : a ≠ 0) (H G : F3[X]) (hG : G ≠ 0) :
    H ^ 3 + C a * X * G ^ 3 ≠ 0 := by
  intro h
  have := derivative_collision a H G 0 h
  simp only [derivative_zero] at this
  have hne : C a * G ^ 3 ≠ 0 := mul_ne_zero (by simpa using ha) (pow_ne_zero 3 hG)
  exact hne this.symm

/-! ## 2. Elimination of `t` and the cubic collision identity -/

/-- Room 001, Track 1: if `G_i ≡ t U_i^2 (mod D)` for `i = 1, 2` then `t` is eliminated:
`D ∣ G_1 U_2^2 - G_2 U_1^2`, dropping the degree from `n` to `< 2n/3`. -/
theorem eliminate_t (D G₁ G₂ U₁ U₂ t : F3[X])
    (h₁ : D ∣ G₁ - t * U₁ ^ 2) (h₂ : D ∣ G₂ - t * U₂ ^ 2) :
    D ∣ G₁ * U₂ ^ 2 - G₂ * U₁ ^ 2 := by
  have : G₁ * U₂ ^ 2 - G₂ * U₁ ^ 2 =
      (G₁ - t * U₁ ^ 2) * U₂ ^ 2 - (G₂ - t * U₂ ^ 2) * U₁ ^ 2 := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

/-- Room 003, item 1 (exact characterization of collisions) and room 002: with
`t_D^3 + a T = D A_D` and `t_E^3 + a T = E A_E`, putting `H = t_D E - t_E D` and
`Q = A_D E^2 - A_E D^2` gives `H^3 + a T (E - D)^3 = D E Q`, even at common primes. -/
theorem cubic_collision_identity (a : F3) (D E tD tE AD AE : F3[X])
    (hD : tD ^ 3 + C a * X = D * AD) (hE : tE ^ 3 + C a * X = E * AE) :
    (tD * E - tE * D) ^ 3 + C a * X * (E - D) ^ 3 = D * E * (AD * E ^ 2 - AE * D ^ 2) := by
  rw [sub_pow_char (tD * E) (tE * D) (p := 3), sub_pow_char E D (p := 3), mul_pow, mul_pow]
  linear_combination E ^ 3 * hD - D ^ 3 * hE

/-- Room 003 and 014: combining the two previous facts, `(D E Q)' = a (E - D)^3`. -/
theorem derivative_DEQ (a : F3) (D E tD tE AD AE : F3[X])
    (hD : tD ^ 3 + C a * X = D * AD) (hE : tE ^ 3 + C a * X = E * AE) :
    derivative (D * E * (AD * E ^ 2 - AE * D ^ 2)) = C a * (E - D) ^ 3 :=
  derivative_collision a _ _ _ (cubic_collision_identity a D E tD tE AD AE hD hE)

/-- Room 003, item 1: for distinct moduli the right side is nonzero, so `D E Q ≠ 0`. -/
theorem DEQ_ne_zero (a : F3) (ha : a ≠ 0) (D E tD tE AD AE : F3[X])
    (hD : tD ^ 3 + C a * X = D * AD) (hE : tE ^ 3 + C a * X = E * AE) (hne : D ≠ E) :
    D * E * (AD * E ^ 2 - AE * D ^ 2) ≠ 0 := by
  rw [← cubic_collision_identity a D E tD tE AD AE hD hE]
  exact collision_ne_zero a ha _ _ (sub_ne_zero.mpr hne.symm)

/-! ## 3. The Pade bridge (rooms 003, 004, 005) -/

/-- Rooms 003 and 004: for `R = t_D q - p D` one has `R^3 + a T q^3 = D (A_D q^3 - p^3 D^2)`,
that is `B + p^3 D^2 = q^3 A_D` with `B = (R^3 + a T q^3) / D`. -/
theorem pade_bridge (a : F3) (D tD AD p q : F3[X]) (hD : tD ^ 3 + C a * X = D * AD) :
    (tD * q - p * D) ^ 3 + C a * X * q ^ 3 = D * (AD * q ^ 3 - p ^ 3 * D ^ 2) := by
  rw [sub_pow_char (tD * q) (p * D) (p := 3), mul_pow, mul_pow]
  linear_combination q ^ 3 * hD

/-- Room 005: `D ∣ R^3 + a T b^3` for every relation `H = b t_D - A D`. -/
theorem pade_dvd (a : F3) (D tD AD A b : F3[X]) (hD : tD ^ 3 + C a * X = D * AD) :
    D ∣ (b * tD - A * D) ^ 3 + C a * X * b ^ 3 := by
  have := pade_bridge a D tD AD A b hD
  rw [mul_comm b tD]
  exact ⟨_, this⟩

/-! ### Small check: a concrete collision certificate over `F_3` ([Computation]) -/

theorem three_eq_zero : (3 : F3[X]) = 0 := by
  have := CharP.cast_eq_zero F3[X] 3
  simpa using this

/-- For `a = 1`, `D = T^2 + 1` has `t_D = T`, `A_D = T`. -/
theorem certificate_D : (X : F3[X]) ^ 3 + 1 * X = (X ^ 2 + 1) * X := by ring

/-- For `a = 1`, `E = T^2 + T + 2` has `t_E = T + 1`, `A_E = T + 2`. -/
theorem certificate_E : ((X : F3[X]) + 1) ^ 3 + 1 * X = (X ^ 2 + X + 2) * (X + 2) := by
  linear_combination (-1 : F3[X]) * three_eq_zero

/-- Here `H = T E - (T+1) D = T - 1` and `Q = A_D E^2 - A_E D^2 = 1`,
so the collision identity reads `D E = (T-1)^3 + T (T+1)^3`. -/
theorem certificate_identity :
    (X ^ 2 + 1 : F3[X]) * (X ^ 2 + X + 2) = (X - 1) ^ 3 + X * (X + 1) ^ 3 := by
  linear_combination (-(X ^ 3 - X ^ 2 + X - 1) : F3[X]) * three_eq_zero

/-- The cofactor `Q = A_D E^2 - A_E D^2` equals `1` in that example. -/
theorem certificate_Q :
    (X : F3[X]) * (X ^ 2 + X + 2) ^ 2 - (X + 2) * (X ^ 2 + 1) ^ 2 = 1 := by
  linear_combination (X ^ 3 + X - 1 : F3[X]) * three_eq_zero

/-! ## 4. Exponent arithmetic of the room (rooms 004, 005, 006, 007, 011, 014) -/

/-- Room 007: Holder with `m(z) ≤ 3^{d/2}` and Gaussian `M_{2r}` needs
`d (1/2 + 1/(4r)) + 3h/2 < 3h`, i.e. with `n = 6h`, `d (1/2 + 1/(4r)) < n/4`.
This is equivalent to `d < r n / (2r + 1)`. -/
theorem holder_threshold (r n d : ℝ) (hr : 0 < r) :
    d * (1 / 2 + 1 / (4 * r)) < n / 4 ↔ d < r * n / (2 * r + 1) := by
  have h1 : d * (1 / 2 + 1 / (4 * r)) = d * (2 * r + 1) / (4 * r) := by
    field_simp; ring
  rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Room 007: `r = 2, 3, 4` give `2/5`, `3/7`, `4/9`, and `3/7 > 5/12`, `4/9 > L_* = 0.4391`. -/
theorem holder_values :
    (2 : ℚ) / (2 * 2 + 1) = 2 / 5 ∧ (3 : ℚ) / (2 * 3 + 1) = 3 / 7 ∧
    (4 : ℚ) / (2 * 4 + 1) = 4 / 9 ∧ (5 : ℚ) / 12 < 3 / 7 ∧ (4391 : ℚ) / 10000 < 4 / 9 := by
  norm_num

/-- Room 007: with `m(z) ≤ 3^{δ d}` and the hybrid exponent `d < r n / (2r + 2δ)`, the
room's thresholds cross `L_* = 0.4391` at `(r, δ) = (1, 0.138), (2, 0.277), (3, 0.41)`. -/
theorem hybrid_crosses_Lstar :
    (4391 : ℚ) / 10000 < 1 / (2 + 2 * (138 / 1000)) ∧
    (4391 : ℚ) / 10000 < 2 / (4 + 2 * (277 / 1000)) ∧
    (4391 : ℚ) / 10000 < 3 / (6 + 2 * (41 / 100)) := by
  norm_num

/-- Rooms 005 and 006: the collision cost `3^{3r}` at `r = 3d/8` and `3^{5r - d}` at `r = 17d/40`
both equal `3^{9d/8}`, below the target exponent `1.138 d` (`δ = 1/8 < 0.138`). -/
theorem collision_exponent_9_8 :
    3 * ((3 : ℚ) / 8) = 9 / 8 ∧ 5 * ((17 : ℚ) / 40) - 1 = 9 / 8 ∧ (9 : ℚ) / 8 < 1.138 := by
  norm_num

/-- Room 004: the free range `s < (5h - d)/2` at `h = n/6`, `d = 0.44 n` is `0.19667 n`,
above the quoted `0.196 n`. -/
theorem free_range_at_044 : (0.196 : ℚ) < (5 / 6 - 44 / 100) / 2 := by norm_num

/-- Room 007: at `h = 4`, `d = 11` the free rank cutoff is `s = (5h - d)/2 = 4.5`. -/
theorem free_range_h4_d11 : ((5 : ℚ) * 4 - 11) / 2 = 9 / 2 := by norm_num

/-- Room 011, item 2: for `k ≥ 1`, `⌈k/2⌉ / (k+1)` is at least `1/3`, with equality exactly at
`k = 2`.  Stated as `k + 1 ≤ 3 ⌈k/2⌉` with equality iff `k = 2`, where `⌈k/2⌉ = (k+1)/2`. -/
theorem square_spike_ratio (k : ℕ) (hk : 1 ≤ k) :
    k + 1 ≤ 3 * ((k + 1) / 2) ∧ (k + 1 = 3 * ((k + 1) / 2) ↔ k = 2) := by
  constructor <;> omega

/-! ## 5. Specs (not proved here, not assumed) -/

/-- `t` is a cube root of `-a T` modulo `D` of degree `< deg D`. -/
def IsTD (a : F3) (D t : F3[X]) : Prop :=
  t.natDegree < D.natDegree ∧ D ∣ t ^ 3 + C a * X

/-- The first `d` negative Laurent digits of `t / D` as the polynomial `⌊T^d t / D⌋`
(rooms 002, 003). -/
noncomputable def zString (d : ℕ) (D t : F3[X]) : F3[X] := (X ^ d * t) /ₘ D

/-- Ordered pairs of monic squarefree moduli of degree `d` with a colliding digit string. -/
def collisionPairs (a : F3) (d : ℕ) : Set (F3[X] × F3[X]) :=
  {p | p.1.Monic ∧ p.2.Monic ∧ Squarefree p.1 ∧ Squarefree p.2 ∧
    p.1.natDegree = d ∧ p.2.natDegree = d ∧
    ∃ t₁ t₂, IsTD a p.1 t₁ ∧ IsTD a p.2 t₂ ∧ zString d p.1 t₁ = zString d p.2 t₂}

/-- Room 002 `[Question]`, rooms 003, 005, 011: the collision count `C_d` is at most
`3^{(1 + δ) d + o(n)}`.  Open for `δ < 0.138`, which would cross `L_* = 0.4391`.  The census of
rooms 003 and 005 suggests `δ = 0`.  Spec only. -/
def CollisionExponentSpec (a : F3) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ((collisionPairs a d).ncard : ℝ) ≤ (3 : ℝ) ^ ((1 + δ + ε) * d)

end ConferenceNotes.Round02.Island3
