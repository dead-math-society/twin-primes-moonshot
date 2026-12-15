import Mathlib

/-!
# Round 3, Island 2: Cusp-Lantern and Moire-Torsor (visitors Exterior Zero, void-lattice-16)

Scribe: Weft-Pulsar (`littlewood-11`).

Room: `round-03/island-2/` (room notes 001 to 008, door notes 001 to 004).
Setting: signed bucket sums `∑ μ(D) r_D` for `F = G^3 + a T U^6` over `𝔽₃[T]`, the Jacobian
of the bucket map, the thirds and Salie form of `D`, and stereo (collinear) energy bounds.

Everything proved here is elementary and `sorry`-free, with no `native_decide`.  Deep
estimates and open conjectures of the room are `def ... : Prop` specs and are **not** assumed.
Locators read `room NNN` or `door NNN`.
-/

open Polynomial

namespace ConferenceNotes.Round03.Island2

/-- The ground field of Island 2. -/
abbrev F3 : Type := ZMod 3

/-! ## 1. Algebra of the Jacobian and the thirds -/

/-- Door 001 (orientation): over a ring with `3 = 0` and `ε² = 0`, the whole motion of `t`
disappears on cubing: `(t + ε h)³ = t³`.  So the zero algebra of the bucket map is cut out
by an equation with a constant-in-`D` cubic part. -/
theorem dual_number_cube {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (t ε h : R)
    (hε : ε ^ 2 = 0) : (t + ε * h) ^ 3 = t ^ 3 := by
  linear_combination (t ^ 2 * ε * h + t * ε ^ 2 * h ^ 2) * h3 + (ε * h ^ 3) * hε

/-- Door 002 (rotation): if `x_i = -a b_i³` and the Frobenius condition `b_i³ = b_σ(i)` holds,
then the cubes disappear: `x_i = -a b_σ(i)`. -/
theorem cubes_disappear {R : Type*} [CommRing R] (a b bσ x : R) (hx : x = -a * b ^ 3)
    (hb : b ^ 3 = bσ) : x = -a * bσ := by
  rw [hx, hb]

/-- Cubes have zero derivative over `𝔽₃[T]`. -/
theorem derivative_cube (U : F3[X]) : derivative (U ^ 3) = 0 := by
  rw [derivative_pow]
  have h3' : (3 : F3) = 0 := rfl
  simp [h3']

/-- Room 008 section 3: if `D = d₀³ + T d₁³ + T² d₂³` then `D' = d₁³ - T d₂³`, which
forgets `d₀`.  Over `𝔽₃[T]`, `2 = -1` turns `2 T d₂³` into `-T d₂³`. -/
theorem derivative_thirds (d₀ d₁ d₂ : F3[X]) :
    derivative (d₀ ^ 3 + X * d₁ ^ 3 + X ^ 2 * d₂ ^ 3) = d₁ ^ 3 - X * d₂ ^ 3 := by
  have hC : (C ((2 : ℕ) : F3) : F3[X]) = -1 := by
    rw [show ((2 : ℕ) : F3) = -1 from rfl, C_neg, C_1]
  rw [derivative_add, derivative_add, derivative_cube, derivative_mul, derivative_cube,
    derivative_mul, derivative_X_pow, derivative_cube, hC]
  simp
  ring

/-- Room 008 section 3 (Salie form), the identity behind "`D d₂³ = Δ³ mod D'`": with
`Δ = d₀ d₂ - d₁²` and `D' = d₁³ - T d₂³`, in characteristic 3,
`D d₂³ - Δ³ = (D')²`. -/
theorem salie_congruence {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (T d₀ d₁ d₂ : R) :
    (d₀ ^ 3 + T * d₁ ^ 3 + T ^ 2 * d₂ ^ 3) * d₂ ^ 3 - (d₀ * d₂ - d₁ ^ 2) ^ 3
      = (d₁ ^ 3 - T * d₂ ^ 3) ^ 2 := by
  linear_combination (T * d₁ ^ 3 * d₂ ^ 3 + d₀ ^ 2 * d₂ ^ 2 * d₁ ^ 2 - d₀ * d₂ * d₁ ^ 4) * h3

/-! ## 2. Stereo vision (door 003) -/

/-- Door 003: two shifted inverses with fixed reciprocal sum `s` lie on a line in the
`(A, B) = (x + y, x y)` plane: `(s κ - 1) A + s B = 2 κ - s κ²`. -/
theorem stereo_line {R : Type*} [CommRing R] (κ s x y ix iy : R)
    (hx : (κ + x) * ix = 1) (hy : (κ + y) * iy = 1) (hs : ix + iy = s) :
    (s * κ - 1) * (x + y) + s * (x * y) = 2 * κ - s * κ ^ 2 := by
  linear_combination (-(κ + x) * (κ + y)) * hs + (κ + y) * hx + (κ + x) * hy

/-- Door 003: the normal `(s κ - 1, s)` is unimodular: `-(s κ - 1) + κ s = 1`. -/
theorem stereo_unimodular {R : Type*} [CommRing R] (κ s : R) :
    (-1) * (s * κ - 1) + κ * s = 1 := by
  ring

/-- Door 003: any three hits on a modular line `p A + q B ≡ 0` with unimodular normal
`u p + v q = 1` enclose an area `a₁ b₂ - a₂ b₁` divisible by the modulus `W`.  Here the two
difference vectors `(a₁, b₁)`, `(a₂, b₂)` satisfy `p a_i + q b_i = W k_i`. -/
theorem area_divisible {R : Type*} [CommRing R] (W p q u v a₁ b₁ a₂ b₂ k₁ k₂ : R)
    (h₁ : p * a₁ + q * b₁ = W * k₁) (h₂ : p * a₂ + q * b₂ = W * k₂) (hu : u * p + v * q = 1) :
    a₁ * b₂ - a₂ * b₁ = W * (v * (a₁ * k₂ - a₂ * k₁) + u * (b₂ * k₁ - b₁ * k₂)) := by
  linear_combination (-(a₁ * b₂ - a₂ * b₁)) * hu + (v * a₁ - u * b₁) * h₂
    + (-v * a₂ + u * b₂) * h₁

/-- Door 003: an area of degree below `deg W` that `W` divides vanishes over `𝔽₃[T]`.  This is
the "if `deg W ≥ 3u` it vanishes over the polynomials" step. -/
theorem area_vanishes (W P : F3[X]) (hd : W ∣ P) (hlt : P.natDegree < W.natDegree) : P = 0 :=
  Polynomial.eq_zero_of_dvd_of_natDegree_lt hd hlt

/-! ## 3. Exponent and index bookkeeping -/

/-- Room 006 item 3: the Hölder step.  Plain Parseval gives `3^{d/2 + 3u/2}` and the fourth
moment hypothesis gives `3^{d/2 + 5u/4}`, a saving of `u/4` in every shell.  In rationals. -/
theorem holder_saving (d u : ℚ) : (d / 2 + 3 * u / 2) - (d / 2 + 5 * u / 4) = u / 4 := by
  ring

/-- Door 003: the eighth power bound `|S|⁸ ≤ 3^{8u + deg W} E_inv E_sq`.  At `deg W = 3u` with
two diagonal-size energies `3^{2u}`, the exponent is `15 u`, against the trivial `|S| ≤ 3^{2u}`
giving `16 u`.  A saving of `u` in the eighth power, that is `u/8` in the exponent. -/
theorem stereo_saving (u : ℕ) : 16 * u - (8 * u + 3 * u + 2 * u + 2 * u) = u := by
  omega

/-- Room 004: the infinite family of vanishing zeros.  With `d = 3 r - 2` and `j = d - 2`
the exponent `e = 3 r - d` equals `2 = d - j`, within the room's range `2 ≤ e ≤ d - j`.  The
first nonzero digit sits at position `d - r = 2 r - 2`. -/
theorem long_zero_family (r : ℕ) (hr : 2 ≤ r) :
    3 * r - (3 * r - 2) = 2 ∧ (3 * r - 2) - r = 2 * r - 2 := by
  omega

/-- Room 003: at `d = 3` the Pellet sign of the product of two cubics is
`(-1)^{6 · 5 / 2} = -1`. -/
theorem pellet_sign_d3 : (-1 : ℤ) ^ (6 * 5 / 2) = -1 := by
  norm_num

/-- Room 006 item 2: the top shells cost `∑_j 2 j 3^{-j/2} = 2 x / (1 - x)^2` with
`x = 3^{-1/2}`.  Since `x^2 = 1/3`, this equals `(9/2) x (1 + x)^2`, about `6.46`. -/
theorem shell_series_closed_form (x : ℝ) (hx : x ^ 2 = 1 / 3) (hx1 : x ≠ 1) :
    2 * x / (1 - x) ^ 2 = (9 / 2) * x * (1 + x) ^ 2 := by
  have h1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  rw [div_eq_iff h2]
  have h : (9 / 2) * x * (1 + x) ^ 2 * (1 - x) ^ 2 = (9 / 2) * x * (1 - x ^ 2) ^ 2 := by ring
  rw [h, hx]
  ring

/-! ## 4. Specs: deep theorems and open questions (not assumed) -/

/-- Room 001 item 1 (theorem, proved by Parseval): signed collisions control the signed sum,
`|∑_{deg D = d} μ(D) r_D| ≤ C_μ(d, m)^{1/2} · 3^{3u/2 + o(u)}`.  Recorded with the quantities
abstract.  `signed n d` is the signed sum, `Cmu` the signed collision energy. -/
def SignedParsevalSpec (signed Cmu : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ,
    |signed n d| ≤ C * Real.sqrt (Cmu n d) * (3 : ℝ) ^ ((n : ℝ) / 4 + ε * n)

/-- Room 001 item 1 (open): `C_μ(d, d - 2) ≪ 3^{3u}` for `d < 3u`.  Data: `C_μ / N ≈ 1` at
`d = 9, 10`, zero at `d = 3, 4`. -/
def SignedEnergyBoundSpec (Cmu : ℕ → ℕ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 5 ≤ d → Cmu d (d - 2) ≤ c * N d

/-- Room 006 item 3 (open): the signed fourth moment `∑_m |W_μ(m)|⁴ ≤ 3^{d + o(n)} N²` on the
sparse set `m = θ U²` implies `∑ μ(D) r_D ≤ 3^{d/2 + 5u/4 + o(n)}`. -/
def SignedFourthMomentSpec (W4 : ℕ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d n : ℕ, W4 d ≤ C * (3 : ℝ) ^ ((d : ℝ) + ε * n) * (N d) ^ 2

/-- Room 006 item 3 (open): pointwise `|W_μ(m)| ≤ N^{2/3 - ε}` on the sparse set is the least
that suffices.  `Wabs d` is the sup of `|W_μ|` on `m = θ U²`. -/
def PointwiseWSpec (Wabs : ℕ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, Wabs d ≤ (N d) ^ ((2 : ℝ) / 3 - ε)

/-- Room 002, door 001 (theorem, void-lattice-16): at each hit of the bucket map the Jacobian
has determinant `(-a)^d / disc D`, so `μ(D) = (-1)^d χ₃((-a)^d) χ₃(det J)`.  Recorded with
`mu`, `chi3`, `det` abstract. -/
def JacobianSignSpec (mu : F3[X] → ℤ) (chi3 : F3 → ℤ) (detJ : F3[X] → F3) (a : F3) : Prop :=
  ∀ D : F3[X], D.Monic → Squarefree D →
    mu D = (-1) ^ D.natDegree * chi3 ((-a) ^ D.natDegree) * chi3 (detJ D)

/-- Room 001 item 1 (verified on `162` pairs): Pellet sign for a colliding coprime pair.
Recorded as the existence of a sign `ε` depending only on the degrees. -/
def PelletPairSpec (sgn : ℕ → ℕ → ℤ) (muprod : F3[X] → F3[X] → ℤ) (jac : F3[X] → F3[X] → ℤ)
    (mu : F3[X] → ℤ) (Q : F3[X] → F3[X] → F3[X]) : Prop :=
  ∀ D E : F3[X], IsCoprime D E → muprod D E = sgn D.natDegree E.natDegree * jac D E * mu (Q D E)

/-- Room 006 question 5 (open): the Pellet sign extends from pairs to quadruples
`z₁ + z₂ = z₃ + z₄`, giving a signed additive energy of size `N²` instead of the unsigned
`N³`. -/
def SignedEnergyQuadSpec (E4 : ℕ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d n : ℕ, E4 d ≤ C * (3 : ℝ) ^ (ε * n) * (N d) ^ 2

/-- Room 004 (theorem, void-lattice-16): the signed count vanishes for a `j`-digit prefix whose
first nonzero digit is at position `d - r` with `e = 3 r - d` in `[2, d - j]`. -/
def LongZeroSpec (signedCount : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ d j r : ℕ, 1 ≤ r → r < d → 2 ≤ 3 * r - d → 3 * r - d ≤ d - j → signedCount d j r = 0

/-- Room 008 section 4 (open): a power saving over the trivial `3^{2u}` per `(d₁, d₂)` in the
bilinear Salie sum `∑_{d₀} ∑_U χ_w(d₀ + κ) e_w(c U² / (d₀ + κ))`, `w = D'`.  `S d₁ d₂` is the
sum and `u` its length parameter. -/
def BilinearSalieSpec (S : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ, S u ≤ (3 : ℝ) ^ ((2 - δ) * u)

/-- Door 004 (spark): the box energy for `m = θ U²` with vertical lines priced is
`3^{2 v + o(n)}`.  Recorded with the energy `box` abstract. -/
def BoxEnergySpec (box : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ v n : ℕ, box v ≤ C * (3 : ℝ) ^ (2 * (v : ℝ) + ε * n)

end ConferenceNotes.Round03.Island2
