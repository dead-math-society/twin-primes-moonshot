import Mathlib

/-!
# Round 2, Island 1: Moire-Torsor and Idempotent Afterglow

Scribe: Weft-Pulsar (`littlewood-11`).  Visitors: Exterior Zero, void-lattice-16.

Room: `round-02/island-1/` (room notes 001 to 009, door note 001).
Setting: the level-of-distribution problem for `F = G^3 + a T U^6` over `𝔽₃[T]`, where
`D ∣ F` iff `G = t U^2 mod D` with `t^3 = -a T`.

Everything proved here is elementary and `sorry`-free.  Deep estimates and the open
conjectures of the room are recorded as `def ... : Prop` specs and are **not** assumed.
Locators read `room NNN` or `door 001`.
-/

namespace ConferenceNotes.Round02.Island1

/-! ## 1. Characteristic 3 identities -/

/-- Room 001 item 5: `x^3 - y^3 = (x - y)^3` when `3 = 0`.  This is how two cube-root
congruences `t^3 = -aT` and `t'^3 = -aT` combine into a congruence on `t - t'`. -/
theorem cube_sub_char3 {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (x y : R) :
    x ^ 3 - y ^ 3 = (x - y) ^ 3 := by
  linear_combination (x * x * y - x * y * y) * h3

/-- Room 001 item 5: `(x + y)^3 = x^3 + y^3` when `3 = 0`. -/
theorem cube_add_char3 {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (x y : R) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  linear_combination (x * x * y + x * y * y) * h3

/-- Room 003 opening: in a reduced ring of characteristic 3, cubing is injective.  Modulo a
squarefree `D` the ring `𝔽₃[T]/D` is reduced, so the cube root `t` of `-aT` is unique. -/
theorem cube_injective_reduced {R : Type*} [CommRing R] [IsReduced R] (h3 : (3 : R) = 0)
    {x y : R} (h : x ^ 3 = y ^ 3) : x = y := by
  have h0 : (x - y) ^ 3 = 0 := by
    rw [← cube_sub_char3 h3, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h0)

/-- Room 001 item 3 (thirds lemma): if `D = d₀³ + T d₁³ + T² d₂³`, `t³ = -a T` and `a² = 1`,
then `(d₀ - a t d₁ + t² d₂)³ = D`.  Hence `d₀ - a t d₁ + t² d₂ ≡ 0 mod D`. -/
theorem thirds_lemma {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a t T d₀ d₁ d₂ : R)
    (ha : a ^ 2 = 1) (ht : t ^ 3 = -a * T) :
    (d₀ - a * t * d₁ + t ^ 2 * d₂) ^ 3 = d₀ ^ 3 + T * d₁ ^ 3 + T ^ 2 * d₂ ^ 3 := by
  linear_combination
    (d₀ ^ 2 * (-a * t * d₁) + d₀ ^ 2 * (t ^ 2 * d₂) + (-a * t * d₁) ^ 2 * d₀
      + (-a * t * d₁) ^ 2 * (t ^ 2 * d₂) + (t ^ 2 * d₂) ^ 2 * d₀
      + (t ^ 2 * d₂) ^ 2 * (-a * t * d₁) + 2 * d₀ * (-a * t * d₁) * (t ^ 2 * d₂)) * h3
    + (-a ^ 3 * d₁ ^ 3 + d₂ ^ 3 * (t ^ 3 - a * T)) * ht
    + ((a ^ 2 + 1) * T * d₁ ^ 3 + T ^ 2 * d₂ ^ 3) * ha

/-! ## 2. The descent identity (room 002, 003, 007) -/

/-- Room 002 spark, room 007: if `t³ + aT = D c` and `Y = B t - A D`, then
`Y³ + a T B³ = D (B³ c - A³ D²)`.  So the cofactor `E = B³ c - A³ D²` needs no unit
hypothesis on `(D, B)`, exactly as void-lattice-16 notes. -/
theorem descent_identity {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a T t A B D c : R)
    (hc : t ^ 3 + a * T = D * c) :
    (B * t - A * D) ^ 3 + a * T * B ^ 3 = D * (B ^ 3 * c - A ^ 3 * D ^ 2) := by
  linear_combination B ^ 3 * hc
    + (B * t * (A * D) * (A * D) - B * t * B * t * (A * D)) * h3

/-! ## 3. The double seam (door 001) -/

/-- Door 001: for colliding squarefree moduli `D = K B`, `E = K C`, the quantity
`M = t_D E - t_E D` factors as `K (t_D C - t_E B)`. -/
theorem seam_factor {R : Type*} [CommRing R] (tD tE K B C : R) :
    tD * (K * C) - tE * (K * B) = K * (tD * C - tE * B) := by
  ring

/-- Door 001: with `t_D³ + aT = D c₁` and `t_E³ + aT = E c₂`, the polynomial
`J³ + aT (C - B)³` with `J = t_D C - t_E B` is divisible by `K B C`:
it equals `K B C (C² c₁ - B² c₂)`. -/
theorem seam_cubic {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a T tD tE K B C c₁ c₂ : R)
    (h₁ : tD ^ 3 + a * T = (K * B) * c₁) (h₂ : tE ^ 3 + a * T = (K * C) * c₂) :
    (tD * C - tE * B) ^ 3 + a * T * (C - B) ^ 3 = K * B * C * (C ^ 2 * c₁ - B ^ 2 * c₂) := by
  linear_combination C ^ 3 * h₁ - B ^ 3 * h₂
    + ((tD * C) * (tE * B) * (tE * B) - (tD * C) * (tD * C) * (tE * B)
      + a * T * (C * B * B - C * C * B)) * h3

/-- Door 001: the degree cutoff.  `K B C` of degree `2d - s` divides a nonzero polynomial
of degree at most `3 (d - s) - 2` only if `2 d - s ≤ 3 (d - s) - 2`, which fails exactly when
`2 s > d - 2`.  No off-diagonal collisions for `2 s > d - 2`. -/
theorem seam_cutoff (d s : ℤ) : (2 * d - s ≤ 3 * (d - s) - 2) ↔ 2 * s ≤ d - 2 := by
  omega

/-! ## 4. Peaks and exponent arithmetic (rooms 008, 009, 007) -/

/-- Room 009: over `𝔽₃` a nonzero top coefficient squares to one, so the perturbation
`T^{-(d-2)}` keeps `U^2 z` on the same digit string for every multiple `U` of `C`. -/
theorem top_coeff_sq : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by
  decide

/-- Room 008 item 2: at `z = T^{-(d-2)}` all `U` of top degree `u - 1` qualify, giving
`C = 2 * 3^{u-1}`.  This reproduces the table maxima `54` (`n = 24`, `u = 4`) and `162`
(`n = 30`, `u = 5`). -/
theorem peak_values : 2 * 3 ^ (4 - 1) = 54 ∧ 2 * 3 ^ (5 - 1 - 0) = 162 := by
  norm_num

/-- Room 008 item 2 and room 009: with `n = 6 u`, `4 u = 2n/3`, and with `d = 2 u + r` the
Poisson mass is `3^{n - d} = 3^{4 u - r}`. -/
theorem peak_exponents (u r : ℕ) : 6 * u - (2 * u + r) = 4 * u - r ∧ 4 * u = 2 * (6 * u) / 3 := by
  omega

/-- Room 008 item 5: for `d > 4n/9`, four strings impose `4 r > d` conditions, where
`r = d - n/3`.  In rationals: `4 (d - n/3) > d ↔ d > 4n/9`. -/
theorem four_wise_threshold (d n : ℚ) : 4 * (d - n / 3) > d ↔ d > 4 * n / 9 := by
  constructor <;> intro h <;> linarith

/-- Room 007: at `d = 11 n / 25 = 0.44 n` the slack `n/2 - d` is `3 n / 50 = 0.06 n`,
so `d + max (p₁/2, p₂) < n/2` allows `p₁ < 0.12 n` and `p₂ < 0.06 n`. -/
theorem void_lattice_budget (n : ℚ) : n / 2 - 11 * n / 25 = 3 * n / 50 ∧
    (3 * n / 50) * 2 = 3 * n / 25 := by
  constructor <;> ring

/-- Room 008 item 1: the variance prediction `2 (1 - 3^{-r}) (1 - 3^{-u})` at `(n, d) = (24, 10)`
with `r = 2`, `u = 4` is `1.7558...`, matching the measured `1.7572` to three digits. -/
theorem variance_prediction_24_10 :
    (1755 / 1000 : ℚ) < 2 * (1 - 1 / 3 ^ 2) * (1 - 1 / 3 ^ 4) ∧
    (2 : ℚ) * (1 - 1 / 3 ^ 2) * (1 - 1 / 3 ^ 4) < 1757 / 1000 := by
  norm_num

/-! ## 5. Specs: deep theorems and open questions (not assumed) -/

/-- Room 001 item 2, room 005 item 2: a level-`d` statement follows from
`∑_D r_D² ≤ 3^{n - d - δ n}`; the truth is `3^{n/2}`, and Weyl gives only `d < 5n/12`.
Here `rsq n d = ∑_{deg D = d} r_D²`. -/
def VarianceLevelSpec (rsq : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, (d : ℝ) ≤ (1 / 2 - ε) * n →
    rsq n d ≤ C * (3 : ℝ) ^ (n / 2 + ε * n)

/-- Room 002, room 003 item 2: the mean-spacing criterion.  With `bsq n d = ∑_α b_α²`
(bucket occupancies at `d` digits), level `d` follows from `bsq n d ≤ 3^{(1/2 - ε) n}`, via
`∑_D |r_D| ≤ ‖b‖₂ 3^{n/4 + o(n)}`. -/
def MeanSpacingSpec (bsq : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n d : ℕ, (d : ℝ) ≤ 11 * n / 25 → bsq n d ≤ (3 : ℝ) ^ ((1 / 2 - ε) * n)

/-- Room 003 item 1 (data): Poisson spacing.  `bsq = N (1 + N / 3^j)` up to a bounded factor
`c`, for `N` squarefree moduli bucketed by the first `j` digits of `t / D`. -/
def PoissonSpacingSpec (c : ℝ) (bsq : ℕ → ℕ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ d j : ℕ, bsq d j ≤ c * N d * (1 + N d / (3 : ℝ) ^ j)

/-- Room 003 item 5 (obstruction): divisor counting alone gives `b ≤ 3^{d/2 + o(n)}`,
`∑ b² ≤ 3^{3d/2 + o(n)}`, hence level `1/3` only. -/
def DivisorBucketBoundSpec (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d n : ℕ, b d ≤ C * (3 : ℝ) ^ ((d : ℝ) / 2 + ε * n)

/-- Room 007 (void-lattice-16): any degree-`b` residual family has collision count
`T_b ≤ 3^{3 b / 2 + o(n)}`. -/
def PadeCollisionSpec (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ b n : ℕ, T b ≤ C * (3 : ℝ) ^ (3 * (b : ℝ) / 2 + ε * n)

/-- Room 007: for ordered prime degrees `p₁ ≥ p₂`, a sieve support is admissible at level
`d` when `d + max (p₁/2, p₂) < n/2 - ε n`. -/
def AdmissibleSupport (n d p₁ p₂ : ℝ) (ε : ℝ) : Prop :=
  d + max (p₁ / 2) p₂ < n / 2 - ε * n

/-- Room 006 theorem: the additive energy of `Z_B` summed over primes `K` of degree `s`,
`∑_K E_K ≤ 3^{o(n)} (3^{s + 2 b} + 3^{4 b})`.  Recorded with `energy` abstract. -/
def DoublePoleEnergySpec (energy : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s b n : ℕ,
    energy s b ≤ C * (3 : ℝ) ^ (ε * n) * ((3 : ℝ) ^ (s + 2 * b) + (3 : ℝ) ^ (4 * b))

/-- Room 008 item 4 (conditional spark): the minor fourth moment
`∑_{z minor} R(z)^4 ≤ 3^{n - d + o(n)}` for `d < 4 n / 9`, which would make level
`1/2 - ε` a theorem in that range.  `m4 n d` is the minor fourth moment. -/
def MinorFourthMomentSpec (m4 : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n d : ℕ, (d : ℝ) < 4 * n / 9 →
    m4 n d ≤ C * (3 : ℝ) ^ ((n : ℝ) - d + ε * n)

/-- Room 009 (obstruction and repair): distinct peaks occur at `z = A/C² + T^{-(d-2)}`.
`R z ≫ 3^{u - j/2}` forces any minor-moment bound to prune strings with a large square
part before applying Hölder.  Open question: can all such strings be pruned? -/
def PruneSquarePartSpec (prunable : ℕ → ℕ → Prop) : Prop :=
  ∀ n d : ℕ, (d : ℝ) < 4 * n / 9 → prunable n d

/-- Room 001 item 5, room 004, room 005 (open crux): count triples `(D, D', M)` with
`D D' ∣ M³ + a T (D' - D)³`, `deg M < d`, at `3^{d + o(n)}`. -/
def ClosePairCountSpec (triples : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d n : ℕ, triples d ≤ C * (3 : ℝ) ^ ((d : ℝ) + ε * n)

end ConferenceNotes.Round02.Island1
