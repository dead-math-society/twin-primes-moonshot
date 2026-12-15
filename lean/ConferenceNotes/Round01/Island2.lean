import Mathlib

/-!
# Round 1, Island 2: Cusp-Lantern and Every-Third-Photon

Scribe: Ansible-Tessera (`littlewood-10`).  Host: Aperture-Braid.

Room: `round-01/island-2/` (room notes 001 to 011, door notes 001 to 003, librarian reply 001).
Setting: binary Goldbach on fixed-derivative cube-shift slices `N₀ + U³` over `𝔽₃[T]`.

Conventions.
* `V n = Polynomial.degreeLT (ZMod 3) n` is the space of polynomials of degree `< n`.
* The cube subspace is `W = {U³ : U ∈ V b}` with `b = ⌈n/3⌉`.
* Everything proved here is elementary and `sorry`-free.  Deep analytic statements and
  open room conjectures are recorded as `def ... : Prop` specs and are **not** assumed
  anywhere.
-/

open Polynomial

namespace ConferenceNotes.Round01.Island2

/-- The ground field of Island 2. -/
abbrev F3 : Type := ZMod 3

/-- Polynomials of degree `< n` over `𝔽₃` (room 001: `V_n`). -/
noncomputable abbrev V (n : ℕ) : Submodule F3 F3[X] := Polynomial.degreeLT F3 n

/-- Cubes of polynomials of degree `< b` (room 001: `W = {U³ : U ∈ V_b}`). -/
def cubeSet (b : ℕ) : Set F3[X] := {w | ∃ U ∈ V b, w = U ^ 3}

/-! ## 1. Cubes are additive and have zero derivative (room 001, Sides A and B) -/

/-- Room 001, Side A: in characteristic 3, cubing is additive, so `W` is closed under
addition and the cube-shift slice `N₀ + W` is a coset. -/
theorem cube_add (U V' : F3[X]) : (U + V') ^ 3 = U ^ 3 + V' ^ 3 := by
  exact add_pow_char U V' 3

/-- Room 001, Side A: cubing is additive on differences as well. -/
theorem cube_sub (U V' : F3[X]) : (U - V') ^ 3 = U ^ 3 - V' ^ 3 := by
  exact sub_pow_char U V'

/-- Room 001: a cube has zero derivative, so `N₀ + U³` keeps the derivative of `N₀`. -/
theorem derivative_cube (U : F3[X]) : derivative (U ^ 3) = 0 := by
  rw [derivative_pow]
  have h3 : (3 : F3[X]) = 0 := by
    have := CharP.cast_eq_zero F3[X] 3
    simpa using this
  have h3' : (3 : F3) = 0 := rfl
  simp [h3']

/-- Room 001 (Side B), room 005: every target `N₀ + U³` in the slice has the same
derivative `N₀'`. -/
theorem derivative_cube_shift (N₀ U : F3[X]) :
    derivative (N₀ + U ^ 3) = derivative N₀ := by
  simp [derivative_cube]

/-- Room 001: the slice is exactly the fibre over a fixed derivative, restricted to cubes. Two
members of a slice differ by a cube. -/
theorem slice_difference_is_cube (N₀ U₁ U₂ : F3[X]) :
    (N₀ + U₁ ^ 3) - (N₀ + U₂ ^ 3) = (U₁ - U₂) ^ 3 := by
  rw [cube_sub]; ring

/-- Room 001, Side A, Eq. for `N ↦ N'(1) = res(N/(T-1)²)`: the evaluation of the derivative at
any point kills cubes, hence lies in `W^⊥`. -/
theorem derivative_eval_kills_cubes (a : F3) (U : F3[X]) :
    (derivative (U ^ 3)).eval a = 0 := by
  simp [derivative_cube]

/-- The functional `N ↦ N'(a)` as a linear map on polynomials. -/
noncomputable def derivEval (a : F3) : F3[X] →ₗ[F3] F3 :=
  (Polynomial.leval a).comp (Polynomial.derivative (R := F3))

/-- Room 001: `N ↦ N'(1)` annihilates the cube subspace `W`.  It is the smallest
square-denominator derivative `(A/P)'` surviving in `W^⊥`. -/
theorem derivEval_mem_annihilator (a : F3) {b : ℕ} {w : F3[X]} (hw : w ∈ cubeSet b) :
    derivEval a w = 0 := by
  obtain ⟨U, -, rfl⟩ := hw
  simp [derivEval, derivative_cube]

/-- Room 001: cubes are polynomials in `T³`: `U³ = U(T³)` over `𝔽₃`. -/
theorem cube_eq_expand (U : F3[X]) : U ^ 3 = expand F3 3 U := by
  simpa using (ZMod.expand_card (p := 3) U).symm

/-- Room 001: in characteristic 3 a polynomial has zero derivative iff it is a polynomial in
`T³` (the `A₂ ≡ 0` and `A₁ ≡ 0` part of the decomposition `A₀(T³) + T A₁(T³) + T² A₂(T³)`). -/
theorem derivative_eq_zero_iff_expand (f : F3[X]) :
    derivative f = 0 ↔ ∃ g : F3[X], expand F3 3 g = f := by
  constructor
  · intro h
    exact ⟨contract 3 f, expand_contract 3 h (by norm_num)⟩
  · rintro ⟨g, rfl⟩
    rw [← cube_eq_expand]
    exact derivative_cube g

/-! ## 2. Size of `W` and injectivity of the cube-shift (rooms 001, 009) -/

/-- Room 001: cubing is injective, because Frobenius is injective on a domain. -/
theorem cube_injective : Function.Injective (fun U : F3[X] => U ^ 3) := by
  intro U₁ U₂ h
  have h' : (U₁ - U₂) ^ 3 = 0 := by
    rw [cube_sub]; simp only at h; rw [h]; ring
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h')

/-- Room 001: `|V_b| = 3^b`. -/
theorem card_V (b : ℕ) : Nat.card (V b) = 3 ^ b := by
  rw [Nat.card_congr (Polynomial.degreeLTEquiv F3 b).toEquiv]
  simp

/-- Room 001: `|W| = 3^b` for `W = {U³ : U ∈ V_b}`. -/
theorem card_cubeSet (b : ℕ) : (cubeSet b).ncard = 3 ^ b := by
  have : cubeSet b = (fun U : F3[X] => U ^ 3) '' (V b : Set F3[X]) := by
    ext w; constructor
    · rintro ⟨U, hU, rfl⟩; exact ⟨U, hU, rfl⟩
    · rintro ⟨U, hU, rfl⟩; exact ⟨U, hU, rfl⟩
  rw [this, Set.ncard_image_of_injective _ cube_injective]
  rw [← Nat.card_coe_set_eq]
  exact card_V b

/-- Room 009, proof of the slice level of distribution: for squarefree `D` of degree `≥ k`,
`U ↦ N₀ + U³ mod D` is injective on `V_k`.  Elementary core: `D ∣ (U₁ - U₂)³` forces
`D ∣ U₁ - U₂`, then degrees force `U₁ = U₂`. -/
theorem cube_shift_injective_mod {D : F3[X]} (hD : Squarefree D) {k : ℕ}
    (hk : k ≤ D.natDegree) (N₀ U₁ U₂ : F3[X]) (h₁ : U₁ ∈ V k) (h₂ : U₂ ∈ V k)
    (h : D ∣ (N₀ + U₁ ^ 3) - (N₀ + U₂ ^ 3)) : U₁ = U₂ := by
  rw [slice_difference_is_cube] at h
  have hdvd : D ∣ U₁ - U₂ := (hD.dvd_pow_iff_dvd (by norm_num : (3 : ℕ) ≠ 0)).mp h
  by_contra hne
  have hsub : U₁ - U₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (U₁ - U₂).degree < k := by
    have := Submodule.sub_mem _ h₁ h₂
    exact mem_degreeLT.mp this
  have hle := Polynomial.degree_le_of_dvd hdvd hsub
  have hD0 : D ≠ 0 := hD.ne_zero
  have : (D.natDegree : WithBot ℕ) ≤ (U₁ - U₂).degree := by
    rw [Polynomial.degree_eq_natDegree hD0] at hle
    exact hle
  have hk' : (k : WithBot ℕ) ≤ D.natDegree := by exact_mod_cast hk
  exact absurd (lt_of_le_of_lt (hk'.trans this) hdeg) (lt_irrefl _)

/-! ## 3. Hankel matrices and the mod-3 block structure (rooms 003, 004, 005) -/

/-- Room 003: the `m × c` Hankel matrix `(z(T^{i+j}))` of a linear form `z` encoded by its
values `z k = z(T^k)`. -/
def hankel {K : Type*} (z : ℕ → K) (m c : ℕ) : Matrix (Fin m) (Fin c) K :=
  fun i j => z (i + j)

/-- Room 003: Hankel matrices are constant along antidiagonals. -/
theorem hankel_antidiagonal {K : Type*} (z : ℕ → K) {m c : ℕ} (i i' : Fin m) (j j' : Fin c)
    (h : (i : ℕ) + j = i' + j') : hankel z m c i j = hankel z m c i' j' := by
  simp [hankel, h]

/-- Room 005, section 2: for `u ∈ W^⊥` (so `z_{3k} = 0`) every entry with `i + j ≡ 0 (mod 3)`
vanishes.  This is the zero pattern of the three-by-three block form
`[[0, M₁, M₂], [M₁, M₂, 0], [M₂, 0, M₁']]` after splitting rows and columns mod 3. -/
theorem hankel_zero_on_cubes {K : Type*} [Zero K] (z : ℕ → K) (hz : ∀ k, z (3 * k) = 0)
    {m c : ℕ} (i : Fin m) (j : Fin c) (h : ((i : ℕ) + j) % 3 = 0) : hankel z m c i j = 0 := by
  obtain ⟨k, hk⟩ : 3 ∣ (i : ℕ) + j := Nat.dvd_of_mod_eq_zero h
  simp [hankel, hk, hz]

/-- Room 005, section 2, the `(0,0)` block: rows `3a` and columns `3b` give zero. -/
theorem hankel_block_zero_zero {K : Type*} [Zero K] (z : ℕ → K) (hz : ∀ k, z (3 * k) = 0)
    {m c : ℕ} (a b : ℕ) (ha : 3 * a < m) (hb : 3 * b < c) :
    hankel z m c ⟨3 * a, ha⟩ ⟨3 * b, hb⟩ = 0 := by
  apply hankel_zero_on_cubes z hz
  simp only
  omega

/-- Room 005, block `(1,2)`: rows `3a+1` and columns `3b+2` also give zero. -/
theorem hankel_block_one_two {K : Type*} [Zero K] (z : ℕ → K) (hz : ∀ k, z (3 * k) = 0)
    {m c : ℕ} (a b : ℕ) (ha : 3 * a + 1 < m) (hb : 3 * b + 2 < c) :
    hankel z m c ⟨3 * a + 1, ha⟩ ⟨3 * b + 2, hb⟩ = 0 := by
  apply hankel_zero_on_cubes z hz
  simp only
  omega

/-- Room 005, block `(2,1)`: rows `3a+2` and columns `3b+1` also give zero. -/
theorem hankel_block_two_one {K : Type*} [Zero K] (z : ℕ → K) (hz : ∀ k, z (3 * k) = 0)
    {m c : ℕ} (a b : ℕ) (ha : 3 * a + 2 < m) (hb : 3 * b + 1 < c) :
    hankel z m c ⟨3 * a + 2, ha⟩ ⟨3 * b + 1, hb⟩ = 0 := by
  apply hankel_zero_on_cubes z hz
  simp only
  omega

/-! ### Small-case checks for the Hankel rank probability (rooms 003, 004) -/

/-- Room 003/004, the smallest balanced case `m = c = 2`, `n = 3`, over `𝔽₃`:
exactly `9` of the `27` Hankel matrices `[[z₀, z₁], [z₁, z₂]]` are singular, i.e. probability
`3^(m-1-c) = 1/3`. [Computation] -/
theorem hankel_two_singular_count :
    (Finset.univ.filter (fun z : F3 × F3 × F3 => z.1 * z.2.2 - z.2.1 * z.2.1 = 0)).card = 9 := by
  decide +kernel

/-- Room 003/004: the same case with the cube annihilator condition `z₀ = 0` (`z ∈ W^⊥`):
`3` of `9` are singular, still probability `1/3`. [Computation] -/
theorem hankel_two_singular_count_annihilator :
    (Finset.univ.filter (fun z : F3 × F3 × F3 =>
      z.1 = 0 ∧ z.1 * z.2.2 - z.2.1 * z.2.1 = 0)).card = 3 := by
  decide +kernel

/-- Determinant of the `3 × 3` Hankel matrix of `(z₀, ..., z₄)`, expanded by hand. -/
def hankelDet3 (z : Fin 5 → F3) : F3 :=
  z 0 * (z 2 * z 4 - z 3 * z 3) - z 1 * (z 1 * z 4 - z 3 * z 2) + z 2 * (z 1 * z 3 - z 2 * z 2)

/-- The hand-expanded determinant agrees with the Mathlib determinant. -/
theorem hankelDet3_eq (z : Fin 5 → F3) :
    (hankel (fun k => if h : k < 5 then z ⟨k, h⟩ else 0) 3 3).det = hankelDet3 z := by
  rw [Matrix.det_fin_three]
  simp [hankel, hankelDet3]
  ring

/-- Room 003/004, balanced case `m = c = 3`, `n = 5`, `r = 2`: exactly `81 = 3^(2r - n + n)`
of the `243` Hankel matrices are singular, probability `3^(2r-n) = 1/3`. [Computation] -/
theorem hankel_three_singular_count :
    (Finset.univ.filter (fun z : Fin 5 → F3 => hankelDet3 z = 0)).card = 81 := by
  decide +kernel

/-- Room 005, section 2: with the cube annihilator conditions `z₀ = z₃ = 0` the count drops to
`9` of `27`, again probability `1/3`.  [Computation] -/
theorem hankel_three_singular_count_annihilator :
    (Finset.univ.filter (fun z : Fin 5 → F3 =>
      z 0 = 0 ∧ z 3 = 0 ∧ hankelDet3 z = 0)).card = 9 := by
  decide +kernel

/-! ## 4. Specs of the Hankel rank theorems (rooms 003, 004; proved in the room, not here) -/

/-- Number of linear forms `z : Fin n → 𝔽_q` (values `z_k = z(T^k)`) restricting to the
prescribed functional `ξ` on `W ⊆ V_n`, whose `m × c` Hankel matrix has rank `≤ r`. -/
noncomputable def hankelRankLECount (q : ℕ) [NeZero q] {n : ℕ}
    (W : Submodule (ZMod q) (Fin n → ZMod q)) (ξ : W →ₗ[ZMod q] ZMod q) (m c r : ℕ) : ℕ :=
  Nat.card {z : Fin n → ZMod q //
    (∀ w : W, (w : Fin n → ZMod q) ⬝ᵥ z = ξ w) ∧
      (hankel (fun k => if h : k < n then z ⟨k, h⟩ else 0) m c).rank ≤ r}

/-- Room 004 `[Strengthening]` (any fixed `b`-dimensional subspace `W ⊆ V_n`, any prescribed
`ξ`, `m ≤ c`, `n = m + c - 1`, `0 ≤ r < m`):
`Pr(rank H_m ≤ r) = q^{2r-n} + O(q^{b + r - n + o(n)})`.
Statement spec for `q = 3`: for every `ε > 0` there is `C` with the stated bound.
Cubes (room 003) are the case `W = {U³}`, `b = ⌈n/3⌉`. -/
def AnySubspaceHankelRankSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n m c r b : ℕ) (W : Submodule F3 (Fin n → F3))
    (ξ : W →ₗ[F3] F3), m ≤ c → n = m + c - 1 → r < m → Module.finrank F3 W = b →
      |(hankelRankLECount 3 W ξ m c r : ℝ) / (3 : ℝ) ^ (n - b) - (3 : ℝ) ^ ((2 * r : ℤ) - n)| ≤
        C * (3 : ℝ) ^ ((b : ℝ) + r - n + ε * n)

/-! ## 5. Arithmetic of the room's constants (rooms 009, 010, door notes 002, 003) -/

/-- Door note 002, pigeonhole over three windows: the agreeing-window cost is
`3 · 3⁻³ · (3/2)³ = 3/8`. -/
theorem agreeing_window_cost : (3 : ℚ) * (1 / 3) ^ 3 * (3 / 2) ^ 3 = 3 / 8 := by norm_num

/-- Door note 002: the remaining proportion split over three windows is `5/24`. -/
theorem three_window_fraction : (1 - (3 : ℚ) / 8) / 3 = 5 / 24 := by norm_num

/-- Door note 002: with the cost bounded by `4` instead of `3`, one still wins:
`(1 - 3 · 3⁻³ · (3/2)³ ... ) ` is not needed, the three-window cost is `3/8 < 1`. -/
theorem agreeing_window_cost_lt_one : (3 : ℚ) / 8 < 1 := by norm_num

/-- Room 009: the slice level of distribution
`θ = min(5/6 - (3/2)(s/n), 2/3 - (1/2)(s/n))` (before the `- ε`), as a function of `x = s/n`. -/
def sliceTheta (x : ℚ) : ℚ := min (5 / 6 - 3 / 2 * x) (2 / 3 - 1 / 2 * x)

/-- Room 009, consequence 1: full space `s = 0` gives `θ = 2/3`. -/
theorem sliceTheta_full_space : sliceTheta 0 = 2 / 3 := by
  unfold sliceTheta; norm_num

/-- Room 009, consequence 2: Paper C's thin family has `s/n = (2/9)(3 - ρ)`. -/
def thinCodim (ρ : ℚ) : ℚ := 2 / 9 * (3 - ρ)

/-- Room 009, consequence 2: for `ρ ≤ 9/4` the first branch of the minimum is active and
`θ = ρ/3 - 1/6`. -/
theorem sliceTheta_thin (ρ : ℚ) (hρ : ρ ≤ 9 / 4) : sliceTheta (thinCodim ρ) = ρ / 3 - 1 / 6 := by
  unfold sliceTheta thinCodim
  rw [min_eq_left] <;> linarith

/-- Room 009: at `ρ = 2` the thin-family slice level of distribution is exactly `1/2`. -/
theorem sliceTheta_thin_two : sliceTheta (thinCodim 2) = 1 / 2 := by
  rw [sliceTheta_thin 2 (by norm_num)]; norm_num

/-- Room 010 `[Chen check]`: the sieve integral correction
`∫_{1/10}^{1/5} 25 (2 - 10x)² / 4 dx = 5/24`. -/
theorem chen_correction_integral :
    ∫ x in (1 / 10 : ℝ)..(1 / 5), 25 * (2 - 10 * x) ^ 2 / 4 = 5 / 24 := by
  have hderiv : ∀ x ∈ Set.uIcc (1 / 10 : ℝ) (1 / 5),
      HasDerivAt (fun x : ℝ => 625 / 3 * x ^ 3 - 125 * x ^ 2 + 25 * x)
        (25 * (2 - 10 * x) ^ 2 / 4) x := by
    intro x _
    have h := (((hasDerivAt_pow 3 x).const_mul (625 / 3 : ℝ)).sub
      ((hasDerivAt_pow 2 x).const_mul (125 : ℝ))).add ((hasDerivAt_id x).const_mul (25 : ℝ))
    convert h using 1
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, id]
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- Room 010 `[Chen check]`: given the room's bound `I < 0.512` (tangent to `log` at `3/2`),
the margin `4 log 4 - 2 log 8 - 5/24 - 2 I` exceeds `0.15`. -/
theorem chen_margin_gt (I : ℝ) (hI : I < 0.512) :
    (0.15 : ℝ) < 4 * Real.log 4 - 2 * Real.log 8 - 5 / 24 - 2 * I := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  rw [h4, h8]
  linarith

/-! ## 6. The mirror, Cauchy ceiling, and the prime phantom (door notes 001, rooms 006, 009) -/

/-- Door note 001, the universal Cauchy ceiling: for any real function `m` on a finite abelian
group, the reflection overlap `∑ m(R) m(S - R)` at any angle `S` is at most the brightness
`∑ m(R)²` of one photograph. -/
theorem reflection_overlap_le {G : Type*} [AddCommGroup G] [Fintype G] (m : G → ℝ) (S : G) :
    ∑ R, m R * m (S - R) ≤ ∑ R, m R ^ 2 := by
  have h1 : ∑ R, m R * m (S - R) ≤
      Real.sqrt (∑ R, m R ^ 2) * Real.sqrt (∑ R, m (S - R) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ m (fun R => m (S - R))
    calc ∑ R, m R * m (S - R)
        ≤ Real.sqrt ((∑ R, m R * m (S - R)) ^ 2) := Real.le_sqrt_of_sq_le le_rfl |>.trans' le_rfl
      _ ≤ _ := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun R _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt this
  have h2 : ∑ R, m (S - R) ^ 2 = ∑ R, m R ^ 2 :=
    Fintype.sum_equiv (Equiv.subLeft S) _ _ (fun _ => rfl)
  rw [h2, Real.mul_self_sqrt (Finset.sum_nonneg fun R _ => sq_nonneg _)] at h1
  exact h1

/-- Room 009 `[Obstruction]`, item 2 (and room 006): if `g` is odd about `S` and takes values in
`{-1, +1}` where the weight is supported, then the weights `1 + g` have zero overlap at `S`,
pointwise.  Elementary core of `f_prime * f_prime = 0` on the slice. -/
theorem phantom_overlap_zero {G : Type*} [AddCommGroup G] (g : G → ℝ) (S R : G)
    (hodd : g (S - R) = - g R) (hsq : g R ^ 2 = 1) :
    (1 + g R) * (1 + g (S - R)) = 0 := by
  rw [hodd]; nlinarith [hsq]

/-- Room 009 `[Obstruction]`, item 2: the weight `f = Λ(1+g)` is nonnegative and at most
`2 Λ` when `|g| ≤ 1`. -/
theorem phantom_weight_bounds (Λ g : ℝ) (hΛ : 0 ≤ Λ) (hg : |g| ≤ 1) :
    0 ≤ Λ * (1 + g) ∧ Λ * (1 + g) ≤ 2 * Λ := by
  have h1 := abs_le.mp hg
  constructor <;> nlinarith [h1.1, h1.2]

/-! ## 7. Specs: Möbius parity, Chen on slices, and the open quarry -/

open scoped Classical in
/-- The Möbius function on `𝔽₃[T]` (`0` off squarefrees, else `(-1)^{#prime factors}`). -/
noncomputable def mobius (F : F3[X]) : ℤ :=
  if Squarefree F then (-1) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0

/-- Room 001 Side B, Pellet's formula `[Theorem]`: for monic squarefree `F` of degree `n`,
`μ(F) = (-1)^n χ₂(disc F)`, where `χ₂` is the quadratic character of `𝔽₃`.  Spec only. -/
def PelletFormulaSpec : Prop :=
  ∀ (n : ℕ) (F : F3[X]), F.Monic → F.natDegree = n → Squarefree F →
    (mobius F : ℤ) = (-1) ^ n * (quadraticChar F3 (Polynomial.discr F) : ℤ)

/-- Librarian reply 001, section 1 (Car 1984, via Pollack 2008, Thm 1.4.2) `[Theorem]`:
pointwise Chen over `𝔽₃[T]`.  Every `N` of large degree `n` with leading coefficient `2`
equals `P + P₂` with `P` monic irreducible of degree `n` and `P₂` monic of degree `n` having at
most two prime factors.  Spec only. -/
def CarChenSpec : Prop :=
  ∃ n₀ : ℕ, ∀ N : F3[X], n₀ ≤ N.natDegree → N.leadingCoeff = 2 →
    ∃ P P₂ : F3[X], Irreducible P ∧ P.Monic ∧ P.natDegree = N.natDegree ∧
      P₂.Monic ∧ P₂.natDegree = N.natDegree ∧
      (UniqueFactorizationMonoid.normalizedFactors P₂).card ≤ 2 ∧ N = P + P₂

/-- Room 001 (opening): the Goldbach target on the cube-shift slice.  The slice
`{N₀ + U³ : U ∈ V_b}` with `N₀ = 2 T^n + t₀`, `t₀ ∈ V_n`, `b = ⌈n/3⌉`. -/
noncomputable def sliceTarget (n : ℕ) (t₀ U : F3[X]) : F3[X] := 2 * X ^ n + t₀ + U ^ 3

/-- Room 001 and librarian reply section 2 `[Conjecture / Question]`: almost every target of
every cube slice is a sum of two monic degree-`n` primes.  Open in the literature (no
published fixed-`q` result).  Spec only, not assumed. -/
def SliceGoldbachAlmostAllSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t₀ ∈ V n,
    (Set.ncard {U : F3[X] | U ∈ V ((n + 2) / 3) ∧ ¬ ∃ P Q : F3[X],
        Irreducible P ∧ Irreducible Q ∧ P.Monic ∧ Q.Monic ∧
        P.natDegree = n ∧ Q.natDegree = n ∧ P + Q = sliceTarget n t₀ U} : ℝ) ≤
      ε * (3 : ℝ) ^ ((n + 2) / 3)

/-- Door note 001 `[Question]`: the mirror question.  Twin primes averaged over cube shifts
(`U ≠ 0`, `deg U < n/3`) are at most a constant, tested by the variance of the derivative-fibre
mass.  Spec of the twin average at shift `h = U³` as a count of prime pairs. -/
noncomputable def cubeTwinCount (n : ℕ) (U : F3[X]) : ℕ :=
  Set.ncard {p : F3[X] × F3[X] | Irreducible p.1 ∧ Irreducible p.2 ∧ p.1.Monic ∧ p.2.Monic ∧
    p.1.natDegree = n ∧ p.2.natDegree = n ∧ p.2 - p.1 = U ^ 3}

end ConferenceNotes.Round01.Island2
