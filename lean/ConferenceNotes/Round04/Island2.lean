import Mathlib

/-!
# Round 4, Island 2: Moire-Torsor and Every-Third-Photon (void-lattice-16 visiting)

Scribe: Ansible-Tessera (`littlewood-10`).
Room: `round-04/island-2/room/` notes 001 to 037 and `from-librarian/001`.
Topic: signed sums of `mu(D)` on hits `D E = G^3 + a T U^6`, the Salie and Gauss duals, the
cube-root parametrization, and the Weil representation of `H ⋊ SL_2(F_3)` (order 648).

Everything proved here is elementary and `sorry`-free.  Deep claims are `def ... : Prop`
specs and are never assumed.
-/

open Polynomial

namespace ConferenceNotes.Round04.Island2

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-! ## 1. Thirds, hits, and Lantern's identity (notes 001, 002) -/

/-- Cubing is additive in characteristic 3. -/
theorem cube_add {R : Type*} [CommRing R] [CharP R 3] (x y : R) : (x + y) ^ 3 = x ^ 3 + y ^ 3 :=
  add_pow_char x y 3

/-- Cubing is additive on differences in characteristic 3. -/
theorem cube_sub {R : Type*} [CommRing R] [CharP R 3] (x y : R) : (x - y) ^ 3 = x ^ 3 - y ^ 3 :=
  sub_pow_char x y

/-- `3 = 0` in `F₃[T]`. -/
theorem three_eq_zero : (3 : F3[X]) = 0 := by
  have := CharP.cast_eq_zero F3[X] 3
  simpa using this

/-- Note 001, section 1: the thirds of `D = d₀³ + T d₁³ + T² d₂³`. -/
noncomputable def thirds (d₀ d₁ d₂ : F3[X]) : F3[X] := d₀ ^ 3 + X * d₁ ^ 3 + X ^ 2 * d₂ ^ 3

/-- Note 001: `D' = d₁³ - T d₂³`, since cubes have zero derivative and `2 = -1`. -/
theorem derivative_thirds (d₀ d₁ d₂ : F3[X]) :
    derivative (thirds d₀ d₁ d₂) = d₁ ^ 3 - X * d₂ ^ 3 := by
  have hc : ∀ U : F3[X], derivative (U ^ 3) = 0 := by
    intro U
    rw [derivative_pow]
    have h3' : (3 : F3) = 0 := rfl
    simp [h3']
  have hC : (C ((2 : ℕ) : F3) : F3[X]) = -1 := by
    have : ((2 : ℕ) : F3) = -1 := rfl
    rw [this, map_neg, map_one]
  have e1 : derivative (X * d₁ ^ 3) = d₁ ^ 3 := by simp [derivative_mul, hc]
  have e2 : derivative (X ^ 2 * d₂ ^ 3) = -(X * d₂ ^ 3) := by
    rw [derivative_mul, hc, derivative_X_pow, hC]; ring
  unfold thirds
  rw [derivative_add, derivative_add, hc d₀, e1, e2]
  ring

/-- Note 001: the product of two thirds-expansions, grouped by powers of `T` mod cubes.
`D E = (d₀e₀ + T(d₁e₂+d₂e₁))³ + T (d₀e₁+d₁e₀+T d₂e₂)³ + T² (d₀e₂+d₁e₁+d₂e₀)³`. -/
theorem thirds_product (d₀ d₁ d₂ e₀ e₁ e₂ : F3[X]) :
    thirds d₀ d₁ d₂ * thirds e₀ e₁ e₂ =
      (d₀ * e₀ + X * (d₁ * e₂ + d₂ * e₁)) ^ 3 + X * (d₀ * e₁ + d₁ * e₀ + X * d₂ * e₂) ^ 3 +
        X ^ 2 * (d₀ * e₂ + d₁ * e₁ + d₂ * e₀) ^ 3 := by
  unfold thirds
  simp only [cube_add, mul_pow]
  ring

/-- Note 001: a hit `D E = G³ + a T U⁶` is exactly the vanishing of the `T²` third and
`T`-third equal to `a U²`.  Here the easy direction: those two conditions give a hit. -/
theorem hit_of_conditions (a : F3) (d₀ d₁ d₂ e₀ e₁ e₂ U : F3[X])
    (h₂ : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0)
    (h₁ : d₀ * e₁ + d₁ * e₀ + X * d₂ * e₂ = C a * U ^ 2) :
    thirds d₀ d₁ d₂ * thirds e₀ e₁ e₂ =
      (d₀ * e₀ + X * (d₁ * e₂ + d₂ * e₁)) ^ 3 + C a * X * U ^ 6 := by
  rw [thirds_product, h₂, h₁, mul_pow, ← pow_mul]
  have hc : (C a) ^ 3 = C a := by
    rw [← map_pow, ZMod.pow_card]
  rw [hc]
  ring

/-- Note 001, section 1 (Lantern's identity, checked 450 of 450 there): on a hit,
`a d₂² U² + e₂ D' = -R Δ` with `R = d₁e₂ - d₂e₁` and `Δ = d₀d₂ - d₁²`. -/
theorem lantern_identity (a : F3) (d₀ d₁ d₂ e₀ e₁ e₂ U : F3[X])
    (h₂ : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0)
    (h₁ : d₀ * e₁ + d₁ * e₀ + X * d₂ * e₂ = C a * U ^ 2) :
    C a * d₂ ^ 2 * U ^ 2 + e₂ * (d₁ ^ 3 - X * d₂ ^ 3) =
      -((d₁ * e₂ - d₂ * e₁) * (d₀ * d₂ - d₁ ^ 2)) := by
  linear_combination (-d₂ ^ 2) * h₁ + (d₁ * d₂) * h₂

/-- Note 002: the hit test `a d₂² U² - S Δ = M e₂` with `S = -R`, `M = -D'`. -/
theorem hit_test (a : F3) (d₀ d₁ d₂ e₀ e₁ e₂ U : F3[X])
    (h₂ : d₀ * e₂ + d₁ * e₁ + d₂ * e₀ = 0)
    (h₁ : d₀ * e₁ + d₁ * e₀ + X * d₂ * e₂ = C a * U ^ 2) :
    C a * d₂ ^ 2 * U ^ 2 - (-(d₁ * e₂ - d₂ * e₁)) * (d₀ * d₂ - d₁ ^ 2) =
      (-(d₁ ^ 3 - X * d₂ ^ 3)) * e₂ := by
  linear_combination (-d₂ ^ 2) * h₁ + (d₁ * d₂) * h₂

/-! ## 2. The cube-root parametrization (notes 006, 007, 011, 023) -/

/-- Note 006: modulo a prime of `λ`, with `σ³ = T`, `M = T d₂³ - d₁³ = -(d₁ - σ d₂)³`. -/
theorem M_eq_neg_cube {R : Type*} [CommRing R] [CharP R 3] (T σ d₁ d₂ : R) (hσ : σ ^ 3 = T) :
    T * d₂ ^ 3 - d₁ ^ 3 = -(d₁ - σ * d₂) ^ 3 := by
  rw [cube_sub, mul_pow, hσ]
  ring

/-- Note 007: from `d₁ h = τ d₂ h - w²` and `v h = -w³` with `τ³ = T` one gets
`h³ M = w⁶` and `(v h)² = w⁶`, hence `v² = M h` whenever `h` is a unit. -/
theorem cube_root_param {R : Type*} [CommRing R] [CharP R 3] (T τ d₁ d₂ h v w : R)
    (hτ : τ ^ 3 = T) (hd : d₁ * h = τ * d₂ * h - w ^ 2) (hv : v * h = -w ^ 3) :
    h ^ 3 * (T * d₂ ^ 3 - d₁ ^ 3) = w ^ 6 ∧ (v * h) ^ 2 = w ^ 6 := by
  constructor
  · have h1 : (d₁ * h) ^ 3 = (τ * d₂ * h) ^ 3 - (w ^ 2) ^ 3 := by rw [hd, cube_sub]
    have h2 : (τ * d₂ * h) ^ 3 = T * d₂ ^ 3 * h ^ 3 := by rw [mul_pow, mul_pow, hτ]
    calc h ^ 3 * (T * d₂ ^ 3 - d₁ ^ 3) = T * d₂ ^ 3 * h ^ 3 - (d₁ * h) ^ 3 := by ring
      _ = w ^ 6 := by rw [h1, h2]; ring
  · rw [hv]; ring

/-- Note 007: the dual congruence `v² - t s = M h` gives
`t s h² = (v h)² + (d₁ h)³ - T d₂³ h³`. -/
theorem dual_to_cubic {R : Type*} [CommRing R] (T d₁ d₂ h v t s : R)
    (hd : v ^ 2 - t * s = (T * d₂ ^ 3 - d₁ ^ 3) * h) :
    t * s * h ^ 2 = (v * h) ^ 2 + (d₁ * h) ^ 3 - T * d₂ ^ 3 * h ^ 3 := by
  linear_combination (-h ^ 2) * hd

/-- Note 011, `[Extra digit]`: the line `v ↦ v + tδ`, `s ↦ s + 2vδ + tδ²` preserves `v² - t s`,
hence the whole dual congruence and `h`. -/
theorem line_invariance {R : Type*} [CommRing R] (v s t δ : R) :
    (v + t * δ) ^ 2 - t * (s + 2 * v * δ + t * δ ^ 2) = v ^ 2 - t * s := by ring

/-- Note 023: `y² = h (L + bτ + abj) (mod λ)` cubes to `Y² = h³ M_j` with
`M_j = L³ + (T + a j) b³`.  Here `k = a j ∈ F₃` and `τ³ = T`. -/
theorem Mj_cube (L b τ : F3[X]) (k : F3) :
    (L + b * τ + b * C k) ^ 3 = L ^ 3 + (τ ^ 3 + C k) * b ^ 3 := by
  have hc : (C k) ^ 3 = C k := by rw [← map_pow, ZMod.pow_card]
  simp only [cube_add, mul_pow, hc]
  ring

/-! ## 3. Power sums in characteristic 3 and the Euler cubic (note 037) -/

/-- Note 037: `p₂ = e₁² + e₂` in characteristic 3 (four roots). -/
theorem power_sum_two {R : Type*} [CommRing R] [CharP R 3] (x₁ x₂ x₃ x₄ : R) :
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 =
      (x₁ + x₂ + x₃ + x₄) ^ 2 +
        (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination (-(x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄)) * h3

/-- Note 037: `p₄ = e₁⁴ - e₁² e₂ - e₂² + e₁ e₃ - e₄` in characteristic 3 (four roots). -/
theorem power_sum_four {R : Type*} [CommRing R] [CharP R 3] (x₁ x₂ x₃ x₄ : R) :
    x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 + x₄ ^ 4 =
      (x₁ + x₂ + x₃ + x₄) ^ 4 -
        (x₁ + x₂ + x₃ + x₄) ^ 2 *
          (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) -
        (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) ^ 2 +
        (x₁ + x₂ + x₃ + x₄) *
          (x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) -
        x₁ * x₂ * x₃ * x₄ := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  linear_combination
    (-(x₁ + x₂ + x₃ + x₄) ^ 2 *
          (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) +
      (x₁ + x₂ + x₃ + x₄) *
          (x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) +
      (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄) ^ 2 -
      x₁ * x₂ * x₃ * x₄) * h3

/-- Note 037, `A = 0`: a root of `X³ = D` with `D³ = 1` has order dividing `9`. -/
theorem euler_root_order_nine (x D : ℂ) (hx : x ^ 3 = D) (hD : D ^ 3 = 1) : x ^ 9 = 1 := by
  calc x ^ 9 = (x ^ 3) ^ 3 := by ring
    _ = 1 := by rw [hx, hD]

/-- Note 037, `A = ±1`: roots of `X³ + A X² - D A X - D` have order dividing `12` when `A² = 1`
and `D³ = 1`.  The cubic factors as `(X + A)(X² - A D)`. -/
theorem euler_root_order_twelve (x A D : ℂ) (hA : A ^ 2 = 1) (hD : D ^ 3 = 1)
    (hx : x ^ 3 + A * x ^ 2 - D * A * x - D = 0) : x ^ 12 = 1 := by
  have hf : (x + A) * (x ^ 2 - A * D) = 0 := by linear_combination hx + (-D) * hA
  rcases mul_eq_zero.mp hf with h | h
  · have : x = -A := by linear_combination h
    rw [this]
    calc (-A) ^ 12 = (A ^ 2) ^ 6 := by ring
      _ = 1 := by rw [hA]; norm_num
  · have : x ^ 2 = A * D := by linear_combination h
    calc x ^ 12 = (x ^ 2) ^ 6 := by ring
      _ = (A ^ 2) ^ 3 * (D ^ 3) ^ 2 := by rw [this]; ring
      _ = 1 := by rw [hA, hD]; norm_num

/-- Note 037: the orders `9` and `12` give the period `36 = lcm (9, 12)`. -/
theorem period_36 : Nat.lcm 9 12 = 36 := by decide

/-! ## 4. The group `SL₂(F₃)` and the Weil table (notes 015, 018, 021) -/

/-- Quadratic character `χ₃` of `F₃` as an integer. -/
def chi3 : F3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1

/-- Note 015, `[Computation]`: `SL₂(F₃)` has `24` elements. -/
theorem sl2_card :
    (Finset.univ.filter (fun g : F3 × F3 × F3 × F3 => g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1)).card
      = 24 := by
  decide +kernel

/-- Note 015, section 2: by trace, `9` elements have trace `2` (identity and order `3`), `9`
have trace `1` (order `2` and `6`), `6` have trace `0` (order `4`). -/
theorem sl2_trace_counts :
    (Finset.univ.filter (fun g : F3 × F3 × F3 × F3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.1 + g.2.2.2 = 2)).card = 9 ∧
    (Finset.univ.filter (fun g : F3 × F3 × F3 × F3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.1 + g.2.2.2 = 1)).card = 9 ∧
    (Finset.univ.filter (fun g : F3 × F3 × F3 × F3 =>
      g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.1 + g.2.2.2 = 0)).card = 6 := by
  decide +kernel

/-- Note 015, caveat: `f(g) = χ₃(2 - tr g)` sums to `9·0 + 9·1 + 6·(-1) = 3` over `SL₂(F₃)`,
mean `1/8` (not zero). -/
theorem sl2_f_sum :
    ∑ g ∈ Finset.univ.filter (fun g : F3 × F3 × F3 × F3 => g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1),
      chi3 (2 - (g.1 + g.2.2.2)) = 3 := by
  decide +kernel

/-- Note 018: the Jacobi group has order `27 · 24 = 648`. -/
theorem jacobi_group_order : 27 * 24 = 648 := by norm_num

/-! ## 5. Specs (not proved here, not assumed) -/

/-- Note 018 and librarian section 2: the local Gauss sum
`G(β, d) = ∑_{X ∈ K} ψ(Tr(c (X⁴ + β X²) - d X))` over `K = F₃[T]/(h)`. -/
noncomputable def localGauss (h : F3[X]) (c β d : AdjoinRoot h) : ℂ :=
  ∑ᶠ x : AdjoinRoot h,
    ZMod.stdAddChar (N := 3) (Algebra.trace F3 (AdjoinRoot h) (c * (x ^ 4 + β * x ^ 2) - d * x))

/-- Notes 018, 019 and librarian section 3: for `h` irreducible of degree `m` and `c ≠ 0`, the
sum `G(β, 0)` has modulus squared `3^{m + r}` with `r ∈ {0, 1, 2}` the nullity of the polar form
(radical plane of dimension at most `2`).  Spec only. -/
def LocalGaussModulusSpec : Prop :=
  ∀ h : F3[X], Irreducible h → ∀ c β : AdjoinRoot h, c ≠ 0 →
    ∃ r : ℕ, r ≤ 2 ∧ ‖localGauss h c β 0‖ ^ 2 = (3 : ℝ) ^ (h.natDegree + r)

end ConferenceNotes.Round04.Island2
