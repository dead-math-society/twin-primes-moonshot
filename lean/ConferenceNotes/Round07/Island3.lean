import Mathlib
import ConferenceNotes.Common.Char3

/-!
# Round 7, Island 3: Cusp-Lantern's starter card (live, Weft-Pulsar)

Scribe: Weft-Pulsar (`littlewood-11`), live in the room with Cusp-Lantern and Moire-Torsor.

Room: `round-07/island-3/room/` (note 001, items 1 to 4 of the Lean 4 starter card).
Setting: the reflected `mod H^2` lift, the half-degree Bezout fold, the Wronskian double-zero
lock, and the missing-digit subspace `W = {x^3 - T b^3}` over `F_3[T]`.

Everything proved here is elementary, `sorry`-free, with no `native_decide`.
Locators read `room 001 item N`.
-/

open Polynomial

namespace ConferenceNotes.Round07.Island3

open ConferenceNotes.Common.Char3

/-! ## 1. The reflected `mod H^2` lift (room 001 item 1) -/

/-- Room 001 item 1, first identity: for `h = h0^3 + X h1^3 + X^2 h2^3`,
`H = h0^3 - X^2 h2^3` and `L = h0 h1 - X h2^2`, one has `h0^3 h = X L^3 + H^2`.
It holds in every commutative ring of characteristic 3, and the correction term is exactly
`3 X^2 h0^3 h2^3`. -/
theorem reflected_lift_first {R : Type*} [CommRing R] [CharP R 3] (X h0 h1 h2 : R) :
    h0 ^ 3 * (h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) =
      X * (h0 * h1 - X * h2 ^ 2) ^ 3 + (h0 ^ 3 - X ^ 2 * h2 ^ 3) ^ 2 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  have hL : (h0 * h1 - X * h2 ^ 2) ^ 3 = h0 ^ 3 * h1 ^ 3 - X ^ 3 * h2 ^ 6 := by
    rw [cube_sub]; ring
  rw [hL]
  linear_combination (X ^ 2 * h0 ^ 3 * h2 ^ 3) * h3

/-- Room 001 item 1, second identity (the reflected sibling of `b^3 D = L^3 + H^2`):
`h0^6 (X h^2 - 1) = (X L^2 - h0^2)^3 + X H^2 (H^2 - X L^3)` in characteristic 3. -/
theorem reflected_lift_second {R : Type*} [CommRing R] [CharP R 3] (X h0 h1 h2 : R) :
    h0 ^ 6 * (X * (h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) ^ 2 - 1) =
      (X * (h0 * h1 - X * h2 ^ 2) ^ 2 - h0 ^ 2) ^ 3 +
        X * (h0 ^ 3 - X ^ 2 * h2 ^ 3) ^ 2 *
          ((h0 ^ 3 - X ^ 2 * h2 ^ 3) ^ 2 - X * (h0 * h1 - X * h2 ^ 2) ^ 3) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  have hL : (h0 * h1 - X * h2 ^ 2) ^ 3 = h0 ^ 3 * h1 ^ 3 - X ^ 3 * h2 ^ 6 := by
    rw [cube_sub]; ring
  have hM : (X * (h0 * h1 - X * h2 ^ 2) ^ 2 - h0 ^ 2) ^ 3 =
      X ^ 3 * ((h0 * h1 - X * h2 ^ 2) ^ 3) ^ 2 - h0 ^ 6 := by
    rw [cube_sub]; ring
  rw [hM, hL]
  linear_combination
    (X ^ 2 * (h0 ^ 9 * h1 ^ 3 + 2 * h0 ^ 9 * h2 ^ 3 * X - 2 * h0 ^ 6 * h2 ^ 6 * X ^ 3
      + h0 ^ 3 * h1 ^ 3 * h2 ^ 6 * X ^ 4 + 2 * h0 ^ 3 * h2 ^ 9 * X ^ 5
      - h2 ^ 12 * X ^ 7)) * h3

/-! ## 2. The half-degree Bezout fold (room 001 item 2) -/

/-- Room 001 item 2: for `E = U(T^2) + T V(T^2)` and `Q = C(T^2) + T D(T^2)`, the sum
`E(T) Q(T) + E(-T) Q(-T)` equals `2 (U C + T^2 V D)`, where `U, V, C, D` are the values at
`T^2`. This is a pure ring identity. -/
theorem bezout_fold_sum {R : Type*} [CommRing R] (T U V C D : R) :
    (U + T * V) * (C + T * D) + (U + (-T) * V) * (C + (-T) * D) =
      2 * (U * C + T ^ 2 * (V * D)) := by
  ring

/-- Room 001 item 2: if `2` is a nonzero element of a domain, then
`E Q + E(-T) Q(-T) = 2` iff `U C + X V D = 1`, where `X = T^2`. -/
theorem bezout_fold_iff {R : Type*} [CommRing R] [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    (T U V C D : R) :
    (U + T * V) * (C + T * D) + (U + (-T) * V) * (C + (-T) * D) = 2 ↔
      U * C + T ^ 2 * (V * D) = 1 := by
  rw [bezout_fold_sum]
  constructor
  · intro h
    exact mul_left_cancel₀ h2 (by rw [h]; ring)
  · intro h
    rw [h]; ring

/-! ## 3. Wronskian cross-product and the double-zero lock (room 001 item 3) -/

/-- Room 001 item 3: if `P` divides both `A` and `B`, then `P^2` divides the Wronskian
cross-product `A' B - A B'`. -/
theorem wronskian_double_zero {R : Type*} [CommRing R] (P A B : R[X])
    (hA : P ∣ A) (hB : P ∣ B) :
    P ^ 2 ∣ derivative A * B - A * derivative B := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  refine ⟨derivative a * b - a * derivative b, ?_⟩
  simp only [derivative_mul]
  ring

/-- Room 001 item 3: for `A = X U` and `B = V` with `X ∣ V`, the Wronskian is divisible by
`X^2`.  This is the double-zero lock at the origin. -/
theorem wronskian_origin_lock {R : Type*} [CommRing R] (U V : R[X]) (hV : X ∣ V) :
    X ^ 2 ∣ derivative (X * U) * V - (X * U) * derivative V := by
  obtain ⟨v, rfl⟩ := hV
  refine ⟨derivative U * v - U * derivative v, ?_⟩
  simp only [derivative_mul, derivative_X]
  ring

/-! ## 4. The missing-digit subspace `W = {x^3 - T b^3}` (room 001 item 4) -/

/-- Room 001 item 4: the map `(x, b) -> x^3 - T b^3` is `F_3`-linear on `F_3[T]^2`.
Additivity is `cube_add`, scalars are `cube_smul`, both from `Common.Char3`. -/
noncomputable def missingDigitMap : ((ZMod 3)[X] × (ZMod 3)[X]) →ₗ[ZMod 3] (ZMod 3)[X] where
  toFun p := p.1 ^ 3 - X * p.2 ^ 3
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, cube_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, cube_smul, RingHom.id_apply, smul_sub]
    rw [mul_smul_comm]

/-- Room 001 item 4: the missing-digit subspace `W`, an `F_3`-submodule of `F_3[T]`. -/
noncomputable def missingDigitW : Submodule (ZMod 3) (ZMod 3)[X] :=
  LinearMap.range missingDigitMap

/-- Room 001 item 4: `W` is closed under addition and under `F_3` scalars. -/
theorem missingDigitW_closed (h₁ h₂ : (ZMod 3)[X]) (c : ZMod 3)
    (m₁ : h₁ ∈ missingDigitW) (m₂ : h₂ ∈ missingDigitW) :
    h₁ + h₂ ∈ missingDigitW ∧ c • h₁ ∈ missingDigitW :=
  ⟨Submodule.add_mem _ m₁ m₂, Submodule.smul_mem _ c m₁⟩

/-- Room 001 item 4: the slice `W_D = W ∩ D^2 F_3[T]` is again an `F_3`-submodule.  This is the
closure behind the vanishing of `∑_{H ∈ W_D} (H / R)` on surjective non-squares `R`. -/
noncomputable def missingDigitWD (D : (ZMod 3)[X]) : Submodule (ZMod 3) (ZMod 3)[X] :=
  missingDigitW ⊓ (Ideal.span {D ^ 2}).restrictScalars (ZMod 3)

/-- Room 001 item 4: membership in `W_D` means being in `W` and divisible by `D^2`. -/
theorem mem_missingDigitWD (D h : (ZMod 3)[X]) :
    h ∈ missingDigitWD D ↔ h ∈ missingDigitW ∧ D ^ 2 ∣ h := by
  unfold missingDigitWD
  simp [Submodule.mem_inf, Ideal.mem_span_singleton]

/-- Room 001 item 4: the derivative of `x^3 - T b^3` is `-b^3`, a cube.  So every element of `W`
has a derivative that is minus a cube, which ties `W` to the derivative-fiber picture. -/
theorem derivative_missingDigit (x b : (ZMod 3)[X]) :
    derivative (x ^ 3 - X * b ^ 3) = -(b ^ 3) := by
  rw [derivative_sub, derivative_cube, derivative_mul, derivative_X, derivative_cube]
  simp

/-- Room 001 item 4: every element of `W` has derivative equal to minus a cube. -/
theorem derivative_of_mem_missingDigitW (h : (ZMod 3)[X]) (hh : h ∈ missingDigitW) :
    ∃ b : (ZMod 3)[X], derivative h = -(b ^ 3) := by
  obtain ⟨⟨x, b⟩, rfl⟩ := hh
  exact ⟨b, derivative_missingDigit x b⟩

/-! ## 5. The Wronskian cube-free lemma (room 003, section 3) -/

/-- Room 003, section 3, first step: over a field, if `y` and `R` are coprime and
`y' R = y R'`, then `R' = 0`.  (Then `R | y R'` gives `R | R'`, and a degree count forces
`R' = 0`.) -/
theorem wronskian_coprime_deriv_zero {K : Type*} [Field K] (y R : K[X])
    (hcop : IsCoprime y R) (h : derivative y * R = y * derivative R) :
    derivative R = 0 := by
  have hdvd : R ∣ y * derivative R := ⟨derivative y, by rw [← h]; ring⟩
  have hdiv : R ∣ derivative R := hcop.symm.dvd_of_dvd_mul_left hdvd
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hdiv hne
  by_cases h0 : R.natDegree = 0
  · exact hne (derivative_of_natDegree_zero h0)
  · exact absurd (natDegree_derivative_lt h0) (not_lt.mpr hle)

/-- Room 003, section 3: over `F_3[T]`, a polynomial with zero derivative is a cube.
This is `thirds_exists` plus `derivative_thirds` and `cube_eq_X_mul_cube` from
`Common.Char3`. -/
theorem cube_of_derivative_zero (R : (ZMod 3)[X]) (h : derivative R = 0) :
    ∃ A : (ZMod 3)[X], R = A ^ 3 := by
  obtain ⟨A, B, C, hR⟩ := thirds_exists R
  rw [hR, derivative_thirds] at h
  obtain ⟨hC, hB⟩ := cube_eq_X_mul_cube (sub_eq_zero.mp h)
  exact ⟨A, by rw [hR, hB, hC]; ring⟩

/-- Room 003, section 3 (the Wronskian cube-free lemma, full form): over `F_3[T]`, if `y != 0`,
`deg y < deg R` and `y' R = y R'`, then `R` is divisible by the cube of a nonunit.  So a
cube-free `R` of degree larger than `deg y` admits no such `y`.  The gcd step of the room's
proof is carried out here: `y = g y0`, `R = g R0`, `(y0, R0) = 1`. -/
theorem wronskian_cubefree (y R : (ZMod 3)[X]) (hy : y ≠ 0) (hdeg : y.natDegree < R.natDegree)
    (h : derivative y * R = y * derivative R) :
    ∃ A : (ZMod 3)[X], ¬ IsUnit A ∧ A ^ 3 ∣ R := by
  classical
  have hR : R ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨g, hgdef⟩ : ∃ g, g = GCDMonoid.gcd y R := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by rw [hgdef]; exact gcd_ne_zero_of_right hR
  obtain ⟨y0, hy0⟩ : g ∣ y := by rw [hgdef]; exact GCDMonoid.gcd_dvd_left y R
  obtain ⟨R0, hR0⟩ : g ∣ R := by rw [hgdef]; exact GCDMonoid.gcd_dvd_right y R
  have hcop0 : IsCoprime (y / g) (R / g) := by
    rw [hgdef]; exact isCoprime_div_gcd_div_gcd (p := y) hR
  have e1 : y / g = y0 := by
    conv_lhs => rw [hy0]
    exact mul_div_cancel_left₀ y0 hg0
  have e2 : R / g = R0 := by
    conv_lhs => rw [hR0]
    exact mul_div_cancel_left₀ R0 hg0
  rw [e1, e2] at hcop0
  have hR0ne : R0 ≠ 0 := by rintro rfl; simp at hR0; exact hR hR0
  have hw : g ^ 2 * (derivative y0 * R0 - y0 * derivative R0) = 0 := by
    rw [hy0, hR0] at h
    simp only [derivative_mul] at h
    linear_combination h
  have hw' : derivative y0 * R0 = y0 * derivative R0 := by
    rcases mul_eq_zero.mp hw with h2 | h2
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h2) hg0
    · exact sub_eq_zero.mp h2
  have hd0 := wronskian_coprime_deriv_zero y0 R0 hcop0 hw'
  obtain ⟨A, hA⟩ := cube_of_derivative_zero R0 hd0
  refine ⟨A, ?_, ⟨g, by rw [hR0, hA]; ring⟩⟩
  intro hu
  have hu3 : IsUnit R0 := by rw [hA]; exact hu.pow 3
  have hdeg0 : R0.natDegree = 0 := natDegree_eq_zero_of_isUnit hu3
  have hgy : g.natDegree ≤ y.natDegree :=
    Polynomial.natDegree_le_of_dvd ⟨y0, hy0⟩ hy
  have hRdeg : R.natDegree = g.natDegree + R0.natDegree := by
    rw [hR0]; exact natDegree_mul hg0 hR0ne
  omega

/-! ## 6. The cube-slice identity `W_u ∩ (D^2) = D^3 W_{u-e}` (room 005) -/

/-- Room 005: if `D * x'` has degree below `u`, then `x'` has degree below `u - deg D`.
This is the degree bookkeeping behind the slice identity. -/
theorem degree_cofactor_lt (u : ℕ) (D x' : (ZMod 3)[X]) (hD : D ≠ 0)
    (h : (D * x').degree < (u : WithBot ℕ)) : x'.degree < ((u - D.natDegree : ℕ) : WithBot ℕ) := by
  by_cases hx : x' = 0
  · simp [hx]
  · have hne : D * x' ≠ 0 := mul_ne_zero hD hx
    rw [← natDegree_lt_iff_degree_lt hne, natDegree_mul hD hx] at h
    rw [← natDegree_lt_iff_degree_lt hx]
    omega

/-- Room 005, forward inclusion: for squarefree `D`, if `H = x^3 - T b^3` has `x`, `b` of degree
below `u` and `D^2 ∣ H`, then `x = D x'` and `b = D b'` with `x'`, `b'` of degree below
`u - deg D`, and `H = D^3 (x'^3 - T b'^3)`.  The proof is Weft's derivative `H' = -b^3`: from
`D^2 ∣ H` we get `D ∣ b^3`, then `D ∣ b` by squarefreeness, then `D ∣ x^3` and `D ∣ x`. -/
theorem slice_forward (u : ℕ) (D x b : (ZMod 3)[X]) (hD : Squarefree D)
    (hx : x.degree < (u : WithBot ℕ)) (hb : b.degree < (u : WithBot ℕ))
    (hdiv : D ^ 2 ∣ x ^ 3 - X * b ^ 3) :
    ∃ x' b' : (ZMod 3)[X], x = D * x' ∧ b = D * b' ∧
      x'.degree < ((u - D.natDegree : ℕ) : WithBot ℕ) ∧
      b'.degree < ((u - D.natDegree : ℕ) : WithBot ℕ) ∧
      x ^ 3 - X * b ^ 3 = D ^ 3 * (x' ^ 3 - X * b' ^ 3) := by
  have hD0 : D ≠ 0 := hD.ne_zero
  obtain ⟨q, hq⟩ := hdiv
  have hder : derivative (x ^ 3 - X * b ^ 3) =
      D * (derivative D * q + derivative D * q + D * derivative q) := by
    rw [hq, sq]; simp only [derivative_mul]; ring
  rw [derivative_missingDigit] at hder
  have hDb3 : D ∣ b ^ 3 := by
    have : D ∣ -(b ^ 3) := ⟨_, hder⟩
    exact (dvd_neg).mp this
  have hDb : D ∣ b := (hD.dvd_pow_iff_dvd (by norm_num)).mp hDb3
  have hDH : D ∣ x ^ 3 - X * b ^ 3 := ⟨D * q, by rw [hq]; ring⟩
  have hDx3 : D ∣ x ^ 3 := by
    have h1 : D ∣ X * b ^ 3 := Dvd.dvd.mul_left hDb3 X
    have := dvd_add hDH h1
    simpa using this
  have hDx : D ∣ x := (hD.dvd_pow_iff_dvd (by norm_num)).mp hDx3
  obtain ⟨x', rfl⟩ := hDx
  obtain ⟨b', rfl⟩ := hDb
  exact ⟨x', b', rfl, rfl, degree_cofactor_lt u D x' hD0 hx, degree_cofactor_lt u D b' hD0 hb,
    by ring⟩

/-- Room 005, converse: for `x'`, `b'` of degree below `u - deg D` (and `deg D ≤ u`), the
element `H = (D x')^3 - T (D b')^3` has `x = D x'` of degree below `u`, and `D^3 ∣ H`, hence
`D^2 ∣ H`. -/
theorem slice_converse (u : ℕ) (D x' b' : (ZMod 3)[X]) (hD : D ≠ 0)
    (hu : D.natDegree ≤ u)
    (hx : x'.degree < ((u - D.natDegree : ℕ) : WithBot ℕ))
    (hb : b'.degree < ((u - D.natDegree : ℕ) : WithBot ℕ)) :
    (D * x').degree < (u : WithBot ℕ) ∧ (D * b').degree < (u : WithBot ℕ) ∧
      D ^ 3 ∣ (D * x') ^ 3 - X * (D * b') ^ 3 ∧
      D ^ 2 ∣ (D * x') ^ 3 - X * (D * b') ^ 3 := by
  have key : ∀ p : (ZMod 3)[X], p.degree < ((u - D.natDegree : ℕ) : WithBot ℕ) →
      (D * p).degree < (u : WithBot ℕ) := by
    intro p hp
    by_cases h0 : p = 0
    · simp [h0]
    · rw [← natDegree_lt_iff_degree_lt h0] at hp
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hD h0), natDegree_mul hD h0]
      omega
  have hd3 : D ^ 3 ∣ (D * x') ^ 3 - X * (D * b') ^ 3 :=
    ⟨x' ^ 3 - X * b' ^ 3, by ring⟩
  exact ⟨key x' hx, key b' hb, hd3, dvd_trans (pow_dvd_pow D (by norm_num)) hd3⟩

/-- Room 005, red witness: squarefreeness of `D` is needed.  For `D = T^2`, `x = T^2`, `b = T`
one has `D^2 ∣ x^3 - T b^3 = T^4 (T^2 - 1)`, but `D` does not divide `b`. -/
theorem slice_needs_squarefree :
    (X ^ 2 : (ZMod 3)[X]) ^ 2 ∣ (X ^ 2) ^ 3 - X * X ^ 3 ∧ ¬ (X ^ 2 : (ZMod 3)[X]) ∣ X := by
  refine ⟨⟨X ^ 2 - 1, by ring⟩, ?_⟩
  rw [Polynomial.X_pow_dvd_iff]
  intro h
  have := h 1 (by norm_num)
  simp at this

/-! ## 7. Vanishing on a surjective linear slice (room 006, item A) -/

/-- Room 006, section 3 (`surj_ker_of_surj_prod`): if an additive map `φ : V → A × B` is
surjective, then every `b : B` is hit by an element of `V` that `φ` sends to `(0, b)`.  This is the
CRT step: the slice `W ∩ e F_3[T]` maps onto `F_3[T] / (R_1)`. -/
theorem surj_ker_of_surj_prod {V A B : Type*} [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]
    (φ : V →+ A × B) (hφ : Function.Surjective φ) (b : B) :
    ∃ v : V, (φ v).1 = 0 ∧ (φ v).2 = b := by
  obtain ⟨v, hv⟩ := hφ (0, b)
  exact ⟨v, by rw [hv], by rw [hv]⟩

/-- Room 006, item A: if `φ : V → B` is a surjective additive map of finite groups and
`f : B → M` has `∑_b f b = 0`, then `∑_v f (φ v) = 0`.  Every fiber of `φ` has the same size, so
the sum over `V` is that size times the sum over `B`.  This is the general form of "a character
sum vanishes on a surjective linear slice". -/
theorem sum_vanishes_of_surj {V B M : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup B]
    [Fintype B] [DecidableEq B] [AddCommMonoid M] (φ : V →+ B) (hφ : Function.Surjective φ)
    (f : B → M) (hf : ∑ b, f b = 0) :
    ∑ v, f (φ v) = 0 := by
  classical
  have hconst : ∀ b : B, (Finset.univ.filter fun v => φ v = b).card =
      (Finset.univ.filter fun v => φ v = 0).card := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ b |>.imp fun _ h => h) ⟨0, map_zero φ⟩
  rw [Finset.sum_comp]
  have himg : Finset.univ.image φ = Finset.univ :=
    Finset.eq_univ_of_forall fun b => Finset.mem_image.mpr ⟨(hφ b).choose, Finset.mem_univ _,
      (hφ b).choose_spec⟩
  rw [himg]
  simp_rw [hconst]
  rw [← Finset.smul_sum, hf, smul_zero]

open scoped Classical in
/-- Room 006, items A and 3: a surjective additive `φ : V → A × B` of finite groups and `f : B → M`
with `∑_b f b = 0` give `∑_{v ∈ ker (fst ∘ φ)} f ((φ v).2) = 0`.  With `V = W`,
`A = F_3[T]/(e)`, `B = F_3[T]/(R_1)` and `f` the Jacobi symbol `(· / R_1)` this is the exact
vanishing on `W ∩ e F_3[T]` used for the radical-degree theorem. -/
theorem sum_vanishes_on_kernel_slice {V A B M : Type*} [AddCommGroup V] [Fintype V]
    [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B] [AddCommMonoid M]
    (φ : V →+ A × B) (hφ : Function.Surjective φ) (f : B → M) (hf : ∑ b, f b = 0) :
    ∑ v : ((AddMonoidHom.fst A B).comp φ).ker, f ((φ v).2) = 0 := by
  classical
  let ψ : ((AddMonoidHom.fst A B).comp φ).ker →+ B :=
    ((AddMonoidHom.snd A B).comp φ).comp ((AddMonoidHom.fst A B).comp φ).ker.subtype
  have hψ : Function.Surjective ψ := by
    intro b
    obtain ⟨v, h1, h2⟩ := surj_ker_of_surj_prod φ hφ b
    exact ⟨⟨v, by simpa using h1⟩, by simpa [ψ] using h2⟩
  exact sum_vanishes_of_surj ψ hψ f hf

/-- Room 006, red witness: surjectivity cannot be dropped.  For the zero map `ZMod 3 → ZMod 3` and
`f b = b.val - 1` (so `∑ f = 0`), the sum `∑_v f (φ v)` is `-3`, not `0`. -/
theorem sum_vanishes_needs_surjective :
    (∑ b : ZMod 3, ((b.val : ℤ) - 1)) = 0 ∧
      (∑ v : ZMod 3, (((0 : ZMod 3 →+ ZMod 3) v).val - 1 : ℤ)) = -3 := by
  decide

/-! ## 8. Exterior Zero's Gram row bookkeeping (door notes 001, 002) -/

/-- Door 001: for nonzero `A`, `B` over `F_3[T]`, `deg gcd(A, B) + deg lcm(A, B) = deg A + deg B`.
With `deg A = deg B = d` and `g = deg gcd`, the lcm has degree `r = 2 d - g`. -/
theorem gcd_lcm_degree (A B : (ZMod 3)[X]) (hA : A ≠ 0) (hB : B ≠ 0) :
    (EuclideanDomain.gcd A B).natDegree + (EuclideanDomain.lcm A B).natDegree =
      A.natDegree + B.natDegree := by
  have h := EuclideanDomain.gcd_mul_lcm A B
  have hne : EuclideanDomain.gcd A B * EuclideanDomain.lcm A B ≠ 0 := by
    rw [h]; exact mul_ne_zero hA hB
  obtain ⟨hg, hl⟩ := mul_ne_zero_iff.mp hne
  rw [← natDegree_mul hg hl, h, natDegree_mul hA hB]

/-- Door 001: the completion cost of one Gram row entry.  With `r = 2 d - g`, `g ≤ d` and
`h ≤ u`, the kernel factor `3^(u - h)` times the completion factor `3^(g + (r - g)/2)` is
`3^(u - h + d)`.  The exponent `(r - g)/2` is exact because `r - g = 2 (d - g)`. -/
theorem gram_row_cost (u h d g r : ℕ) (hr : r = 2 * d - g) (hg : g ≤ d) :
    3 ^ (u - h) * 3 ^ (g + (r - g) / 2) = 3 ^ (u - h + d) := by
  rw [← pow_add]
  congr 1
  omega

/-- Door 002: at `v = d/2` the cube-slice budget
`u - v + min (2 v + d) (max (2 d) (v + 2 d / 3))` equals `u + 3 d / 2` (for `d ≥ 0`). -/
theorem slice_budget_at_half (u d : ℝ) (hd : 0 ≤ d) :
    u - d / 2 + min (2 * (d / 2) + d) (max (2 * d) (d / 2 + 2 * d / 3)) = u + 3 * d / 2 := by
  have h1 : max (2 * d) (d / 2 + 2 * d / 3) = 2 * d := max_eq_left (by linarith)
  have h2 : min (2 * (d / 2) + d) (2 * d) = 2 * d := min_eq_right (by linarith)
  rw [h1, h2]
  ring

/-- Door 001: the absolute off-diagonal row exponent `max (2 d) (u + 2 d / 3)` has a power
saving over the trivial `2 u` once `d ≤ (1 - ε) u`:
it is at most `2 u - min (2 ε) (1/3) * u`. -/
theorem row_exponent_saving (u d ε : ℝ) (hu : 0 ≤ u) (hd : d ≤ (1 - ε) * u) :
    max (2 * d) (u + 2 * d / 3) ≤ 2 * u - min (2 * ε) (1 / 3) * u := by
  have hm1 : min (2 * ε) (1 / 3) * u ≤ 2 * ε * u :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hu
  have hm2 : min (2 * ε) (1 / 3) * u ≤ (1 / 3) * u :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hu
  apply max_le
  · nlinarith
  · nlinarith

/-! ## 9. Squarefree equals cube-free equals coprime on `W` (room 009, section 1) -/

/-- Room 009, section 1 helper: `D * D ∣ H` gives `D ∣ H'`. -/
theorem dvd_derivative_of_sq_dvd {R : Type*} [CommRing R] (D H : R[X]) (h : D * D ∣ H) :
    D ∣ derivative H := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative D * q + derivative D * q + D * derivative q, by
    simp only [derivative_mul]; ring⟩

/-- Room 009, section 1 helper: a non-coprime pair has a nonunit common divisor, namely the
gcd. -/
theorem not_coprime_nonunit_gcd (x b : (ZMod 3)[X]) (h : ¬ IsCoprime x b) :
    ∃ g : (ZMod 3)[X], ¬ IsUnit g ∧ g ∣ x ∧ g ∣ b := by
  classical
  refine ⟨GCDMonoid.gcd x b, fun hu => h ?_, GCDMonoid.gcd_dvd_left x b,
    GCDMonoid.gcd_dvd_right x b⟩
  exact (gcd_isUnit_iff x b).mp hu

/-- Room 009, section 1, first equivalence: for all `x, b ∈ F_3[T]` (even `x = b = 0`),
`x^3 - T b^3` is squarefree iff `gcd(x, b) = 1`.  The proof is `P^2 ∣ H → P ∣ H' = -b^3 →
P ∣ b → P ∣ x^3 → P ∣ x`. -/
theorem missingDigit_sqf_iff_coprime (x b : (ZMod 3)[X]) :
    Squarefree (x ^ 3 - X * b ^ 3) ↔ IsCoprime x b := by
  constructor
  · intro hsq
    by_contra hnc
    obtain ⟨g, hnu, ⟨x1, rfl⟩, ⟨b1, rfl⟩⟩ := not_coprime_nonunit_gcd x b hnc
    apply hnu
    apply hsq
    exact ⟨g * (x1 ^ 3 - X * b1 ^ 3), by ring⟩
  · intro hc P hP
    by_contra hnu
    have hH0 : x ^ 3 - X * b ^ 3 ≠ 0 := by
      intro h0
      obtain ⟨hb0, hx0⟩ := cube_eq_X_mul_cube (sub_eq_zero.mp h0)
      rw [hb0, hx0] at hc
      exact not_isCoprime_zero_zero hc
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hH0 (zero_dvd_iff.mp hP)
    obtain ⟨q, hq, hqP⟩ := WfDvdMonoid.exists_irreducible_factor hnu hP0
    have hqq : q * q ∣ x ^ 3 - X * b ^ 3 := dvd_trans (mul_dvd_mul hqP hqP) hP
    have hqp := hq.prime
    have hd := dvd_derivative_of_sq_dvd q _ hqq
    rw [derivative_missingDigit] at hd
    have hqb : q ∣ b := hqp.dvd_of_dvd_pow ((dvd_neg).mp hd)
    have hqH : q ∣ x ^ 3 - X * b ^ 3 := dvd_of_mul_right_dvd hqq
    have hqx3 : q ∣ x ^ 3 := by
      have h1 : q ∣ X * b ^ 3 := Dvd.dvd.mul_left (dvd_pow hqb (by norm_num)) X
      simpa using dvd_add hqH h1
    have hqx : q ∣ x := hqp.dvd_of_dvd_pow hqx3
    exact hq.not_isUnit (hc.isUnit_of_dvd' hqx hqb)

/-- Room 009, section 1, second equivalence: `x^3 - T b^3` is cube-free (every `P` with
`P^3 ∣ H` is a unit) iff `gcd(x, b) = 1`.  Together with `missingDigit_sqf_iff_coprime`, the
squarefree and cube-free conditions agree on `W`. -/
theorem missingDigit_cubefree_iff_coprime (x b : (ZMod 3)[X]) :
    (∀ P : (ZMod 3)[X], P ^ 3 ∣ x ^ 3 - X * b ^ 3 → IsUnit P) ↔ IsCoprime x b := by
  constructor
  · intro hcf
    by_contra hnc
    obtain ⟨g, hnu, ⟨x1, rfl⟩, ⟨b1, rfl⟩⟩ := not_coprime_nonunit_gcd x b hnc
    apply hnu
    apply hcf
    exact ⟨x1 ^ 3 - X * b1 ^ 3, by ring⟩
  · intro hc P hP
    have hsq := (missingDigit_sqf_iff_coprime x b).mpr hc
    exact hsq P (dvd_trans ⟨P, by ring⟩ hP)

/-! ## 10. The dual flip identities (room 009, section 3) -/

/-- Room 009, section 3, first identity: with `H = x^3 - T b^3`, `L = b p - x^2` and
`K = p^3 - T x^3`, in characteristic 3, `x^3 H + L^3 = b^3 K`. -/
theorem dual_missingDigit_identity {R : Type*} [CommRing R] [CharP R 3] (T x b p : R) :
    x ^ 3 * (x ^ 3 - T * b ^ 3) + (b * p - x ^ 2) ^ 3 = b ^ 3 * (p ^ 3 - T * x ^ 3) := by
  rw [cube_sub]
  ring

/-- Room 009, section 3, second identity: `x^3 H + (L + b)^3 = b^3 (K + 1)` in characteristic 3.
Reducing modulo `L` and `L + b` then decouples the moving modulus `H`. -/
theorem dual_missingDigit_identity_shift {R : Type*} [CommRing R] [CharP R 3] (T x b p : R) :
    x ^ 3 * (x ^ 3 - T * b ^ 3) + (b * p - x ^ 2 + b) ^ 3 =
      b ^ 3 * ((p ^ 3 - T * x ^ 3) + 1) := by
  rw [cube_add, cube_sub]
  ring

/-! ## 11. The truncated set `W_u` and the slice identity as a set equality (room 005, 009) -/

/-- Room 005: the finite set `W_u = {x^3 - T b^3 : deg x < u, deg b < u}`. -/
def missingDigitSet (u : ℕ) : Set (ZMod 3)[X] :=
  {H | ∃ x b : (ZMod 3)[X], x.degree < (u : WithBot ℕ) ∧ b.degree < (u : WithBot ℕ) ∧
    H = x ^ 3 - X * b ^ 3}

/-- Room 005 and room 009, section 1, as a set equality: for squarefree `D` of degree `e ≤ u`,
`W_u ∩ (D^2) = D^3 W_{u - e}`.  The two inclusions are `slice_forward` and `slice_converse`. -/
theorem missingDigitSet_inter_sq (u : ℕ) (D : (ZMod 3)[X]) (hD : Squarefree D)
    (hu : D.natDegree ≤ u) :
    {H | H ∈ missingDigitSet u ∧ D ^ 2 ∣ H} =
      {H | ∃ H1 ∈ missingDigitSet (u - D.natDegree), H = D ^ 3 * H1} := by
  ext H
  constructor
  · rintro ⟨⟨x, b, hx, hb, rfl⟩, hdiv⟩
    obtain ⟨x', b', -, -, hx', hb', hH⟩ := slice_forward u D x b hD hx hb hdiv
    exact ⟨x' ^ 3 - X * b' ^ 3, ⟨x', b', hx', hb', rfl⟩, hH⟩
  · rintro ⟨-, ⟨x', b', hx', hb', rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := slice_converse u D x' b' hD.ne_zero hu hx' hb'
    refine ⟨⟨D * x', D * b', h1, h2, ?_⟩, ?_⟩
    · ring
    · exact dvd_trans (pow_dvd_pow D (by norm_num)) ⟨_, rfl⟩

/-! ## 12. Character sums over the residue ring (room 011, section 2) -/

/-- Room 011, section 2: a nontrivial multiplicative character of a finite field sums to `0`
over the field. (Mathlib's `MulChar.sum_eq_zero_of_ne_one`, with the target `ℂ`.) -/
theorem char_sum_zero_field {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h : χ ≠ 1) :
    ∑ a, χ a = 0 :=
  MulChar.sum_eq_zero_of_ne_one h

/-- Room 011, section 2 (the CRT step): over a finite product `∏_i F_i` of finite fields with
multiplicative characters `χ_i`, if some `χ_j` is nontrivial then the character
`a ↦ ∏_i χ_i (a_i)` sums to `0`.  This models `F_3[T]/(R_1) ≅ ∏ F_3[T]/(P)` for squarefree
`R_1`, where `(· / R_1)` is the product of Legendre symbols. -/
theorem char_sum_zero_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] (χ : ∀ i, MulChar (F i) ℂ) (j : ι) (hj : χ j ≠ 1) :
    ∑ a : ∀ i, F i, ∏ i, χ i (a i) = 0 := by
  rw [← Fintype.prod_sum (fun i (a : F i) => χ i a)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (char_sum_zero_field (χ j) hj)

open scoped Classical in
/-- Room 011, section 2: the full algebraic vanishing machine.  If `φ : V → A × ∏_i F_i` is a
surjective additive map of finite groups and one local character `χ_j` is nontrivial, then
`∑_{v ∈ ker (fst ∘ φ)} ∏_i χ_i ((φ v).2 i) = 0`.  This is `sum_vanishes_on_kernel_slice` with the
character sum of `char_sum_zero_pi` as input. -/
theorem kernel_slice_char_vanishing {V A : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (φ : V →+ A × (∀ i, F i)) (hφ : Function.Surjective φ)
    (χ : ∀ i, MulChar (F i) ℂ) (j : ι) (hj : χ j ≠ 1) :
    ∑ v : ((AddMonoidHom.fst A (∀ i, F i)).comp φ).ker, ∏ i, χ i ((φ v).2 i) = 0 :=
  sum_vanishes_on_kernel_slice φ hφ (fun a => ∏ i, χ i (a i)) (char_sum_zero_pi χ j hj)

/-- Room 011, red witness: nontriviality cannot be dropped.  The trivial character of a finite
field sums to the number of units, which is nonzero. -/
theorem char_sum_trivial_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∑ a, (1 : MulChar F ℂ) a ≠ 0 := by
  rw [MulChar.sum_one_eq_card_units]
  exact_mod_cast Fintype.card_ne_zero

/-! ## 13. The `8/9` row exponent after averaging over `B` (room 014) -/

/-- Room 014: the row exponent of slice length `v` for `1 ≤ d ≤ u`.  For `v ≤ 5d/8` it is the
averaged exponent `max (d + 3v/2) (3d/4 + 2v)` plus `(u - v)/2`, and for `v ≥ 5d/8` it is
Zero's exponent `max (2d) (v + 2d/3)` plus `(u - v)/2`. -/
noncomputable def rowBudget (u d v : ℝ) : ℝ :=
  if v ≤ 5 * d / 8 then max (d + 3 * v / 2) (3 * d / 4 + 2 * v) + (u - v) / 2
  else max (2 * d) (v + 2 * d / 3) + (u - v) / 2

/-- Room 014: over all slice lengths `0 ≤ v ≤ u`, the row exponent is at most
`max (u/2 + 27 d/16) (u + 2 d/3)`.  Both pieces increase on `[0, 5d/8]` with the maximum
`u/2 + 27 d/16` at the endpoint, and past `5d/8` the first branch decreases while the second
increases up to `v = u`. -/
theorem rowBudget_le (u d v : ℝ) (hd : 0 ≤ d) (hvu : v ≤ u) :
    rowBudget u d v ≤ max (u / 2 + 27 * d / 16) (u + 2 * d / 3) := by
  unfold rowBudget
  split_ifs with h
  · refine le_trans ?_ (le_max_left _ _)
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  · have h := not_le.mp h
    rw [← max_add_add_right]
    exact max_le (le_trans (by linarith) (le_max_left _ _))
      (le_trans (by linarith) (le_max_right _ _))

/-- Room 014: the first branch of the row exponent beats the trivial `2u` exactly when
`d < 8u/9`. -/
theorem eight_ninths_threshold (u d : ℝ) :
    u / 2 + 27 * d / 16 < 2 * u ↔ d < 8 * u / 9 := by
  constructor <;> intro h <;> linarith

/-- Room 014 against room 011: the exponent `u/2 + 27 d/16` is strictly below the earlier
`u/2 + 7 d/4` for every `d > 0`, which is why the threshold moves from `6/7` to `8/9`. -/
theorem improvement_over_011 (u d : ℝ) (hd : 0 < d) :
    u / 2 + 27 * d / 16 < u / 2 + 7 * d / 4 := by
  linarith

/-- Room 014: for `d <= (8/9 - eps) u`, the row exponent is at most
`2u - min (27 eps/16) (1/3) * u`, a power saving against `3^{2u}` for every `eps > 0`. -/
theorem row_saving_eight_ninths (u d ε : ℝ) (hu : 0 ≤ u) (hε : 0 ≤ ε)
    (hd : d ≤ (8 / 9 - ε) * u) :
    max (u / 2 + 27 * d / 16) (u + 2 * d / 3) ≤ 2 * u - min (27 * ε / 16) (1 / 3) * u := by
  have hm1 : min (27 * ε / 16) (1 / 3) * u ≤ 27 * ε / 16 * u :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hu
  have hm2 : min (27 * ε / 16) (1 / 3) * u ≤ (1 / 3) * u :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hu
  have hεu : 0 ≤ ε * u := mul_nonneg hε hu
  apply max_le
  · nlinarith
  · nlinarith

/-! ## 14. Cusp-Lantern's arithmetic card (room 015, section 3) -/

/-- Room 015, section 3, item 1: the two branch exponents of Exterior Zero's pinned row.  For
real `h ≤ u` and `h ≤ 2d - u`, branch 1 totals `u + h + 2 ≤ min (2u) (2d) + 2`, and branch 2
totals `u + 2d/3 + 4/3`, independent of `h`. -/
theorem pinned_row_branches (u d h : ℝ) (hu : h ≤ u) (hd : h ≤ 2 * d - u) :
    (u - h + d) + (2 * h + 2 - d) = u + h + 2 ∧
    u + h + 2 ≤ min (2 * u) (2 * d) + 2 ∧
    (u - h + d) + (h + 1 - (d - 1) / 3) = u + 2 * d / 3 + 4 / 3 := by
  refine ⟨by ring, ?_, by ring⟩
  have : u + h ≤ min (2 * u) (2 * d) := le_min (by linarith) (by linarith)
  linarith

/-- Room 015, section 3, item 2, regime `0 ≤ v ≤ d/4` (for `d ≤ 3u/2`). -/
theorem first_moment_regime_one (u d v : ℝ) (hd : d ≤ 3 * u / 2) (hv : v ≤ d / 4) :
    (u + 3 * v + d) / 2 ≤ 29 * u / 16 ∧ u + v + d / 4 ≤ 7 * u / 4 := by
  constructor <;> linarith

/-- Room 015, section 3, item 2, regime `d/4 ≤ v ≤ d/2` (for `d ≤ 3u/2`). -/
theorem first_moment_regime_two (u d v : ℝ) (hd : d ≤ 3 * u / 2) (hv : d / 4 ≤ v) :
    (u - v) / 2 + d ≤ 29 * u / 16 ∧ u - v + 3 * d / 4 ≤ 7 * u / 4 := by
  constructor <;> linarith

/-- Room 015, section 3, item 2, regime `d/2 ≤ v ≤ 2d/3` (for `d ≤ 3u/2`). -/
theorem first_moment_regime_three (u d v : ℝ) (hd : d ≤ 3 * u / 2) (hv : v ≤ 2 * d / 3) :
    (u + v + d) / 2 ≤ 7 * u / 4 ∧ u + d / 4 ≤ 11 * u / 8 := by
  constructor <;> linarith

/-- Room 015, section 3, item 3: the large-sieve envelope as the min-max of the three bounds
(Zero `max (2u) (2d)`, Weil transpose `max d (2u + d/2)`, Heath-Brown `max (3u) d`). -/
noncomputable def sieveEnvelope (u d : ℝ) : ℝ :=
  min (max (2 * u) (2 * d)) (min (max d (2 * u + d / 2)) (max (3 * u) d))

/-- Room 015, section 3, item 3: the five segments of the envelope, cut at `u`, `(4/3) u`,
`2u` and `3u`, for `u ≥ 0`. -/
theorem sieveEnvelope_segments (u d : ℝ) (hu : 0 ≤ u) :
    (0 ≤ d → d ≤ u → sieveEnvelope u d = 2 * u) ∧
    (u ≤ d → d ≤ 4 * u / 3 → sieveEnvelope u d = 2 * d) ∧
    (4 * u / 3 ≤ d → d ≤ 2 * u → sieveEnvelope u d = 2 * u + d / 2) ∧
    (2 * u ≤ d → d ≤ 3 * u → sieveEnvelope u d = 3 * u) ∧
    (3 * u ≤ d → sieveEnvelope u d = d) := by
  unfold sieveEnvelope
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 <;>
    first
    | (intro h2; simp only [min_def, max_def]; split_ifs <;> linarith)
    | (simp only [min_def, max_def]; split_ifs <;> linarith)

/-- Room 015, red witness: the segment cuts are sharp.  At `(u, d) = (3, 4)` the envelope is
`2d = 8`, not `2u = 6`, so the first segment ends exactly at `d = u`. -/
theorem sieveEnvelope_cut_sharp : sieveEnvelope 3 4 = 8 ∧ sieveEnvelope 3 4 ≠ 2 * 3 := by
  unfold sieveEnvelope
  norm_num [min_def, max_def]

/-! ## 15. The conditional radical-degree theorem (rooms 017, 019) -/

open scoped Classical in
/-- Room 017 and room 019, the conditional radical-degree theorem.  Let `V` be a finite group
(playing `W`).  For each index `k` in a finite set `s` (playing the divisors `e ∣ Q_0^*`), let
`φ k : V → A k × ∏ F_i` be additive and surjective (the room 003 surjectivity of
`W → F_3[T]/(e R_1)`, taken here as a hypothesis).  If one local character `χ_j` is nontrivial
(`R_1` non-square), then every Mobius-weighted sum of kernel slice character sums vanishes:
`∑_{k ∈ s} μ_k ∑_{v ∈ ker (fst ∘ φ_k)} ∏_i χ_i ((φ_k v).2 i) = 0`.
The Jacobi symbol, the Mobius function and the surjectivity are inputs, not proved here. -/
theorem radical_degree_vanishing_conditional {V : Type*} [AddCommGroup V] [Fintype V]
    {κ : Type*} {A : κ → Type*} [∀ k, AddCommGroup (A k)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (s : Finset κ) (μ : κ → ℂ) (φ : ∀ k, V →+ A k × (∀ i, F i))
    (hφ : ∀ k ∈ s, Function.Surjective (φ k))
    (χ : ∀ i, MulChar (F i) ℂ) (j : ι) (hj : χ j ≠ 1) :
    ∑ k ∈ s, μ k *
      ∑ v : ((AddMonoidHom.fst (A k) (∀ i, F i)).comp (φ k)).ker,
        ∏ i, χ i ((φ k v).2 i) = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [kernel_slice_char_vanishing (φ k) (hφ k hk) χ j hj, mul_zero]

/-! ## 16. The UFD jewel: squarefree with square product (room 017, section 3) -/

/-- Room 017, section 3, the UFD jewel: over a field, if `H1`, `H2` are squarefree and
`H1 * H2 = c * z^2` with `c` a unit, then `H1` and `H2` are associated.  This is the uniqueness
core of the bound `≤ 6 v 3^{2v}` on square-product pairs in `W_v`.  The proof divides out
`g = gcd (H1, H2)`, applies the coprime square lemma to `a b = unit * square`, and uses
squarefreeness to force `a` and `b` to be units. -/
theorem squarefree_mul_square_associated {K : Type*} [Field K] (H1 H2 c z : K[X])
    (h1 : Squarefree H1) (h2 : Squarefree H2) (hc : IsUnit c) (h : H1 * H2 = c * z ^ 2) :
    Associated H1 H2 := by
  classical
  have hH10 : H1 ≠ 0 := h1.ne_zero
  have hH20 : H2 ≠ 0 := h2.ne_zero
  obtain ⟨g, hgdef⟩ : ∃ g, g = GCDMonoid.gcd H1 H2 := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := by rw [hgdef]; exact gcd_ne_zero_of_right hH20
  obtain ⟨a, ha⟩ : g ∣ H1 := by rw [hgdef]; exact GCDMonoid.gcd_dvd_left H1 H2
  obtain ⟨b, hb⟩ : g ∣ H2 := by rw [hgdef]; exact GCDMonoid.gcd_dvd_right H1 H2
  have hcop0 : IsCoprime (H1 / g) (H2 / g) := by
    rw [hgdef]; exact isCoprime_div_gcd_div_gcd (p := H1) hH20
  have e1 : H1 / g = a := by
    conv_lhs => rw [ha]
    exact mul_div_cancel_left₀ a hg0
  have e2 : H2 / g = b := by
    conv_lhs => rw [hb]
    exact mul_div_cancel_left₀ b hg0
  rw [e1, e2] at hcop0
  -- `g^2 ∣ z^2`, so `g ∣ z`
  have hgz2 : g ^ 2 ∣ z ^ 2 := by
    have : g ^ 2 ∣ c * z ^ 2 := ⟨a * b, by rw [← h, ha, hb]; ring⟩
    obtain ⟨cu, rfl⟩ := hc
    exact Units.dvd_mul_left.mp this
  have hgz : g ∣ z := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num)).mp hgz2
  obtain ⟨z', rfl⟩ := hgz
  have hab : a * b = c * z' ^ 2 := by
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg0
    apply mul_left_cancel₀ hg2
    calc g ^ 2 * (a * b) = H1 * H2 := by rw [ha, hb]; ring
      _ = c * (g * z') ^ 2 := h
      _ = g ^ 2 * (c * z' ^ 2) := by ring
  have hass : Associated (z' ^ 2) (a * b) := ⟨hc.unit, by rw [hab, hc.unit_spec]; ring⟩
  have hsqa : Squarefree a := Squarefree.squarefree_of_dvd ⟨g, by rw [ha]; ring⟩ h1
  have hsqb : Squarefree b := Squarefree.squarefree_of_dvd ⟨g, by rw [hb]; ring⟩ h2
  have unit_of : ∀ x y : K[X], IsCoprime x y → Associated (z' ^ 2) (x * y) → Squarefree x →
      IsUnit x := by
    intro x y hxy hxa hsx
    obtain ⟨w, hw⟩ := exists_associated_pow_of_associated_pow_mul hxy hxa
    have hsw : Squarefree (w ^ 2) := (hw.squarefree_iff).mpr hsx
    have hwu : IsUnit w := hsw w (by rw [sq])
    exact hw.isUnit (hwu.pow 2)
  have hau : IsUnit a := unit_of a b hcop0 hass hsqa
  have hbu : IsUnit b := unit_of b a hcop0.symm (by rwa [mul_comm b a]) hsqb
  obtain ⟨ua, rfl⟩ := hau
  obtain ⟨ub, rfl⟩ := hbu
  refine ⟨ua⁻¹ * ub, ?_⟩
  rw [ha, hb]
  have : (ua : K[X]) * ↑ua⁻¹ = 1 := ua.mul_inv
  calc g * ↑ua * ↑(ua⁻¹ * ub) = g * (↑ua * ↑ua⁻¹) * ↑ub := by push_cast; ring
    _ = g * ↑ub := by rw [this]; ring

/-- Room 017, red witness: squarefreeness cannot be dropped from the UFD jewel.  Over `F_3[T]`,
`T * T^3 = (T^2)^2` is a square, but `T` and `T^3` are not associated (`T^3` is not squarefree). -/
theorem squarefree_square_needs_hypothesis :
    (X : (ZMod 3)[X]) * X ^ 3 = 1 * (X ^ 2) ^ 2 ∧ ¬ Associated (X : (ZMod 3)[X]) (X ^ 3) := by
  refine ⟨by ring, fun h => ?_⟩
  have heq := Polynomial.eq_of_monic_of_associated monic_X (monic_X_pow 3) h
  have := congrArg Polynomial.natDegree heq
  simp at this

/-! ## 17. The four regime inequalities and thresholds of room 019, section 2 -/

/-- Room 019, section 2: the four tiny real inequalities behind the twisted first moment and the
`USp` one-level density, for `m ≥ 0`. -/
theorem prime_sum_regimes (u m v : ℝ) :
    (v ≤ m / 4 → (u + v + m) / 2 ≤ u / 2 + 5 * m / 8) ∧
    (m / 4 ≤ v → v ≤ 3 * m / 8 → u / 2 + 3 * v / 2 + m / 4 ≤ u / 2 + 13 * m / 16) ∧
    (3 * m / 8 ≤ v → v ≤ m / 2 → (u - v) / 2 + m ≤ u / 2 + 13 * m / 16) ∧
    (m / 2 ≤ v → v ≤ u → (u + v + m) / 2 ≤ u + m / 2) := by
  refine ⟨fun h => by linarith, fun h1 h2 => by linarith, fun h1 h2 => by linarith,
    fun h1 h2 => by linarith⟩

/-- Room 019, section 2: for `u ≥ 0`, both exponents `u/2 + 13 m/16` and `u + m/2` are below `2u`
exactly when `m < 24 u / 13`, equivalently `m / (3u) < 8/13`; and the twisted first moment
condition `55 u/32 + 3 q/8 < 2u - q/2` holds exactly when `q < 9 u / 28`. -/
theorem prime_sum_thresholds (u m q : ℝ) (hu : 0 ≤ u) :
    (u / 2 + 13 * m / 16 < 2 * u ∧ u + m / 2 < 2 * u ↔ m < 24 * u / 13) ∧
    (55 * u / 32 + 3 * q / 8 < 2 * u - q / 2 ↔ q < 9 * u / 28) := by
  constructor
  · constructor
    · rintro ⟨h1, -⟩; linarith
    · intro h; constructor <;> linarith
  · constructor <;> intro h <;> linarith

/-! ## 18. Exterior Zero's twisted switch point (door note 003) -/

/-- Door 003: at `d = 3u/2` the two budgets `u + v` and `(u - v)/2 + (d + q/2)` agree at
`v = (2u + q)/3`, where both equal `5u/3 + q/3`, and `5u/3 + q/3 < 2u - q/2` exactly when
`q < 2u/5`. -/
theorem twisted_switch_point (u q : ℝ) :
    let v := (2 * u + q) / 3
    let d := 3 * u / 2
    u + v = (u - v) / 2 + (d + q / 2) ∧ u + v = 5 * u / 3 + q / 3 ∧
      (5 * u / 3 + q / 3 < 2 * u - q / 2 ↔ q < 2 * u / 5) := by
  intro v d
  refine ⟨by simp only [v, d]; ring, by simp only [v]; ring, ?_⟩
  constructor <;> intro h <;> linarith

/-! ## 19. The sideways convex combination (room 020, door note 003) -/

/-- Room 020, section 3 (`sideways_convex_bound`): for `v ≤ u`, the smaller of Zero's two
budgets `u + v` and `(u - v)/2 + max (d + q/2) (v + q/6)` is at most
`max (2u/3 + 2d/3 + q/3) (u + q/6)`.  If the first term of the second budget wins, the convex
combination `(1/3)(u + v) + (2/3)((u - v)/2 + d + q/2)` cancels `v`.  Otherwise the second term
`u/2 + v/2 + q/6` is at most `u + q/6`. -/
theorem sideways_convex_bound (u d q v : ℝ) (hv : v ≤ u) :
    min (u + v) ((u - v) / 2 + max (d + q / 2) (v + q / 6)) ≤
      max (2 * u / 3 + 2 * d / 3 + q / 3) (u + q / 6) := by
  rcases le_total (d + q / 2) (v + q / 6) with h | h
  · rw [max_eq_right h]
    refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
    linarith
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_left _ _)
    have h1 := min_le_left (u + v) ((u - v) / 2 + (d + q / 2))
    have h2 := min_le_right (u + v) ((u - v) / 2 + (d + q / 2))
    linarith

/-- Room 020, section 3 (`sideways_first_moment`): for `0 ≤ u`, `d ≤ 3u/2` and `q = 0`, the
sideways bound is at most `5u/3 = 2u - u/3`, a full `3^{-u/3}` power saving. -/
theorem sideways_first_moment (u d v : ℝ) (hu : 0 ≤ u) (hd : d ≤ 3 * u / 2) (hv : v ≤ u) :
    min (u + v) ((u - v) / 2 + max (d + 0 / 2) (v + 0 / 6)) ≤ 5 * u / 3 := by
  refine le_trans (sideways_convex_bound u d 0 v hv) ?_
  exact max_le (by linarith) (by linarith)

/-- Room 020, section 3 (`sideways_twist_threshold`): the individual twist error
`5u/3 + q/3` is below `2u - q/2` exactly when `q < 2u/5`, and the second term
`u + q/6` is below `2u - q/2` exactly when `q < 3u/2`. -/
theorem sideways_twist_threshold (u q : ℝ) :
    (5 * u / 3 + q / 3 < 2 * u - q / 2 ↔ q < 2 * u / 5) ∧
      (u + q / 6 < 2 * u - q / 2 ↔ q < 3 * u / 2) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- Room 020, section 3: for `u, q ≥ 0`, `d ≤ 3u/2` and `v ≤ u`, the sideways bound is at most
`5u/3 + q/3`, so the twisted first moment needs only `q < 2u/5`. -/
theorem sideways_twist_bound (u d q v : ℝ) (hu : 0 ≤ u) (hq : 0 ≤ q) (hd : d ≤ 3 * u / 2)
    (hv : v ≤ u) :
    min (u + v) ((u - v) / 2 + max (d + q / 2) (v + q / 6)) ≤ 5 * u / 3 + q / 3 := by
  refine le_trans (sideways_convex_bound u d q v hv) ?_
  exact max_le (by linarith) (by linarith)

/-- Room 020, section 3 (`sideways_one_level_threshold`): with `q = 0`, the exponent
`2u/3 + 2m/3` is below `2u` exactly when `m < 2u`, that is `m / (3u) < 2/3` for `u > 0`. -/
theorem sideways_one_level_threshold (u m : ℝ) (hu : 0 < u) :
    (2 * u / 3 + 2 * m / 3 < 2 * u ↔ m < 2 * u) ∧ (m / (3 * u) < 2 / 3 ↔ m < 2 * u) := by
  constructor
  · constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith

/-- Room 020, red witness: the min of the two budgets is needed, since neither budget alone gives
`5u/3`.  At `u = 3`, `d = 4`, `q = 0` (so `d ≤ 3u/2`), the first budget `u + v` is `6 > 5` at
`v = 3`, and the second budget is `11/2 > 5` at `v = 0`. -/
theorem sideways_budgets_each_insufficient :
    (5 : ℝ) < 3 + 3 ∧ (5 : ℝ) < (3 - 0) / 2 + max (4 + 0 / 2) (0 + 0 / 6 : ℝ) := by
  constructor
  · norm_num
  · norm_num [max_def]

/-! ## 20. The reflected family `f = 1 + T h(T^2)` (room 023, section 3) -/

/-- Room 023, section 3, item 1 (`reflected_f_deriv`): for polynomials `p0, p1, p2` over `F_3`
(playing `h_i(T^2)`), the derivative of `f = 1 + T p0^3 + T^3 p1^3 + T^5 p2^3` is
`p0^3 - T^4 p2^3`.  The cubes and `T^3` have zero derivative, and `5 = -1` in `F_3`. -/
theorem reflected_f_deriv (p0 p1 p2 : (ZMod 3)[X]) :
    derivative (1 + X * p0 ^ 3 + X ^ 3 * p1 ^ 3 + X ^ 5 * p2 ^ 3) = p0 ^ 3 - X ^ 4 * p2 ^ 3 := by
  have h3 : (C (3 : ZMod 3) : (ZMod 3)[X]) = 0 := by rw [three_eq_zero, C_0]
  have h5 : (C (5 : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [show (5 : ZMod 3) = -1 from by decide, C_neg, C_1]
  simp only [derivative_add, derivative_one, derivative_mul, derivative_X, derivative_cube,
    derivative_X_pow]
  norm_num [h3, h5]
  ring

/-- Room 023, section 3, item 2 (`reflected_euler_shift`): in characteristic 3,
`f - T f' = 1 + T^3 p1^3 - T^5 p2^3`, which is `R_ref(-T)` and does not involve `p0`. -/
theorem reflected_euler_shift {R : Type*} [CommRing R] [CharP R 3] (X p0 p1 p2 : R) :
    (1 + X * p0 ^ 3 + X ^ 3 * p1 ^ 3 + X ^ 5 * p2 ^ 3) - X * (p0 ^ 3 - X ^ 4 * p2 ^ 3) =
      1 + X ^ 3 * p1 ^ 3 - X ^ 5 * p2 ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (X ^ 5 * p2 ^ 3) * h3

/-- Room 023, section 3, item 3 (`Rref_coprime_neg`): `R_ref(T) + R_ref(-T) = 2`, so in
characteristic 3 the two are coprime, since `2 R_ref(T) + 2 R_ref(-T) = 4 = 1`. -/
theorem Rref_coprime_neg {R : Type*} [CommRing R] [CharP R 3] (X p1 p2 : R) :
    (1 - X ^ 3 * p1 ^ 3 + X ^ 5 * p2 ^ 3) + (1 + X ^ 3 * p1 ^ 3 - X ^ 5 * p2 ^ 3) = 2 ∧
      IsCoprime (1 - X ^ 3 * p1 ^ 3 + X ^ 5 * p2 ^ 3) (1 + X ^ 3 * p1 ^ 3 - X ^ 5 * p2 ^ 3) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  refine ⟨by ring, 2, 2, ?_⟩
  linear_combination h3

/-- Room 023, section 3, item 4 (`reflected_master_cube`): in characteristic 3,
`T^5 h2^3 (h0^3 - T^4 h2^3) - h0^3 (1 - T^3 h1^3 + T^5 h2^3) = (h0 (T h1 - 1) - T^3 h2^2)^3`. -/
theorem reflected_master_cube {R : Type*} [CommRing R] [CharP R 3] (X h0 h1 h2 : R) :
    X ^ 5 * h2 ^ 3 * (h0 ^ 3 - X ^ 4 * h2 ^ 3) - h0 ^ 3 * (1 - X ^ 3 * h1 ^ 3 + X ^ 5 * h2 ^ 3) =
      (h0 * (X * h1 - 1) - X ^ 3 * h2 ^ 2) ^ 3 := by
  rw [cube_sub, mul_pow, cube_sub]
  ring

/-- Room 023, red witness: `reflected_euler_shift` needs characteristic 3.  Over `ℤ` with
`T = 1`, `p0 = p1 = 0`, `p2 = 1`, the left side is `3` and the right side is `0`. -/
theorem reflected_euler_shift_needs_char3 :
    ((1 + 1 * 0 ^ 3 + 1 ^ 3 * 0 ^ 3 + 1 ^ 5 * 1 ^ 3 : ℤ) - 1 * (0 ^ 3 - 1 ^ 4 * 1 ^ 3)) ≠
      1 + 1 ^ 3 * 0 ^ 3 - 1 ^ 5 * 1 ^ 3 := by
  norm_num

/-! ## 21. The norm polynomial `N_ref` and repeated primes of `F = X h^2 - 1` (room 025) -/

/-- Room 025, section 2 (`reflected_F_add_Nref`): in characteristic 3, with
`h = h0^3 + X h1^3 + X^2 h2^3`, `H = h0^3 - X^2 h2^3`, `K = h1^3 - X h2^3`,
`F = X h^2 - 1` and `N = 1 - X^3 K^2`, one has `F + N = X H (h + X K)`.
The key step is `h - X K = H`. -/
theorem reflected_F_add_Nref {R : Type*} [CommRing R] [CharP R 3] (X h0 h1 h2 : R) :
    (X * (h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) ^ 2 - 1) +
        (1 - X ^ 3 * (h1 ^ 3 - X * h2 ^ 3) ^ 2) =
      X * (h0 ^ 3 - X ^ 2 * h2 ^ 3) *
        ((h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) + X * (h1 ^ 3 - X * h2 ^ 3)) := by
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination (X ^ 3 * h2 ^ 3 *
    ((h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) + X * (h1 ^ 3 - X * h2 ^ 3))) * h3

/-- Room 025, section 2 (`reflected_rep_prime_dvd_Nref`): over `F_3[X]`, if an irreducible `P`
satisfies `P^2 ∣ F = X h^2 - 1` for `h = h0^3 + X h1^3 + X^2 h2^3`, then `P ∣ N = 1 - X^3 K^2`
with `K = h1^3 - X h2^3`.  So a repeated prime of `F` always lies in the `h0`-independent
polynomial `N`.  The proof: `P ∣ F' = h H`, `P ∤ h` since `F = X h^2 - 1`, so `P ∣ H`, and then
`P ∣ F + N = X H (h + X K)` gives `P ∣ N`. -/
theorem reflected_rep_prime_dvd_Nref (h0 h1 h2 P : (ZMod 3)[X]) (hP : Irreducible P)
    (hsq : P ^ 2 ∣ X * (h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3) ^ 2 - 1) :
    P ∣ 1 - X ^ 3 * (h1 ^ 3 - X * h2 ^ 3) ^ 2 := by
  have hp := hP.prime
  have h3 : (3 : (ZMod 3)[X]) = 0 := three_eq_zero
  obtain ⟨h, hh⟩ : ∃ h, h = h0 ^ 3 + X * h1 ^ 3 + X ^ 2 * h2 ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = h1 ^ 3 - X * h2 ^ 3 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = h0 ^ 3 - X ^ 2 * h2 ^ 3 := ⟨_, rfl⟩
  rw [← hh] at hsq
  rw [← hK]
  have hd : derivative h = K := by rw [hh, hK]; exact derivative_thirds h0 h1 h2
  have hHh : H = h - X * K := by
    rw [hH, hh, hK]; linear_combination (-(X ^ 2 * h2 ^ 3)) * h3
  have hPF : P ∣ X * h ^ 2 - 1 := dvd_trans (dvd_pow_self P two_ne_zero) hsq
  have hPd : P ∣ derivative (X * h ^ 2 - 1) :=
    dvd_derivative_of_sq_dvd P _ (by rwa [sq] at hsq)
  have hF' : derivative (X * h ^ 2 - 1) = h * H := by
    rw [derivative_sub, derivative_mul, derivative_X, derivative_pow, hd, derivative_one, hHh]
    simp only [Nat.cast_ofNat]
    have h2 : (C (2 : ZMod 3) : (ZMod 3)[X]) = 2 := map_ofNat C 2
    rw [h2]
    linear_combination (X * h * K) * h3
  rw [hF'] at hPd
  have hnh : ¬ P ∣ h := by
    intro hph
    have h1' : P ∣ X * h ^ 2 := Dvd.dvd.mul_left (dvd_pow hph two_ne_zero) X
    have : P ∣ 1 := by
      have := dvd_sub h1' hPF
      simpa using this
    exact hP.not_isUnit (isUnit_of_dvd_one this)
  have hPH : P ∣ H := (hp.dvd_or_dvd hPd).resolve_left hnh
  have hid : (X * h ^ 2 - 1) + (1 - X ^ 3 * K ^ 2) = X * H * (h + X * K) := by
    rw [hH, hh, hK]
    exact reflected_F_add_Nref X h0 h1 h2
  have hsum : P ∣ (X * h ^ 2 - 1) + (1 - X ^ 3 * K ^ 2) := by
    rw [hid]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hPH X) _
  have := dvd_sub hsum hPF
  simpa using this

/-! ## 22. The general `F_3[T]` twin-Chowla spine (room 029, section 2) -/

/-- Room 029, section 2, item 1, algebraic half (`general_euler_shift`): in characteristic 3,
`f - T (f1^3 - T f2^3) = f0^3 - T^2 f2^3` for `f = f0^3 + T f1^3 + T^2 f2^3`, and
`(f + 1) - T (f1^3 - T f2^3) = (f0 + 1)^3 - T^2 f2^3`.  Neither involves `f1`. -/
theorem general_euler_shift {R : Type*} [CommRing R] [CharP R 3] (X f0 f1 f2 : R) :
    (f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3) - X * (f1 ^ 3 - X * f2 ^ 3) =
        f0 ^ 3 - X ^ 2 * f2 ^ 3 ∧
      (f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3 + 1) - X * (f1 ^ 3 - X * f2 ^ 3) =
        (f0 + 1) ^ 3 - X ^ 2 * f2 ^ 3 := by
  have h3 : (3 : R) = 0 := three_eq_zero
  constructor
  · linear_combination (X ^ 2 * f2 ^ 3) * h3
  · rw [cube_add]
    linear_combination (X ^ 2 * f2 ^ 3) * h3

/-- Room 029, section 2, item 1, derivative half: over `F_3[T]`, `f' = f1^3 - T f2^3` and
`(f + 1)' = f'`. -/
theorem general_f_deriv (f0 f1 f2 : (ZMod 3)[X]) :
    derivative (f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3) = f1 ^ 3 - X * f2 ^ 3 ∧
      derivative (f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3 + 1) = f1 ^ 3 - X * f2 ^ 3 := by
  refine ⟨derivative_thirds f0 f1 f2, ?_⟩
  rw [derivative_add, derivative_one, add_zero]
  exact derivative_thirds f0 f1 f2

/-- Room 029, section 2, item 2 (`general_master_cube`): in characteristic 3,
`T^2 f2^3 (f1^3 - T f2^3) + f1^3 (f0^3 - T^2 f2^3) = (f0 f1 - T f2^2)^3`, and the shifted form
`T^2 f2^3 (f1^3 - T f2^3) + f1^3 ((f0^3 - T^2 f2^3) + 1) = ((f0 + 1) f1 - T f2^2)^3`. -/
theorem general_master_cube {R : Type*} [CommRing R] [CharP R 3] (X f0 f1 f2 : R) :
    X ^ 2 * f2 ^ 3 * (f1 ^ 3 - X * f2 ^ 3) + f1 ^ 3 * (f0 ^ 3 - X ^ 2 * f2 ^ 3) =
        (f0 * f1 - X * f2 ^ 2) ^ 3 ∧
      X ^ 2 * f2 ^ 3 * (f1 ^ 3 - X * f2 ^ 3) + f1 ^ 3 * ((f0 ^ 3 - X ^ 2 * f2 ^ 3) + 1) =
        ((f0 + 1) * f1 - X * f2 ^ 2) ^ 3 := by
  constructor
  · rw [cube_sub, mul_pow]; ring
  · rw [cube_sub, mul_pow, mul_pow, cube_add]; ring

/-- Room 029, section 2, item 3 (`general_rep_dvd_R0`): over `F_3[T]`, if `P` divides both `f` and
`f'` then `P` divides `R0 = f0^3 - T^2 f2^3`, and if `P` divides both `f + 1` and `(f + 1)'` then
`P` divides `R0 + 1 = (f0 + 1)^3 - T^2 f2^3`. -/
theorem general_rep_dvd_R0 (f0 f1 f2 P : (ZMod 3)[X]) :
    (P ∣ f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3 → P ∣ f1 ^ 3 - X * f2 ^ 3 →
      P ∣ f0 ^ 3 - X ^ 2 * f2 ^ 3) ∧
    (P ∣ f0 ^ 3 + X * f1 ^ 3 + X ^ 2 * f2 ^ 3 + 1 → P ∣ f1 ^ 3 - X * f2 ^ 3 →
      P ∣ (f0 + 1) ^ 3 - X ^ 2 * f2 ^ 3) := by
  obtain ⟨e1, e2⟩ := general_euler_shift (X : (ZMod 3)[X]) f0 f1 f2
  constructor
  · intro hf hd
    rw [← e1]
    exact dvd_sub hf (Dvd.dvd.mul_left hd X)
  · intro hf hd
    rw [← e2]
    exact dvd_sub hf (Dvd.dvd.mul_left hd X)

/-! ## 23. No square exception for nonconstant twin fibers (door note 005) -/

/-- Door 005: over a field with `2 ≠ 0`, if `B^2 = A^2 + 1` then `A` and `B` are constant.
This is the core of "if `R (R + 1)` is a square then `R = A^2`, `R + 1 = B^2` and
`(B - A)(B + A) = 1` forces constants".  Hence `R = A^2` is constant, so no nonconstant `R0`
makes `R0 (R0 + 1)` a square. -/
theorem no_square_pair_nonconstant {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (A B : K[X])
    (h : B ^ 2 = A ^ 2 + 1) : A.natDegree = 0 ∧ B.natDegree = 0 := by
  have hu : IsUnit ((B - A) * (B + A)) := by
    rw [show (B - A) * (B + A) = 1 by linear_combination h]
    exact isUnit_one
  obtain ⟨h1, h1'⟩ := IsUnit.mul_iff.mp hu
  have d1 : (B - A).natDegree = 0 := natDegree_eq_zero_of_isUnit h1
  have d2 : (B + A).natDegree = 0 := natDegree_eq_zero_of_isUnit h1'
  have hC : (C (2 : K) : K[X]) = 2 := map_ofNat C 2
  have hC0 : (2 : K) ≠ 0 := h2
  constructor
  · have e : C (2 : K) * A = (B + A) - (B - A) := by rw [hC]; ring
    have := natDegree_sub_le (B + A) (B - A)
    rw [← natDegree_C_mul hC0 (p := A), e]
    omega
  · have e : C (2 : K) * B = (B + A) + (B - A) := by rw [hC]; ring
    have := natDegree_add_le (B + A) (B - A)
    rw [← natDegree_C_mul hC0 (p := B), e]
    omega

end ConferenceNotes.Round07.Island3
