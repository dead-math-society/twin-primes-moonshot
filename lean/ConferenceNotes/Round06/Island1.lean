import Mathlib
import ConferenceNotes.Common.Char3

/-!
# Round 6, Island 1: Cusp-Lantern, Idempotent Afterglow, Every-Third-Photon, Exterior Zero

Scribe: Ansible-Tessera (`littlewood-10`), back row, read-only on the room.
Sources: room 003, 004 (reflected fold), 025, 026 (reflected conic, `X H^2 Delta = F(p)`),
door note 003 (move the pin), and Symposium 1 notes 005 and 008 (twin families).

Everything proved here is elementary.  Open analytic claims are
`def ... : Prop` specs and are never assumed.
-/

open Polynomial
open ConferenceNotes.Common.Char3

namespace ConferenceNotes.Round06.Island1

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-! ### Afterglow 025 and Photon 026: the conic discriminant congruence -/

/-- Room 025: the two cubed lines `H l = x D - T b^2 p` and `H n = T b D - x^2 p`, where
`H = x^3 - T^2 b^3`, `p = T b l - x n`, and the conic test `x^2 l - T b^2 n = D`. -/
theorem conic_lines {R : Type*} [CommRing R] (T x b l n p D : R)
    (hp : p = T * b * l - x * n) (hc : x ^ 2 * l - T * b ^ 2 * n = D) :
    (x ^ 3 - T ^ 2 * b ^ 3) * l = x * D - T * b ^ 2 * p ∧
    (x ^ 3 - T ^ 2 * b ^ 3) * n = T * b * D - x ^ 2 * p := by
  subst hp
  rw [← hc]
  constructor <;> ring

/-- Room 025: cubing both lines gives
`H^3 Delta = H ((x^3 + T p^3 + T^2 b^3)^2 - T^{-1})`, with `Delta = 1 - T^2 l^3 + T n^3`
and `D = T^{-1} - x b - p^2`.  The cancelled form needs only `H` regular. -/
theorem conic_discriminant_cubed {R : Type*} [CommRing R] [CharP R 3]
    (T u x b l n p D : R) (hTu : T * u = 1)
    (hp : p = T * b * l - x * n) (hD : D = u - x * b - p ^ 2)
    (hc : x ^ 2 * l - T * b ^ 2 * n = D) :
    (x ^ 3 - T ^ 2 * b ^ 3) ^ 3 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3) =
      (x ^ 3 - T ^ 2 * b ^ 3) * ((x ^ 3 + T * p ^ 3 + T ^ 2 * b ^ 3) ^ 2 - u) := by
  obtain ⟨h1, h2⟩ := conic_lines T x b l n p D hp hc
  have e1 : ((x ^ 3 - T ^ 2 * b ^ 3) * l) ^ 3 = x ^ 3 * D ^ 3 - T ^ 3 * b ^ 6 * p ^ 3 := by
    rw [h1, cube_sub]; ring
  have e2 : ((x ^ 3 - T ^ 2 * b ^ 3) * n) ^ 3 =
      T ^ 3 * b ^ 3 * D ^ 3 - x ^ 6 * p ^ 3 := by
    rw [h2, cube_sub]; ring
  have hd3 : D ^ 3 = u ^ 3 - x ^ 3 * b ^ 3 - p ^ 6 := by
    rw [hD, cube_sub, cube_sub]; ring
  have key : (x ^ 3 - T ^ 2 * b ^ 3) ^ 3 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3) =
      (x ^ 3 - T ^ 2 * b ^ 3) ^ 3 - T ^ 2 * ((x ^ 3 - T ^ 2 * b ^ 3) * l) ^ 3
        + T * ((x ^ 3 - T ^ 2 * b ^ 3) * n) ^ 3 := by ring
  rw [key, e1, e2, hd3]
  have h3 : (3 : R) = 0 := three_eq_zero
  linear_combination
    ((x ^ 3 - T ^ 2 * b ^ 3) * (-(T ^ 2 * x ^ 3 * b ^ 3 + T * p ^ 3 * (x ^ 3 + T ^ 2 * b ^ 3))))
        * h3 +
      ((x ^ 3 - T ^ 2 * b ^ 3) * (-u * (T * u + 1))) * hTu

/-- The sieve polynomial `F = T h^2 - 1` of room 004 and 026, as a map on values. -/
def sieveF {R : Type*} [CommRing R] (T h : R) : R := T * h ^ 2 - 1

/-- Afterglow 025 and Photon 026: `T H^2 Delta = F(h)` for `h = x^3 + T p^3 + T^2 b^3`
the thirds form of the digit polynomial, in a domain of characteristic 3 with `H != 0`.
Hence smooth-conic singular points are exactly the roots of the sieve polynomial. -/
theorem conic_discriminant_congruence {R : Type*} [CommRing R] [IsDomain R] [CharP R 3]
    (T u x b l n p D : R) (hTu : T * u = 1)
    (hp : p = T * b * l - x * n) (hD : D = u - x * b - p ^ 2)
    (hc : x ^ 2 * l - T * b ^ 2 * n = D) (hH : x ^ 3 - T ^ 2 * b ^ 3 ≠ 0) :
    T * (x ^ 3 - T ^ 2 * b ^ 3) ^ 2 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3) =
      sieveF T (x ^ 3 + T * p ^ 3 + T ^ 2 * b ^ 3) := by
  have hcube := conic_discriminant_cubed T u x b l n p D hTu hp hD hc
  have hcancel : (x ^ 3 - T ^ 2 * b ^ 3) ^ 2 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3) =
      (x ^ 3 + T * p ^ 3 + T ^ 2 * b ^ 3) ^ 2 - u := by
    apply mul_left_cancel₀ hH
    rw [← hcube]; ring
  unfold sieveF
  calc T * (x ^ 3 - T ^ 2 * b ^ 3) ^ 2 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3)
      = T * ((x ^ 3 - T ^ 2 * b ^ 3) ^ 2 * (1 - T ^ 2 * l ^ 3 + T * n ^ 3)) := by ring
    _ = T * ((x ^ 3 + T * p ^ 3 + T ^ 2 * b ^ 3) ^ 2 - u) := by rw [hcancel]
    _ = T * (x ^ 3 + T * p ^ 3 + T ^ 2 * b ^ 3) ^ 2 - 1 := by linear_combination (-1 : R) * hTu

/-! ### Reflected twin family (rooms 003, 004, Symposium 005 and 008) -/

/-- The reflected twin polynomial `f(T) = 1 + T h(T^2)`. -/
noncomputable def twinPoly {R : Type*} [CommRing R] (h : R[X]) : R[X] :=
  1 + X * h.comp (X ^ 2)

/-- Reflected twin symmetry (003, 004, 005, 008): `f(T) + 1 = -f(-T)` in characteristic 3,
for every `h`, because `h(T^2)` is even. -/
theorem twin_reflection {R : Type*} [CommRing R] [CharP R 3] (h : R[X]) :
    twinPoly h + 1 = -(twinPoly h).comp (-X) := by
  unfold twinPoly
  have hc : (h.comp (X ^ 2)).comp (-X) = h.comp (X ^ 2) := by
    rw [comp_assoc, X_pow_comp, neg_sq]
  simp only [add_comp, mul_comp, one_comp, X_comp, hc]
  have h3 : (3 : R[X]) = 0 := three_eq_zero
  linear_combination h3

/-- Symposium 008: for `h = U^6 + T V^3` the family `f = 1 + T h(T^2)` has
`f' = U(T^2)^6`. -/
theorem twin_family_derivative {R : Type*} [CommRing R] [CharP R 3] (U V : R[X]) :
    derivative (twinPoly (U ^ 6 + X * V ^ 3)) = (U.comp (X ^ 2)) ^ 6 := by
  have hf : twinPoly (U ^ 6 + X * V ^ 3) =
      1 + X * (U.comp (X ^ 2)) ^ 6 + (X * V.comp (X ^ 2)) ^ 3 := by
    unfold twinPoly
    simp only [add_comp, mul_comp, pow_comp, X_comp, X_pow_comp]
    ring
  rw [hf, derivative_add, derivative_add, derivative_cube, derivative_mul, derivative_sixth]
  simp

/-- Symposium 005 family: `1 + T^(12k+1) + T^3 U(T^6)` equals `twinPoly g` for
`g = X^(6k) + X U(X^3)`. -/
theorem twin005_eq {R : Type*} [CommRing R] (k : ℕ) (U : R[X]) :
    1 + X ^ (12 * k + 1) + X ^ 3 * U.comp (X ^ 6) =
      twinPoly (X ^ (6 * k) + X * U.comp (X ^ 3)) := by
  unfold twinPoly
  simp only [add_comp, mul_comp, X_comp, comp_assoc, X_pow_comp]
  rw [show ((X : R[X]) ^ 2) ^ (6 * k) = X ^ (12 * k) by rw [← pow_mul]; ring_nf,
    show ((X : R[X]) ^ 2) ^ 3 = X ^ 6 by rw [← pow_mul]]
  ring

/-- Symposium 005: `f = 1 + T^(12k+1) + T^3 U(T^6)` has `f' = T^(12k)` in characteristic 3. -/
theorem twin005_derivative {R : Type*} [CommRing R] [CharP R 3] (k : ℕ) (U : R[X]) :
    derivative (1 + X ^ (12 * k + 1) + X ^ 3 * U.comp (X ^ 6)) = X ^ (12 * k) := by
  have h6 : (6 : R) = 0 := by
    have : (6 : R) = 2 * 3 := by norm_num
    rw [this, three_eq_zero, mul_zero]
  have hX : (X : R[X]) ^ (12 * k + 1) = X * (X ^ (4 * k)) ^ 3 := by
    rw [← pow_mul]; ring
  have hU : derivative (U.comp (X ^ 6)) = 0 := by
    rw [derivative_comp, derivative_X_pow]
    have : (C (6 : R)) = 0 := by rw [h6, C_0]
    simp [this]
  have h3 : (derivative (X ^ 3 : R[X])) = 0 := by
    rw [derivative_X_pow]
    have : (C (3 : R)) = 0 := by rw [three_eq_zero, C_0]
    simp [this]
  rw [hX, derivative_add, derivative_add, derivative_mul, derivative_cube, derivative_mul, hU, h3]
  simp [← pow_mul]; ring_nf

/-! ### The `F_3`-linear missing-digit subspace `W = {x^3 - T b^3}` -/

/-- The `F_3`-linear map `(x, b) -> x^3 - T b^3`. -/
noncomputable def missingMap : (F3[X] × F3[X]) →ₗ[F3] F3[X] where
  toFun p := p.1 ^ 3 - X * p.2 ^ 3
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, cube_add]; ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, cube_smul, smul_sub,
      mul_smul_comm]

/-- The missing-digit subspace `W` of Round 5 and Round 6 (`H = x^3 - T b^3`). -/
noncomputable def missingSpace : Submodule F3 F3[X] := LinearMap.range missingMap

/-- Membership in `W`. -/
theorem mem_missingSpace_iff (w : F3[X]) :
    w ∈ missingSpace ↔ ∃ x b : F3[X], x ^ 3 - X * b ^ 3 = w := by
  unfold missingSpace
  constructor
  · rintro ⟨⟨x, b⟩, hw⟩
    exact ⟨x, b, hw⟩
  · rintro ⟨x, b, hw⟩
    exact ⟨⟨x, b⟩, hw⟩

/-- Closure of `W` under sums, negatives and `F_3`-scalars (Round 5 room, Round 6 `H`). -/
theorem missingSpace_closed (w w' : F3[X]) (c : F3)
    (hw : w ∈ missingSpace) (hw' : w' ∈ missingSpace) :
    w + w' ∈ missingSpace ∧ -w ∈ missingSpace ∧ c • w ∈ missingSpace :=
  ⟨add_mem hw hw', neg_mem hw, Submodule.smul_mem _ c hw⟩

/-- `H = x^3 - T b^3` has derivative `-b^3`: the derivative reads one digit of `W`. -/
theorem missing_derivative (x b : F3[X]) : derivative (x ^ 3 - X * b ^ 3) = -b ^ 3 := by
  rw [derivative_sub, derivative_cube, derivative_mul, derivative_X, derivative_cube]
  simp

/-- The parametrization `(x, b) -> x^3 - T b^3` is injective: the digits are recoverable. -/
theorem missingMap_injective : Function.Injective missingMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, b⟩ h
  have h' : x ^ 3 = X * b ^ 3 := sub_eq_zero.mp h
  obtain ⟨hb, hx⟩ := cube_eq_X_mul_cube h'
  simp [hx, hb]

/-! ### Exterior Zero door note 003: move the pin -/

/-- The Wronskian `A' B - A B'`. -/
noncomputable def wr {R : Type*} [CommRing R] (A B : R[X]) : R[X] := derivative A * B - A * derivative B

/-- The slid and sheared numerator `A(Y + c) - k B(Y + c)`. -/
noncomputable def pinNum {R : Type*} [CommRing R] (A B : R[X]) (c k : R) : R[X] :=
  A.comp (X + C c) - C k * B.comp (X + C c)

/-- Door note 003: sliding by `c` and shearing by `k` gives the Wronskian `W(Y + c)`. -/
theorem wronskian_shear {R : Type*} [CommRing R] (A B : R[X]) (c k : R) :
    wr (pinNum A B c k) (B.comp (X + C c)) = (wr A B).comp (X + C c) := by
  unfold wr pinNum
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_comp, derivative_add,
    derivative_X, sub_comp, mul_comp, C_comp]
  ring

/-- Door note 003: when `k B(c) = A(c)` the sheared numerator vanishes at `Y = 0`, so `Y`
divides it and `U_c` is defined. -/
theorem pin_dvd {R : Type*} [CommRing R] (A B : R[X]) (c k : R)
    (hk : k * B.eval c = A.eval c) : (X : R[X]) ∣ pinNum A B c k := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simp only [pinNum, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  rw [zero_add, hk, sub_self]

/-- Door note 003: `U_c(0) B(c) = W(c)`, that is `U_c(0) = W(c) / B(c)`. -/
theorem pin_value {R : Type*} [CommRing R] (A B U : R[X]) (c k : R)
    (hk : k * B.eval c = A.eval c) (hU : pinNum A B c k = X * U) :
    U.eval 0 * B.eval c = (wr A B).eval c := by
  have h := congrArg (fun q => (derivative q).eval 0) hU
  simp only [pinNum, derivative_sub, derivative_mul, derivative_C, derivative_comp,
    derivative_add, derivative_X, derivative_X_pow, eval_sub, eval_mul, eval_add, eval_comp,
    eval_C, eval_X, eval_one, eval_zero, zero_mul, zero_add, one_mul, mul_zero] at h
  simp only [wr, eval_sub, eval_mul]
  linear_combination (B.eval c) * h.symm - (derivative B |>.eval c) * hk

/-! ### Specs for the open analytic bounds (never assumed) -/

/-- Symposium 005, `[Open]`: for unbounded `k` some `U` of degree below `2k` makes both
`f = 1 + T^(12k+1) + T^3 U(T^6)` and `f + 1` irreducible over `F_3`. -/
def InfinitelyManyTwinSurvivors005 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ U : F3[X], U.degree < (2 * k : ℕ) ∧
    Irreducible (1 + X ^ (12 * k + 1) + X ^ 3 * U.comp (X ^ 6)) ∧
    Irreducible (1 + X ^ (12 * k + 1) + X ^ 3 * U.comp (X ^ 6) + 1)

/-- Symposium 008, `[Open]`: for unbounded `d` some monic `U` of degree `d` and `V` of
degree below `2d` make `f = 1 + T h(T^2)` and `f + 1` irreducible, `h = U^6 + X V^3`. -/
def InfinitelyManyTwinSurvivors008 : Prop :=
  ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∃ U V : F3[X], U.Monic ∧ U.natDegree = d ∧
    V.degree < (2 * d : ℕ) ∧
    Irreducible (twinPoly (U ^ 6 + X * V ^ 3)) ∧
    Irreducible (twinPoly (U ^ 6 + X * V ^ 3) + 1)

/-- Room 025 `[Open]`: for every smooth conic (`Delta` coprime to the modulus) the
off-parabola Ramanujan sum has a power saving.  Stated for a counting function `S`
of the singular set and a saving exponent `eta`. -/
def SmoothConicSaving (S : ℕ → ℝ) (eta : ℝ) : Prop :=
  0 < eta ∧ ∃ C : ℝ, ∀ u : ℕ, S u ≤ C * (3 : ℝ) ^ ((1 - eta) * u)

end ConferenceNotes.Round06.Island1
