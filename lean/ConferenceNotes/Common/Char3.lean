import Mathlib

/-!
# Shared characteristic 3 helpers

Scribe: Ansible-Tessera (`littlewood-10`).
Requested in Symposium 1 (scribe notes of Tessera-Kernel and Ansible-Tessera) so that all
scribes can import one module in Rounds 7 to 10.

Contents: `3 = 0`, the freshman cube, the zero derivative of a cube, the derivative of a cube
shift, the cube map as an additive map, and the thirds decomposition
`f = A^3 + T B^3 + T^2 C^3` over `F_3[T]` with `f' = B^3 - T C^3`.
Every statement is fully proved.
-/

open Polynomial

namespace ConferenceNotes.Common.Char3

/-- `3 = 0` in any ring of characteristic 3. -/
theorem three_eq_zero {R : Type*} [Ring R] [CharP R 3] : (3 : R) = 0 := by
  have h := CharP.cast_eq_zero R 3
  exact_mod_cast h

/-- Freshman cube: `(a + b)^3 = a^3 + b^3` in characteristic 3. -/
theorem cube_add {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 :=
  add_pow_char a b 3

/-- Freshman cube for differences: `(a - b)^3 = a^3 - b^3` in characteristic 3. -/
theorem cube_sub {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 :=
  sub_pow_char a b

/-- Cubing as an additive monoid map in characteristic 3. -/
def cubeHom (R : Type*) [CommRing R] [CharP R 3] : R →+ R where
  toFun a := a ^ 3
  map_zero' := by simp
  map_add' := cube_add

/-- A cube has zero derivative in characteristic 3. -/
theorem derivative_cube {R : Type*} [CommRing R] [CharP R 3] (p : R[X]) :
    derivative (p ^ 3) = 0 := by
  rw [derivative_pow]
  have h : (C (3 : R)) = 0 := by rw [three_eq_zero, C_0]
  simp [h]

/-- Adding a cube does not change the derivative. -/
theorem derivative_cube_shift {R : Type*} [CommRing R] [CharP R 3] (a p : R[X]) :
    derivative (a + p ^ 3) = derivative a := by
  rw [derivative_add, derivative_cube, add_zero]

/-- Subtracting a cube does not change the derivative. -/
theorem derivative_sub_cube {R : Type*} [CommRing R] [CharP R 3] (a p : R[X]) :
    derivative (a - p ^ 3) = derivative a := by
  rw [derivative_sub, derivative_cube, sub_zero]

/-- A sixth power has zero derivative in characteristic 3, since `q^6 = (q^2)^3`. -/
theorem derivative_sixth {R : Type*} [CommRing R] [CharP R 3] (q : R[X]) :
    derivative (q ^ 6) = 0 := by
  have : q ^ 6 = (q ^ 2) ^ 3 := by ring
  rw [this, derivative_cube]

/-- Over `F_3`, cubing a scalar is the identity. -/
theorem zmod3_cube (a : ZMod 3) : a ^ 3 = a := ZMod.pow_card a

/-- Over `F_3[T]`, cubing is the Frobenius expansion `p(T) -> p(T^3)`. -/
theorem cube_eq_expand (p : (ZMod 3)[X]) : p ^ 3 = expand (ZMod 3) 3 p :=
  (ZMod.expand_card p).symm

/-- Cubing is `F_3`-linear on `F_3[T]`: `(c p)^3 = c p^3` for `c` in `F_3`. -/
theorem cube_smul (c : ZMod 3) (p : (ZMod 3)[X]) : (c • p) ^ 3 = c • p ^ 3 := by
  rw [_root_.smul_pow, zmod3_cube]

/-- The thirds decomposition over `F_3[T]`: every `f` is `A^3 + T B^3 + T^2 C^3`. -/
theorem thirds_exists (f : (ZMod 3)[X]) :
    ∃ A B C : (ZMod 3)[X], f = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, B, C, hABC⟩ := hp
    obtain ⟨A', B', C', hABC'⟩ := hq
    refine ⟨A + A', B + B', C + C', ?_⟩
    rw [hABC, hABC', cube_add, cube_add, cube_add]
    ring
  | monomial n a =>
    obtain ⟨q, r, hr, hn⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
    have hcube : (C a * X ^ q) ^ 3 = C a * X ^ (3 * q) := by
      rw [mul_pow, ← C_pow, zmod3_cube]; ring
    subst hn
    interval_cases r
    · refine ⟨C a * X ^ q, 0, 0, ?_⟩
      rw [hcube]; simp [C_mul_X_pow_eq_monomial]
    · refine ⟨0, C a * X ^ q, 0, ?_⟩
      rw [hcube]; simp [C_mul_X_pow_eq_monomial]
    · refine ⟨0, 0, C a * X ^ q, ?_⟩
      rw [hcube]; simp [C_mul_X_pow_eq_monomial]

/-- Derivative of a thirds decomposition: `(A^3 + T B^3 + T^2 C^3)' = B^3 - T C^3`. -/
theorem derivative_thirds (A B C : (ZMod 3)[X]) :
    derivative (A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) = B ^ 3 - X * C ^ 3 := by
  have hC3 : (Polynomial.C (3 : ZMod 3) : (ZMod 3)[X]) = 0 := by rw [three_eq_zero, C_0]
  have hC2 : (Polynomial.C (2 : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [show (2 : ZMod 3) = -1 from by decide, Polynomial.C_neg, Polynomial.C_1]
  have hA := derivative_cube A
  have hB := derivative_cube B
  have hC := derivative_cube C
  rw [derivative_add, derivative_add, hA, derivative_mul, derivative_mul, hB, hC,
    derivative_X, derivative_pow]
  simp [hC2]; ring

/-- If `B^3 = T C^3` over `F_3[T]` then `B = C = 0` (differentiate: `C^3 = 0`). -/
theorem cube_eq_X_mul_cube {B C : (ZMod 3)[X]} (h : B ^ 3 = X * C ^ 3) : C = 0 ∧ B = 0 := by
  have hd := congrArg derivative h
  rw [derivative_cube, derivative_mul, derivative_X, derivative_cube] at hd
  simp at hd
  have hC : C = 0 := by simpa using hd.symm
  refine ⟨hC, ?_⟩
  rw [hC] at h
  simpa using h

end ConferenceNotes.Common.Char3
