import Mathlib
import ConferenceNotes.Common.Char3
import ConferenceNotes.Round06.Island1

/-!
# Round 7, Island 1: Afterglow, Photon, Sheaf-Transom, Golfer (live: Ansible-Tessera)

Scribe: Ansible-Tessera (`littlewood-10`), live in the room.
Sources: Round 7 room 001 (keep the squarefree cut), Round 6 room 004 (cofactor fold),
Symposium 1 notes 005 and 008, and Round 4 (hit conditions).

Everything proved here is elementary.  No analytic claim is assumed.
-/

open Polynomial
open ConferenceNotes.Common.Char3

namespace ConferenceNotes.Round07.Island1

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-! ### Uniqueness of the thirds decomposition -/

/-- Thirds uniqueness over `F_3[T]`: `A^3 + T B^3 + T^2 C^3` determines `A`, `B`, `C`.
This is the converse that makes the Round 4 hit conditions an iff. -/
theorem thirds_unique {A B C A' B' C' : F3[X]}
    (h : A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 = A' ^ 3 + X * B' ^ 3 + X ^ 2 * C' ^ 3) :
    A = A' ∧ B = B' ∧ C = C' := by
  have h1 : (A - A') ^ 3 + X * (B - B') ^ 3 + X ^ 2 * (C - C') ^ 3 = 0 := by
    rw [cube_sub, cube_sub, cube_sub]
    linear_combination h
  have hd := congrArg derivative h1
  rw [derivative_thirds, derivative_zero] at hd
  obtain ⟨hC, hB⟩ := cube_eq_X_mul_cube (sub_eq_zero.mp hd)
  have hA3 : (A - A') ^ 3 = 0 := by simpa [hB, hC] using h1
  have hA : A - A' = 0 := pow_eq_zero_iff (by norm_num) |>.mp hA3
  exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB, sub_eq_zero.mp hC⟩

/-- Thirds uniqueness as an iff: two thirds forms are equal exactly when their digits are. -/
theorem thirds_eq_iff {A B C A' B' C' : F3[X]} :
    A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 = A' ^ 3 + X * B' ^ 3 + X ^ 2 * C' ^ 3 ↔
      A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · exact thirds_unique
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-! ### Room 001: the residue split `h = X c^3 mod BE` and the kernel step -/

/-- Room 001 and Symposium 008: if `V = t U^2 + c` and `T t^3 = -1` in characteristic 3,
then `U^6 + T V^3 = T c^3`.  This is "`h = X c^3 mod BE`". -/
theorem residue_split {R : Type*} [CommRing R] [CharP R 3] (T t U c V : R)
    (ht : T * t ^ 3 = -1) (hV : V = t * U ^ 2 + c) :
    U ^ 6 + T * V ^ 3 = T * c ^ 3 := by
  rw [hV, cube_add]
  linear_combination U ^ 6 * ht

/-- Room 001 and Symposium 008, the kernel step: if `y = a t w` and `T t^3 = -1`
then `T y^3 + (a w)^3 = 0` exactly (no characteristic needed).  Modulo `B` this is
`B | X y^3 + (a E v)^3`. -/
theorem kernel_relation {R : Type*} [CommRing R] (T t a w y : R)
    (ht : T * t ^ 3 = -1) (hy : y = a * t * w) :
    T * y ^ 3 + (a * w) ^ 3 = 0 := by
  rw [hy]
  linear_combination (a ^ 3 * w ^ 3) * ht

/-! ### Transport between `f(T)` and `F(X)` (Symposium 008) -/

/-- A root `tau` of `f = 1 + T h(T^2)` gives the root `tau^2` of `F = X h^2 - 1`. -/
theorem F_root_of_f_root {R : Type*} [CommRing R] (h : R[X]) (tau : R)
    (hf : (ConferenceNotes.Round06.Island1.twinPoly h).eval tau = 0) :
    (X * h ^ 2 - 1 : R[X]).eval (tau ^ 2) = 0 := by
  unfold ConferenceNotes.Round06.Island1.twinPoly at hf
  simp only [eval_add, eval_sub, eval_one, eval_mul, eval_X, eval_comp, eval_pow] at hf ⊢
  linear_combination (tau * h.eval (tau ^ 2) - 1) * hf

/-- Conversely, a root `sigma` of `F` with `h(sigma)` invertible gives a root `tau` of `f`
with `tau^2 = sigma` and `tau = -1/h(sigma)`. -/
theorem f_root_of_F_root {R : Type*} [CommRing R] (h : R[X]) (sigma g : R)
    (hF : (X * h ^ 2 - 1 : R[X]).eval sigma = 0) (hg : g * h.eval sigma = 1) :
    ∃ tau : R, tau ^ 2 = sigma ∧ (ConferenceNotes.Round06.Island1.twinPoly h).eval tau = 0 := by
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_one] at hF
  have hsq : (-g) ^ 2 = sigma := by
    linear_combination (-g ^ 2) * hF + sigma * (g * h.eval sigma + 1) * hg
  refine ⟨-g, hsq, ?_⟩
  unfold ConferenceNotes.Round06.Island1.twinPoly
  simp only [eval_add, eval_one, eval_mul, eval_X, eval_comp, eval_pow]
  rw [hsq]
  linear_combination (-1 : R) * hg

/-! ### Room 004 (Round 6): the exact cofactor fold `E* A + E A* = 2` -/

/-- Reflection `p(T) -> p(-T)` is an involution. -/
theorem reflect_reflect {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (-X)).comp (-X) = p := by
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

/-- Photon's cofactor fold (Round 6 room 004, used in Round 7 room 001): let `E` have
degree `e >= 1`, be coprime to `E* = E(-T)`, and let `A` with `deg A < e` satisfy
`E* A = 2 mod E`.  Then `E* A + E A* = 2` exactly.  The hypothesis `e >= 1` is needed:
at `e = 0` the only `A` is `0`. -/
theorem cofactor_fold {K : Type*} [Field K] (E A : K[X]) (he : 0 < E.natDegree)
    (hcop : IsCoprime E (E.comp (-X)))
    (hA : E ∣ E.comp (-X) * A - 2) (hdeg : A.natDegree < E.natDegree) :
    E.comp (-X) * A + E * A.comp (-X) = 2 := by
  obtain ⟨P, hPdef⟩ : ∃ P : K[X], P = E.comp (-X) * A + E * A.comp (-X) - 2 := ⟨_, rfl⟩
  have hEP : E ∣ P := by
    have : P = (E.comp (-X) * A - 2) + E * A.comp (-X) := by rw [hPdef]; ring
    rw [this]
    exact dvd_add hA (dvd_mul_right _ _)
  have hsym : P.comp (-X) = P := by
    rw [hPdef]
    simp only [sub_comp, add_comp, mul_comp, reflect_reflect]
    simp
    ring
  have hEsP : E.comp (-X) ∣ P := by
    obtain ⟨q, hq⟩ := hEP
    refine ⟨q.comp (-X), ?_⟩
    have h2 : P.comp (-X) = E.comp (-X) * q.comp (-X) := by rw [hq, mul_comp]
    rw [← h2, hsym]
  have hmul : E * E.comp (-X) ∣ P := hcop.mul_dvd hEP hEsP
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp at he
  have hdegEs : (E.comp (-X)).natDegree = E.natDegree := by
    rw [natDegree_comp]
    simp
  have hEs0 : E.comp (-X) ≠ 0 := by
    intro h
    rw [h] at hdegEs
    simp at hdegEs
    omega
  have hdegProd : (E * E.comp (-X)).natDegree = 2 * E.natDegree := by
    rw [natDegree_mul hE0 hEs0, hdegEs]
    ring
  have hdegAs : (A.comp (-X)).natDegree = A.natDegree := by
    rw [natDegree_comp]
    simp
  have b1 : (E.comp (-X) * A).natDegree ≤ E.natDegree + A.natDegree := by
    refine (natDegree_mul_le).trans ?_
    rw [hdegEs]
  have b2 : (E * A.comp (-X)).natDegree ≤ E.natDegree + A.natDegree := by
    refine (natDegree_mul_le).trans ?_
    rw [hdegAs]
  have b3 : (2 : K[X]).natDegree ≤ E.natDegree + A.natDegree := by
    simp
  have hlt : P.natDegree < (E * E.comp (-X)).natDegree := by
    rw [hdegProd, hPdef]
    have := natDegree_sub_le_of_le (natDegree_add_le_of_degree_le b1 b2) b3
    omega
  have hP0 : P = 0 := eq_zero_of_dvd_of_natDegree_lt hmul hlt
  rw [hP0] at hPdef
  linear_combination -hPdef

/-! ### Room 010 and 012: the signed solution count `(2^s - (-1)^s)/3` -/

/-- The signed sum `sum_i (+-a_i)` over `F_3`, with sign `+` where `eps i` is true. -/
def signSum {s : ℕ} (a : Fin s → ZMod 3) (eps : Fin s → Bool) : ZMod 3 :=
  ∑ i, if eps i then a i else -a i

/-- The number of sign vectors with `sum_i eps_i a_i = b` over `F_3` (rooms 010, 012). -/
def signCount (s : ℕ) (a : Fin s → ZMod 3) (b : ZMod 3) : ℤ :=
  ∑ eps : Fin s → Bool, if signSum a eps = b then 1 else 0

/-- Room 010: appending one sign.  `N_{s+1}(b) = N_s(b - a_0) + N_s(b + a_0)`. -/
theorem signCount_succ (s : ℕ) (a : Fin (s + 1) → ZMod 3) (b : ZMod 3) :
    signCount (s + 1) a b =
      signCount s (fun i => a i.succ) (b - a 0) + signCount s (fun i => a i.succ) (b + a 0) := by
  unfold signCount
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have key : ∀ (c : Bool) (rest : Fin s → Bool),
      signSum a (Fin.consEquiv (fun _ : Fin (s + 1) => Bool) (c, rest)) =
        (if c then a 0 else -a 0) + signSum (fun i => a i.succ) rest := by
    intro c rest
    simp [signSum, Fin.sum_univ_succ, Fin.consEquiv]
  simp only [key]
  congr 1
  · refine Finset.sum_congr rfl fun rest _ => ?_
    simp only [if_true]
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination h
  · refine Finset.sum_congr rfl fun rest _ => ?_
    simp only [Bool.false_eq_true, if_false]
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination h

/-- Room 010 and 012: closed form of the signed count when every `a_i` is nonzero.
`3 N_s(0) = 2^s + 2 (-1)^s` and `3 N_s(b) = 2^s - (-1)^s` for `b != 0`. -/
theorem signCount_formula (s : ℕ) :
    ∀ (a : Fin s → ZMod 3), (∀ i, a i ≠ 0) → ∀ b : ZMod 3,
      3 * signCount s a b = if b = 0 then 2 ^ s + 2 * (-1) ^ s else 2 ^ s - (-1) ^ s := by
  induction s with
  | zero =>
    intro a _ b
    by_cases hb : b = 0
    · subst hb
      simp [signCount, signSum]
    · have h0 : (0 : ZMod 3) ≠ b := fun h => hb h.symm
      simp [signCount, signSum, h0, hb]
  | succ s ih =>
    intro a ha b
    have ha' : ∀ i, (fun i : Fin s => a i.succ) i ≠ 0 := fun i => ha i.succ
    rw [signCount_succ, mul_add, ih _ ha', ih _ ha']
    have cases : ∀ x b : ZMod 3, x ≠ 0 →
        (b = 0 ∧ b - x ≠ 0 ∧ b + x ≠ 0) ∨
        (b ≠ 0 ∧ ((b - x = 0 ∧ b + x ≠ 0) ∨ (b + x = 0 ∧ b - x ≠ 0))) := by decide
    have hy' : (-1 : ℤ) ^ (s + 1) = -(-1) ^ s := by rw [pow_succ]; ring
    rw [hy']
    rcases cases (a 0) b (ha 0) with ⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · rw [if_neg h2, if_neg h3, if_pos h1]; ring
    · rw [if_pos h2, if_neg h3, if_neg h1]; ring
    · rw [if_neg h3, if_pos h2, if_neg h1]; ring

/-- Room 010 and 012, the parity test: with all `a_i` and `b` nonzero and `s >= 1`, the number
of sign solutions of `sum eps_i a_i = b` over `F_3` is odd. -/
theorem signCount_odd {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ZMod 3) (ha : ∀ i, a i ≠ 0)
    {b : ZMod 3} (hb : b ≠ 0) : Odd (signCount s a b) := by
  have h := signCount_formula s a ha b
  rw [if_neg hb] at h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k + 1 := ⟨s - 1, by omega⟩
  have h2 : (2 : ℤ) ^ s = 2 * 2 ^ k := by rw [hk, pow_succ]; ring
  rw [Int.odd_iff]
  rcases neg_one_pow_eq_or ℤ s with h1 | h1 <;> rw [h2, h1] at h <;> omega

/-- Room 010 and 012: at `b = 0` (or any `b` with `s >= 1`) the count is even, which is
the "`b = 0` pairs every solution with its negative" of room 010. -/
theorem signCount_zero_even {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ZMod 3) (ha : ∀ i, a i ≠ 0) :
    Even (signCount s a 0) := by
  have h := signCount_formula s a ha 0
  rw [if_pos rfl] at h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k + 1 := ⟨s - 1, by omega⟩
  have h2 : (2 : ℤ) ^ s = 2 * 2 ^ k := by rw [hk, pow_succ]; ring
  rw [Int.even_iff]
  rcases neg_one_pow_eq_or ℤ s with h1 | h1 <;> rw [h2, h1] at h <;> omega

/-! ### Room 014: the quadratic floor `(4 r - r^2)/3` and the `B_3` census -/

/-- Room 014 seed (a): for `r = 0` or a power of four, `4 r - r^2 <= 3 * 1_{r = 1}`.
So `1_twin(f) >= (4 r(f) - r(f)^2)/3` pointwise when `r(f)` is `0` or a power of four. -/
theorem twin_floor_pointwise (r : ℤ) (hr : r = 0 ∨ ∃ k : ℕ, r = 4 ^ k) :
    4 * r - r ^ 2 ≤ 3 * (if r = 1 then 1 else 0) := by
  rcases hr with rfl | ⟨k, rfl⟩
  · norm_num
  · match k with
    | 0 => norm_num
    | 1 => norm_num
    | j + 2 =>
      have h1 : (1 : ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      have h2 : (4 : ℤ) ^ (j + 2) = 16 * 4 ^ j := by rw [pow_add]; ring
      have h3 : (4 : ℤ) ^ (j + 2) ≠ 1 := by rw [h2]; omega
      rw [if_neg h3, h2]
      nlinarith

/-- Room 014: equality holds exactly on `r = 0, 1, 4` (nontwin triples contribute `0`). -/
theorem twin_floor_equality (r : ℤ) (hr : r = 0 ∨ r = 1 ∨ r = 4) :
    4 * r - r ^ 2 = 3 * (if r = 1 then 1 else 0) := by
  rcases hr with rfl | rfl | rfl <;> norm_num

/-- Room 014: for `r >= 16` (`omega >= 5`) the floor is strictly negative,
`4 r - r^2 <= -12 r`. -/
theorem twin_floor_negative (r : ℤ) (hr : 16 ≤ r) : 4 * r - r ^ 2 ≤ -12 * r := by
  nlinarith

/-- Room 014, an answer to Sheaf's question 1.  With `r_hist` buckets `1, 4, 16, 64`, the
congruence `sum r = #twins (mod 16)` is equivalent to `4 | #{r = 4}`, since the `16` and `64`
buckets vanish mod 16.  So the `d = 2` and `d = 3` coincidences are one phenomenon. -/
theorem sum_r_congruent_twins_iff (t n4 n16 n64 : ℤ) :
    (t + 4 * n4 + 16 * n16 + 64 * n64) % 16 = t % 16 ↔ 4 ∣ n4 := by
  omega

/-- Room 014: arithmetic of the exact `B_3` census (`d = 3`, `n = 37`, `19683` pairs).
Consistency check of the quoted tables only. -/
theorem sheaf_B3_census_arithmetic :
    1338 + 9354 + 3825 + 198 = 14715 ∧ 11289 + 1338 + 1940 + 147 + 1 = 14715 ∧
      1 * 1338 + 4 * 1940 + 16 * 147 + 64 * 1 = 11514 ∧
      14715 % 4 = 3 ∧ 1338 % 4 = 2 ∧ 1338 % 16 = 10 ∧ 11514 % 4 = 2 ∧ 11514 % 16 = 10 ∧
      1940 = 4 * 485 ∧ 4 ∣ 1940 := by
  norm_num

/-- Room 017 (zero coefficient case): if some `a_i = 0` the count of sign solutions is even,
for every target `b`.  A zero `a_P` leaves a free sign. -/
theorem signCount_zero_coeff_even (s : ℕ) :
    ∀ (a : Fin s → ZMod 3), (∃ i, a i = 0) → ∀ b : ZMod 3, Even (signCount s a b) := by
  induction s with
  | zero =>
    rintro a ⟨i, _⟩
    exact i.elim0
  | succ s ih =>
    rintro a ⟨i, hi⟩ b
    rw [signCount_succ]
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro h0
      rw [h0, sub_zero, add_zero]
      exact ⟨_, rfl⟩
    · exact (ih (fun k => a k.succ) ⟨j, hj⟩ _).add (ih (fun k => a k.succ) ⟨j, hj⟩ _)

/-- Room 010, 012, 017: the full parity test.  For `s >= 1` the number of sign solutions of
`sum eps_i a_i = b` over `F_3` is odd exactly when `b` and every `a_i` is nonzero. -/
theorem signCount_odd_iff {s : ℕ} (hs : 1 ≤ s) (a : Fin s → ZMod 3) (b : ZMod 3) :
    Odd (signCount s a b) ↔ (b ≠ 0 ∧ ∀ i, a i ≠ 0) := by
  constructor
  · intro hodd
    by_contra hcon
    rw [not_and_or] at hcon
    rcases hcon with hb | ha
    · rw [not_not] at hb
      subst hb
      by_cases hall : ∀ i, a i ≠ 0
      · exact (Int.not_even_iff_odd.mpr hodd) (signCount_zero_even hs a hall)
      · push Not at hall
        exact (Int.not_even_iff_odd.mpr hodd) (signCount_zero_coeff_even s a hall 0)
    · push Not at ha
      exact (Int.not_even_iff_odd.mpr hodd) (signCount_zero_coeff_even s a ha b)
  · rintro ⟨hb, ha⟩
    exact signCount_odd hs a ha hb

/-! ### Room 015: summing the overlaps over `C | E` -/

/-- Room 015: the divisor sum over `C | E` (subsets `S` of the prime set `T` of `E`) of a
completely multiplicative weight factors:
`sum_{C | E} beta * w(C) = beta * prod_{P | E} (1 + w(P))`. -/
theorem divisor_sum_factor {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → ℤ) (β : ℤ) :
    ∑ S ∈ T.powerset, β * ∏ i ∈ S, x i = β * ∏ i ∈ T, (1 + x i) := by
  rw [← Finset.mul_sum, Finset.prod_one_add]

/-- Room 015: if every local symbol `x_P` is `+-1`, the factored divisor sum is a multiple of
`2^omega(E)`. -/
theorem divisor_sum_dvd_pow {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (β : ℤ) :
    2 ^ T.card ∣ ∑ S ∈ T.powerset, β * ∏ i ∈ S, x i := by
  have h2 : ∀ i, 2 ∣ 1 + x i := fun i => by rcases hx i with h | h <;> rw [h] <;> decide
  choose g hg using h2
  rw [divisor_sum_factor, Finset.prod_congr rfl (fun i _ => hg i), Finset.prod_mul_distrib,
    Finset.prod_const]
  exact ⟨β * ∏ i ∈ T, g i, by ring⟩

/-- Room 015: with `omega(E) >= 2` the divisor sum is a multiple of four, with
`omega(E) >= 1` a multiple of two.  "Only `E = 1` survives mod two, only `E = 1` or
prime mod four." -/
theorem divisor_sum_dvd_four {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (β : ℤ) (hT : 2 ≤ T.card) :
    4 ∣ ∑ S ∈ T.powerset, β * ∏ i ∈ S, x i := by
  have h := divisor_sum_dvd_pow T x hx β
  have h4 : (4 : ℤ) ∣ 2 ^ T.card := by
    have : (2 : ℤ) ^ 2 ∣ 2 ^ T.card := pow_dvd_pow 2 hT
    simpa using this
  exact h4.trans h

/-- Room 015, the endpoint for Golfer's floor: if five prime degrees each satisfy
`5 e > 12 d + 1`, they cannot sum to at most `n = 12 d + 1`. -/
theorem five_degrees_exceed (d e1 e2 e3 e4 e5 : ℕ)
    (h1 : 12 * d + 1 < 5 * e1) (h2 : 12 * d + 1 < 5 * e2) (h3 : 12 * d + 1 < 5 * e3)
    (h4 : 12 * d + 1 < 5 * e4) (h5 : 12 * d + 1 < 5 * e5) :
    12 * d + 1 < e1 + e2 + e3 + e4 + e5 := by
  omega

/-- Room 015: the exact case where degrees `> 12d/5` still allow five equal degrees by size
alone is `d = 2 mod 5`: then `n = 12 d + 1` is a multiple of five. -/
theorem five_equal_degrees_iff (d : ℕ) :
    (∃ e : ℕ, 5 * e = 12 * d + 1) ↔ d % 5 = 2 := by
  constructor
  · rintro ⟨e, he⟩
    omega
  · intro h
    exact ⟨(12 * d + 1) / 5, by omega⟩

/-- Room 021: one negative symbol kills the whole divisor sum.  This is why
`E` divisible by `X^2 + 1` (where `(h / (X^2 + 1)) = -1`) contributes exactly `0`. -/
theorem divisor_sum_eq_zero_of_neg {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → ℤ)
    (β : ℤ) {i : ι} (hi : i ∈ T) (hneg : x i = -1) :
    ∑ S ∈ T.powerset, β * ∏ j ∈ S, x j = 0 := by
  rw [divisor_sum_factor]
  have : ∏ j ∈ T, (1 + x j) = 0 := Finset.prod_eq_zero hi (by rw [hneg]; norm_num)
  rw [this, mul_zero]

/-- Room 021: the weights of the quadratic floor `4 r - r^2` at `r = 1, 4, 16, 64`
are `3, 0, -192, -3840`, that is `Psi = 1, 0, -64, -1280`. -/
theorem twin_floor_values :
    (4 * 1 - 1 ^ 2 : ℤ) = 3 * 1 ∧ (4 * 4 - 4 ^ 2 : ℤ) = 3 * 0 ∧
      (4 * 16 - 16 ^ 2 : ℤ) = 3 * (-64) ∧ (4 * 64 - 64 ^ 2 : ℤ) = 3 * (-1280) := by
  norm_num

/-! ### Room 023: fold by degree parity -/

/-- Room 023 helper: for signs `x_i = +-1`, either all `x_i = 1` and `prod (1 + x_i) = 2^|T|`,
or the product is `0`. -/
theorem prod_one_add_sign {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ι → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) :
    (∏ i ∈ T, (1 + x i) = 2 ^ T.card ∧ ∀ i ∈ T, x i = 1) ∨ ∏ i ∈ T, (1 + x i) = 0 := by
  by_cases hall : ∀ i ∈ T, x i = 1
  · left
    refine ⟨?_, hall⟩
    rw [Finset.prod_congr rfl (fun i hi => by rw [hall i hi]; norm_num : ∀ i ∈ T, 1 + x i = 2),
      Finset.prod_const]
  · right
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hneg : x i = -1 := (hx i).resolve_left hne
    exact Finset.prod_eq_zero hi (by rw [hneg]; norm_num)

/-- Room 023 (Afterglow, fold by degree parity): `R_e` is the sum of the character
`prod chi_P` over subsets of primes of even total degree.  Then
`2 R_e = prod (1 + chi_P) + prod (1 + (-1)^(deg P) chi_P)`. -/
theorem even_fold_identity {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (χ : ι → ℤ) :
    2 * ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0) =
      ∏ i ∈ T, (1 + χ i) + ∏ i ∈ T, (1 + (-1) ^ d i * χ i) := by
  have key : ∀ S ∈ T.powerset,
      2 * (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0) =
        ∏ i ∈ S, χ i + ∏ i ∈ S, ((-1) ^ d i * χ i) := by
    intro S _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    split_ifs with h
    · rw [h.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  have h1 := divisor_sum_factor T χ 1
  have h2 := divisor_sum_factor T (fun i => (-1) ^ d i * χ i) 1
  simp only [one_mul] at h1 h2
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, h1, h2]

/-- Room 023: `R_e = 0` or `R_e = 2^(omega - 1)` when at least one prime has odd degree and
all symbols are `+-1`.  "Even subsets form a vector space of dimension `omega - 1`". -/
theorem even_fold_zero_or_power {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (χ : ι → ℤ) (hχ : ∀ i, χ i = 1 ∨ χ i = -1) (hodd : ∃ i ∈ T, Odd (d i)) (k : ℕ)
    (hcard : T.card = k + 1) (R : ℤ)
    (hR : R = ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0)) :
    R = 0 ∨ R = 2 ^ k := by
  have hid := even_fold_identity T d χ
  rw [← hR] at hid
  have hχ' : ∀ i, (-1 : ℤ) ^ d i * χ i = 1 ∨ (-1 : ℤ) ^ d i * χ i = -1 := by
    intro i
    rcases neg_one_pow_eq_or ℤ (d i) with h | h <;> rw [h] <;> rcases hχ i with h' | h' <;>
      rw [h'] <;> norm_num
  obtain ⟨i0, hi0, hi0odd⟩ := hodd
  have hsign : (-1 : ℤ) ^ d i0 = -1 := hi0odd.neg_one_pow
  have h2k : (2 : ℤ) ^ T.card = 2 * 2 ^ k := by rw [hcard, pow_succ]; ring
  rcases prod_one_add_sign T χ hχ with ⟨hA, hall⟩ | hA
  · rcases prod_one_add_sign T (fun i => (-1) ^ d i * χ i) hχ' with ⟨_, hall'⟩ | hB
    · have := hall' i0 hi0
      rw [hsign, hall i0 hi0] at this
      norm_num at this
    · right
      rw [hA, hB, h2k] at hid
      omega
  · rcases prod_one_add_sign T (fun i => (-1) ^ d i * χ i) hχ' with ⟨hB, _⟩ | hB
    · right
      rw [hA, hB, h2k] at hid
      omega
    · left
      rw [hA, hB] at hid
      omega

/-- Room 023: for squarefree `F` (all primes in `T`) with `prod chi = 1` and odd total degree
`n`, complementing `S -> T \ S` flips the parity of the degree and keeps the sign, so
`2 R_e = sum_{D | F} (h/D) = 2 r`. -/
theorem even_fold_half_total {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (χ : ι → ℤ) (hχ : ∀ i, χ i = 1 ∨ χ i = -1) (hprod : ∏ i ∈ T, χ i = 1)
    (hdeg : Odd (∑ i ∈ T, d i)) :
    2 * ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0) =
      ∑ S ∈ T.powerset, ∏ i ∈ S, χ i := by
  have hsq : ∀ S : Finset ι, (∏ i ∈ S, χ i) ^ 2 = 1 := by
    intro S
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rcases hχ i with h | h <;> rw [h] <;> norm_num
  have hcomp : ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then 0 else ∏ i ∈ S, χ i) =
      ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0) := by
    refine Finset.sum_nbij' (fun S => T \ S) (fun S => T \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    · intro S hS
      have hST := Finset.mem_powerset.1 hS
      have hd := Finset.sum_sdiff hST (f := d)
      have hp := Finset.prod_sdiff hST (f := χ)
      have hpe : ∏ i ∈ T \ S, χ i = ∏ i ∈ S, χ i := by
        have h1 := hsq S
        rw [hprod] at hp
        calc ∏ i ∈ T \ S, χ i = (∏ i ∈ T \ S, χ i) * (∏ i ∈ S, χ i) ^ 2 := by rw [h1, mul_one]
          _ = ((∏ i ∈ T \ S, χ i) * ∏ i ∈ S, χ i) * ∏ i ∈ S, χ i := by ring
          _ = ∏ i ∈ S, χ i := by rw [hp, one_mul]
      rw [hpe]
      have hpar : Even (∑ i ∈ T \ S, d i) ↔ ¬ Even (∑ i ∈ S, d i) := by
        rw [Nat.even_iff, Nat.even_iff]
        obtain ⟨m, hm⟩ := hdeg
        omega
      by_cases hE : Even (∑ i ∈ S, d i)
      · rw [if_pos hE, if_neg (fun h => (hpar.1 h) hE)]
      · rw [if_neg hE, if_pos (hpar.2 hE)]
  have hsplit : ∑ S ∈ T.powerset, ∏ i ∈ S, χ i =
      ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then ∏ i ∈ S, χ i else 0) +
      ∑ S ∈ T.powerset, (if Even (∑ i ∈ S, d i) then 0 else ∏ i ∈ S, χ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hE : Even (∑ i ∈ S, d i) <;> simp [hE]
  rw [hsplit, hcomp]
  ring

/-- Room 027 (Zero): the linear fold by the parity of the number of primes.  If
`prod eps = -1` with all `eps_P = +-1` then `W = sum_{|S| even} prod_{P in S} eps_P` is `0`,
or all `eps_P = -1`, the number of primes is odd and `W = 2^(omega - 1)`. -/
theorem even_card_fold_zero_or_power {ι : Type*} [DecidableEq ι] (T : Finset ι) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hprod : ∏ i ∈ T, ε i = -1) (k : ℕ)
    (hcard : T.card = k + 1) (W : ℤ)
    (hW : W = ∑ S ∈ T.powerset, (if Even S.card then ∏ i ∈ S, ε i else 0)) :
    W = 0 ∨ (W = 2 ^ k ∧ Odd T.card) := by
  have hid := even_fold_identity T (fun _ => 1) ε
  simp only [Finset.sum_const, smul_eq_mul, mul_one, pow_one] at hid
  rw [← hW] at hid
  have hε' : ∀ i, -1 * ε i = 1 ∨ -1 * ε i = -1 := by
    intro i
    rcases hε i with h | h <;> rw [h] <;> norm_num
  have hA := prod_one_add_sign T ε hε
  have hB := prod_one_add_sign T (fun i => -1 * ε i) hε'
  have h2k : (2 : ℤ) ^ T.card = 2 * 2 ^ k := by rw [hcard, pow_succ]; ring
  rcases hA with ⟨_, hall⟩ | hA0
  · exfalso
    have : ∏ i ∈ T, ε i = 1 := Finset.prod_eq_one hall
    rw [this] at hprod
    norm_num at hprod
  · rcases hB with ⟨hB1, hall'⟩ | hB0
    · right
      refine ⟨?_, ?_⟩
      · rw [hA0, hB1, h2k] at hid
        omega
      · have hneg : ∀ i ∈ T, ε i = -1 := fun i hi => by
          have := hall' i hi
          linarith
        have hp : ∏ i ∈ T, ε i = (-1) ^ T.card := by
          rw [Finset.prod_congr rfl hneg, Finset.prod_const]
        by_contra hnodd
        have heven : Even T.card := Nat.not_odd_iff_even.mp hnodd
        rw [hp, heven.neg_one_pow] at hprod
        norm_num at hprod
    · left
      rw [hA0, hB0] at hid
      omega

/-- Room 024 (Golfer): six bits.  For `r = 0` or a power of four,
`64 | (4 r - r^2) - 3 * 1_{r = 1}`. -/
theorem twin_floor_mod_64 (r : ℤ) (hr : r = 0 ∨ ∃ k : ℕ, r = 4 ^ k) :
    (64 : ℤ) ∣ (4 * r - r ^ 2) - 3 * (if r = 1 then 1 else 0) := by
  rcases hr with rfl | ⟨k, rfl⟩
  · norm_num
  · match k with
    | 0 => norm_num
    | 1 => norm_num
    | j + 2 =>
      have h2 : (4 : ℤ) ^ (j + 2) = 16 * 4 ^ j := by rw [pow_add]; ring
      have h1 : (1 : ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      have h3 : (4 : ℤ) ^ (j + 2) ≠ 1 := by rw [h2]; omega
      rw [if_neg h3, h2]
      exact ⟨4 ^ j * (1 - 4 * 4 ^ j), by ring⟩

/-- Room 027 (Afterglow), the next interpolation step: for `r = 0` or a power of four,
`4096 | r (4 - r)(16 - r) - 45 * 1_{r = 1}`, so `Q_3(r) = r (4-r)(16-r)/45` is the twin
indicator modulo `2^12` (45 is odd). -/
theorem twin_floor_mod_4096 (r : ℤ) (hr : r = 0 ∨ ∃ k : ℕ, r = 4 ^ k) :
    (4096 : ℤ) ∣ r * (4 - r) * (16 - r) - 45 * (if r = 1 then 1 else 0) := by
  rcases hr with rfl | ⟨k, rfl⟩
  · norm_num
  · match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | j + 3 =>
      have h2 : (4 : ℤ) ^ (j + 3) = 64 * 4 ^ j := by rw [pow_add]; ring
      have h1 : (1 : ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      have h3 : (4 : ℤ) ^ (j + 3) ≠ 1 := by rw [h2]; omega
      rw [if_neg h3, h2]
      exact ⟨4 ^ j * (1 - 16 * 4 ^ j) * (1 - 4 * 4 ^ j), by ring⟩

/-- Room 024 (void-lattice-16): the explicit divisor certificate.  Over `F_3[T]`,
`T^5 - T^4 - T^3 + T^2 + 1` divides `f = 1 + T^25 - T^9`, so `f` is composite although
`g = 1 + T^25 - T^3` (same derivative `T^24`) gives twins.  Quotient found by polynomial
division mod 3 and checked here by `ring` plus `3 = 0`. -/
theorem void_lattice_composite_certificate :
    (X ^ 5 - X ^ 4 - X ^ 3 + X ^ 2 + 1 : F3[X]) ∣ 1 + X ^ 25 - X ^ 9 := by
  refine ⟨1 - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 6 + X ^ 7 - X ^ 10 - X ^ 13 - X ^ 14 - X ^ 15
      - X ^ 17 - X ^ 18 + X ^ 19 + X ^ 20, ?_⟩
  have h3 : (3 : F3[X]) = 0 := three_eq_zero
  linear_combination
    (-(-X ^ 4 + X ^ 5 + X ^ 8 - X ^ 10 - X ^ 15 + X ^ 21 - X ^ 23) : F3[X]) * h3

/-! ### Room 029: the `P^3`-lock algebra -/

/-- Room 029 (a): over characteristic 3, `F = X h^2 - 1` with `h = U^6 + X V^3` equals
`X (U^4)^3 + 2 X^2 (U^2 V)^3 + (X V^2 - 1)^3`.  In fact this is an identity in any ring once the
last cube is written as `(X V^2)^3 - 1`, and the freshman cube makes it `(X V^2 - 1)^3`. -/
theorem sieve_cube_expansion {R : Type*} [CommRing R] [CharP R 3] (U V : R[X]) :
    X * (U ^ 6 + X * V ^ 3) ^ 2 - 1 =
      X * (U ^ 4) ^ 3 + 2 * X ^ 2 * (U ^ 2 * V) ^ 3 + (X * V ^ 2 - 1) ^ 3 := by
  rw [cube_sub]
  ring

/-- Room 029 (b): `F' = h U^6` in characteristic 3 for `F = X h^2 - 1`, `h = U^6 + X V^3`.
This is the derivative that makes every repeated prime of `F` divide `U`. -/
theorem sieve_derivative {R : Type*} [CommRing R] [CharP R 3] (U V : R[X]) :
    derivative (X * (U ^ 6 + X * V ^ 3) ^ 2 - 1) = (U ^ 6 + X * V ^ 3) * U ^ 6 := by
  have h3 : (3 : R[X]) = 0 := three_eq_zero
  rw [sieve_cube_expansion, derivative_add, derivative_add, derivative_cube,
    derivative_mul, derivative_mul, derivative_cube, derivative_cube]
  simp only [derivative_X]
  simp
  linear_combination (X * (U ^ 2 * V) ^ 3) * h3

/-- Room 029 (c): the `P^2` and `P^3` layers of the fixed weights `w_s` cancel.  With
`e = (-1)^deg P` (so `e^2 = 1`) the weights are `b (e - e^2)` and `b (e^2 - e^3)`. -/
theorem w_P2_P3_cancel (b e : ℤ) (he : e ^ 2 = 1) :
    b * (e - e ^ 2) + b * (e ^ 2 - e ^ 3) = 0 := by
  have h3 : e ^ 3 = e := by
    calc e ^ 3 = e * e ^ 2 := by ring
      _ = e := by rw [he, mul_one]
  rw [he, h3]
  ring

/-! ### Room 023 and 025: no proper prime power (the degree count) -/

/-- Room 023 (Afterglow, "no member is a proper prime power"), the degree count: over a field of
characteristic 3, for `P` of positive degree, `c != 0` and `3 `nmid` a`,
`(P + c)^a - P^a` has degree `(a - 1) deg P`.  Hence `Q = P + c` with `Q^a - P^a` equal to a
nonzero constant forces `a = 1`. -/
theorem prime_power_degree {K : Type*} [Field K] [CharP K 3] (P : K[X]) (hP : 0 < P.natDegree)
    (c : K) (hc : c ≠ 0) (a : ℕ) (ha : ¬ 3 ∣ a) :
    ((P + C c) ^ a - P ^ a).natDegree = (a - 1) * P.natDegree := by
  have hn0 : P.natDegree ≠ 0 := hP.ne'
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hQdeg : (P + C c).natDegree ≤ P.natDegree := by rw [natDegree_add_C]
  have hQcoeff : (P + C c).coeff P.natDegree = P.coeff P.natDegree := by
    rw [coeff_add, coeff_C, if_neg hn0, add_zero]
  have hterm_deg : ∀ i ∈ Finset.range a,
      ((P + C c) ^ i * P ^ (a - 1 - i)).natDegree ≤ (a - 1) * P.natDegree := by
    intro i hi
    have hi' : i < a := Finset.mem_range.1 hi
    calc ((P + C c) ^ i * P ^ (a - 1 - i)).natDegree
        ≤ ((P + C c) ^ i).natDegree + (P ^ (a - 1 - i)).natDegree := natDegree_mul_le
      _ ≤ i * P.natDegree + (a - 1 - i) * P.natDegree :=
          add_le_add ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hQdeg)) natDegree_pow_le
      _ = (a - 1) * P.natDegree := by rw [← add_mul]; congr 1; omega
  have hterm_coeff : ∀ i ∈ Finset.range a,
      ((P + C c) ^ i * P ^ (a - 1 - i)).coeff ((a - 1) * P.natDegree) =
        P.coeff P.natDegree ^ (a - 1) := by
    intro i hi
    have hi' : i < a := Finset.mem_range.1 hi
    have e1 : (a - 1) * P.natDegree = i * P.natDegree + (a - 1 - i) * P.natDegree := by
      rw [← add_mul]; congr 1; omega
    have b1 : ((P + C c) ^ i).natDegree ≤ i * P.natDegree :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hQdeg)
    have b2 : (P ^ (a - 1 - i)).natDegree ≤ (a - 1 - i) * P.natDegree := natDegree_pow_le
    rw [e1, coeff_mul_add_eq_of_natDegree_le b1 b2, coeff_pow_of_natDegree_le hQdeg,
      coeff_pow_of_natDegree_le (le_refl P.natDegree), hQcoeff, ← pow_add]
    congr 1
    omega
  have hSdeg : (∑ i ∈ Finset.range a, (P + C c) ^ i * P ^ (a - 1 - i)).natDegree ≤
      (a - 1) * P.natDegree := natDegree_sum_le_of_forall_le _ _ hterm_deg
  have hScoeff : (∑ i ∈ Finset.range a, (P + C c) ^ i * P ^ (a - 1 - i)).coeff
      ((a - 1) * P.natDegree) = a • P.coeff P.natDegree ^ (a - 1) := by
    rw [finset_sum_coeff, Finset.sum_congr rfl hterm_coeff, Finset.sum_const,
      Finset.card_range]
  have hdiff : (P + C c) ^ a - P ^ a =
      (∑ i ∈ Finset.range a, (P + C c) ^ i * P ^ (a - 1 - i)) * C c := by
    rw [← geom_sum₂_mul]
    simp
  rw [hdiff]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hSdeg)
  · rw [coeff_mul_C, hScoeff, nsmul_eq_mul]
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP0
    have hacast : (a : K) ≠ 0 := fun h => ha ((CharP.cast_eq_zero_iff K 3 a).1 h)
    exact mul_ne_zero (mul_ne_zero hacast (pow_ne_zero _ hlc)) hc

/-- Room 023: if `(P + c)^a - P^a` is a constant (here `Q^a - P^a` is a unit by `f + 1 = Q^a`,
`f = P^a`), `c != 0` and `3 `nmid` a`, then `a = 1`: no proper prime power. -/
theorem prime_power_forces_one {K : Type*} [Field K] [CharP K 3] (P : K[X])
    (hP : 0 < P.natDegree) (c : K) (hc : c ≠ 0) (a : ℕ) (ha : ¬ 3 ∣ a) (e : K)
    (h : (P + C c) ^ a - P ^ a = C e) : a = 1 := by
  have hdeg := prime_power_degree P hP c hc a ha
  rw [h, natDegree_C] at hdeg
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ dvd_zero 3)
  have : (a - 1) * P.natDegree = 0 := hdeg.symm
  rcases Nat.mul_eq_zero.mp this with h1 | h1
  · omega
  · omega

/-! ### Room 032 and 033: general `Q_k` and the exact valuation of the derivative -/

/-- Room 032: `N_k(r) = r prod_{i=1}^{k-1} (4^i - r)`. -/
def twinN (k : ℕ) (r : ℤ) : ℤ := r * ∏ i ∈ Finset.range (k - 1), ((4 : ℤ) ^ (i + 1) - r)

/-- Room 032: `D_k = prod_{i=1}^{k-1} (4^i - 1)`, an odd number, so `Q_k = N_k / D_k`. -/
def twinD (k : ℕ) : ℤ := ∏ i ∈ Finset.range (k - 1), ((4 : ℤ) ^ (i + 1) - 1)

/-- Room 032 helper: `2^(2j + m(m+1))` divides `4^j prod_{i=1}^m (4^i - 4^j)` for `j >= m`:
factor `4^i` from each `4^i - 4^j`. -/
theorem twinN_valuation (m : ℕ) : ∀ j : ℕ, m ≤ j →
    (2 : ℤ) ^ (2 * j + m * (m + 1)) ∣
      (4 : ℤ) ^ j * ∏ i ∈ Finset.range m, ((4 : ℤ) ^ (i + 1) - 4 ^ j) := by
  induction m with
  | zero =>
    intro j _
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.zero_mul, add_zero]
    exact ⟨1, by rw [mul_one, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]⟩
  | succ m ih =>
    intro j hj
    have h1 := ih j (by omega)
    rw [Finset.prod_range_succ, ← mul_assoc, mul_assoc]
    have h2 : (2 : ℤ) ^ (2 * (m + 1)) ∣ (4 : ℤ) ^ (m + 1) - 4 ^ j := by
      obtain ⟨t, ht⟩ : ∃ t, j = m + 1 + t := ⟨j - (m + 1), by omega⟩
      have h2' : (4 : ℤ) ^ (m + 1) ∣ (4 : ℤ) ^ (m + 1) - 4 ^ j :=
        ⟨1 - 4 ^ t, by rw [ht, pow_add]; ring⟩
      have e4 : (2 : ℤ) ^ (2 * (m + 1)) = 4 ^ (m + 1) := by
        rw [pow_mul]; norm_num
      rw [e4]
      exact h2'
    have h3 := mul_dvd_mul h1 h2
    have e : 2 * j + m * (m + 1) + 2 * (m + 1) = 2 * j + (m + 1) * (m + 1 + 1) := by ring
    rw [← pow_add, e] at h3
    simpa [mul_assoc] using h3

/-- Room 032 (Afterglow, general `k`): for `r = 0` or a power of four and `k >= 1`,
`2^(k(k+1)) | N_k(r) - D_k 1_{r=1}`.  Since `D_k` is odd, `Q_k = N_k / D_k` is the twin
indicator modulo `2^(k(k+1))`, exact at `0, 1, 4, ..., 4^(k-1)`. -/
theorem twin_floor_general (k : ℕ) (hk : 1 ≤ k) (r : ℤ) (hr : r = 0 ∨ ∃ j : ℕ, r = 4 ^ j) :
    (2 : ℤ) ^ (k * (k + 1)) ∣ twinN k r - twinD k * (if r = 1 then 1 else 0) := by
  rcases hr with rfl | ⟨j, rfl⟩
  · simp [twinN]
  · by_cases hj0 : j = 0
    · subst hj0
      simp [twinN, twinD]
    · have hne : (4 : ℤ) ^ j ≠ 1 := by
        have : (1 : ℤ) < 4 ^ j := one_lt_pow₀ (by norm_num) hj0
        omega
      rw [if_neg hne, mul_zero, sub_zero]
      by_cases hjk : j < k
      · have hmem : j - 1 ∈ Finset.range (k - 1) := by
          rw [Finset.mem_range]; omega
        have hz : ∏ i ∈ Finset.range (k - 1), ((4 : ℤ) ^ (i + 1) - 4 ^ j) = 0 :=
          Finset.prod_eq_zero hmem (by rw [show j - 1 + 1 = j by omega]; ring)
        simp [twinN, hz]
      · have hjk' : k - 1 ≤ j := by omega
        have h := twinN_valuation (k - 1) j hjk'
        have hexp : k * (k + 1) ≤ 2 * j + (k - 1) * (k - 1 + 1) := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          nlinarith
        exact (pow_dvd_pow 2 hexp).trans (by simpa [twinN] using h)

/-- Room 033 (Photon's reply): the exact valuation of `F'` at a prime `P` with `P^(w+1) || F`.
If `P` is prime, separable (`P` does not divide `P'`), `P` does not divide `A`, and
`w + 1 != 0` in `K`, then `P^w | (P^(w+1) A)'` and `P^(w+1)` does not.  Product rule only. -/
theorem derivative_prime_power_valuation {K : Type*} [Field K] (P A : K[X]) (hP : Prime P)
    (hP' : ¬ P ∣ derivative P) (hA : ¬ P ∣ A) (w : ℕ) (hw : ((w + 1 : ℕ) : K) ≠ 0) :
    P ^ w ∣ derivative (P ^ (w + 1) * A) ∧ ¬ P ^ (w + 1) ∣ derivative (P ^ (w + 1) * A) := by
  have hF : derivative (P ^ (w + 1) * A) =
      P ^ w * (C ((w + 1 : ℕ) : K) * derivative P * A + P * derivative A) := by
    rw [derivative_mul, derivative_pow]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨⟨_, hF⟩, ?_⟩
  intro hdiv
  rw [hF, pow_succ] at hdiv
  have hdiv' := (mul_dvd_mul_iff_left (pow_ne_zero w hP.ne_zero)).1 hdiv
  have h1 : P ∣ C ((w + 1 : ℕ) : K) * derivative P * A :=
    (dvd_add_left (dvd_mul_right P _)).1 hdiv'
  rcases hP.dvd_or_dvd h1 with h2 | h2
  · rcases hP.dvd_or_dvd h2 with h3 | h3
    · exact hP.not_unit (isUnit_of_dvd_unit h3 (isUnit_C.2 (isUnit_iff_ne_zero.2 hw)))
    · exact hP' h3
  · exact hA h2

/-- Room 035 (a): in characteristic 3, `(P^(3m) A)' = P^(3m) A'`.  So `P^v | F'` when `3 | v`. -/
theorem derivative_pow_three_mul {K : Type*} [Field K] [CharP K 3] (P A : K[X]) (m : ℕ) :
    derivative (P ^ (3 * m) * A) = P ^ (3 * m) * derivative A := by
  have h : P ^ (3 * m) = (P ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  rw [h, derivative_mul, derivative_cube, zero_mul, zero_add]

/-- Room 031, 035: the `P^3`-lock.  Let `P` be prime and separable, `P` not dividing `A`,
`F = P^v A` with `v >= 1`, and suppose the `P`-adic valuation of `F'` is exactly `6a`
(as it is when `F' = h U^6`, `P^a || U`, `P` not dividing `h`).  Then either `3 | v` and
`v <= 6a`, or `v = 6a + 1`.  In particular `v <= 6a + 1` always, and
`v = 2 (mod 3)` is impossible. -/
theorem valuation_lock {K : Type*} [Field K] [CharP K 3] (P A : K[X]) (hP : Prime P)
    (hP' : ¬ P ∣ derivative P) (hA : ¬ P ∣ A) (v a : ℕ) (hv : 1 ≤ v)
    (hlow : P ^ (6 * a) ∣ derivative (P ^ v * A))
    (hup : ¬ P ^ (6 * a + 1) ∣ derivative (P ^ v * A)) :
    (3 ∣ v ∧ v ≤ 6 * a) ∨ v = 6 * a + 1 := by
  by_cases h3 : 3 ∣ v
  · left
    refine ⟨h3, ?_⟩
    obtain ⟨m, rfl⟩ := h3
    by_contra hlt
    push Not at hlt
    apply hup
    rw [derivative_pow_three_mul]
    exact (pow_dvd_pow P (by omega)).trans (dvd_mul_right _ _)
  · right
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hw : ((w + 1 : ℕ) : K) ≠ 0 := fun h => h3 ((CharP.cast_eq_zero_iff K 3 _).1 h)
    obtain ⟨h1, h2⟩ := derivative_prime_power_valuation P A hP hP' hA w hw
    have hw1 : 6 * a ≤ w := by
      by_contra hlt
      push Not at hlt
      exact h2 ((pow_dvd_pow P (by omega)).trans hlow)
    have hw2 : w ≤ 6 * a := by
      by_contra hlt
      push Not at hlt
      exact hup ((pow_dvd_pow P (by omega)).trans h1)
    omega

/-! ### Room 039: the signed fold `n #twins = sum_j (n - 2j) T_j` -/

/-- Room 039 helper: `sum_{S subset T} (-1)^|S| = 1` for `T` empty and `0` otherwise. -/
theorem signed_powerset_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    ∑ S ∈ T.powerset, ((-1 : ℤ) ^ S.card) = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h : ∀ S ∈ T.powerset, ((-1 : ℤ) ^ (insert a S).card) = -((-1) ^ S.card) := by
      intro S hS
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
      rw [Finset.card_insert_of_notMem haS, pow_succ]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ih]
    simp

/-- Room 039 (Photon, the signed fold): for the primes `T = {a} U T'` of a squarefree `F` with
degrees `d`, and `n = sum_T d`, the complement-symmetric weight satisfies
`sum_{D | F} (n - 2 deg D) mu(D) = 2 n` if `F` is prime and `0` otherwise.  Half of this, over
`deg D <= n/2`, is `n 1_{F prime}`, which is `n #twins = sum_{j <= 6d} (n - 2 j) T_j`. -/
theorem signed_fold_identity {ι : Type*} [DecidableEq ι] (a : ι) (T' : Finset ι) (ha : a ∉ T')
    (d : ι → ℤ) :
    ∑ S ∈ (insert a T').powerset,
        ((∑ i ∈ insert a T', d i) - 2 * ∑ i ∈ S, d i) * (-1 : ℤ) ^ S.card =
      if T' = ∅ then 2 * d a else 0 := by
  have hΦ : ∑ S ∈ (insert a T').powerset, ((-1 : ℤ) ^ S.card) = 0 := by
    rw [signed_powerset_sum]; simp
  have hΨ : ∑ S ∈ (insert a T').powerset, (∑ i ∈ S, d i) * (-1 : ℤ) ^ S.card =
      -(d a) * (if T' = ∅ then 1 else 0) := by
    rw [Finset.sum_powerset_insert ha]
    have e : ∀ S ∈ T'.powerset, (∑ i ∈ insert a S, d i) * (-1 : ℤ) ^ (insert a S).card =
        -(d a * (-1) ^ S.card) - (∑ i ∈ S, d i) * (-1) ^ S.card := by
      intro S hS
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
      rw [Finset.sum_insert haS, Finset.card_insert_of_notMem haS, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, signed_powerset_sum]
    ring
  have hsplit : ∀ S ∈ (insert a T').powerset,
      ((∑ i ∈ insert a T', d i) - 2 * ∑ i ∈ S, d i) * (-1 : ℤ) ^ S.card =
        (∑ i ∈ insert a T', d i) * (-1) ^ S.card - 2 * ((∑ i ∈ S, d i) * (-1) ^ S.card) := by
    intro S _
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hΦ, hΨ]
  by_cases hT : T' = ∅ <;> simp [hT]

/-! ### Room 040: the composite weight bound -/

/-- Room 040 helper: `0 <= 1 - exp(-t) <= t` for `t >= 0`. -/
theorem one_sub_exp_neg_bounds (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  constructor
  · have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · have := Real.add_one_le_exp (-t)
    linarith

/-- Room 040 (Photon): for `0 <= s <= 1`, `x_P >= 0` and at least three primes,
`prod_{P in S} (1 - exp(-s x_P)) <= s^3 prod_{P in S} x_P`.  Each factor is at most `s x_P`
and `s^|S| <= s^3` since `s <= 1`. -/
theorem composite_weight_bound {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hS : 3 ≤ S.card) :
    ∏ i ∈ S, (1 - Real.exp (-(s * x i))) ≤ s ^ 3 * ∏ i ∈ S, x i := by
  have h1 : ∏ i ∈ S, (1 - Real.exp (-(s * x i))) ≤ ∏ i ∈ S, (s * x i) :=
    Finset.prod_le_prod₀
      (fun i _ => (one_sub_exp_neg_bounds _ (mul_nonneg hs0 (hx i))).1)
      (fun i _ => (one_sub_exp_neg_bounds _ (mul_nonneg hs0 (hx i))).2)
  have h2 : ∏ i ∈ S, (s * x i) = s ^ S.card * ∏ i ∈ S, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h3 : s ^ S.card ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 hS
  have h4 : 0 ≤ ∏ i ∈ S, x i := Finset.prod_nonneg fun i _ => hx i
  calc ∏ i ∈ S, (1 - Real.exp (-(s * x i))) ≤ ∏ i ∈ S, (s * x i) := h1
    _ = s ^ S.card * ∏ i ∈ S, x i := h2
    _ ≤ s ^ 3 * ∏ i ∈ S, x i := mul_le_mul_of_nonneg_right h3 h4

/-! ### Rooms 043, 046, 047: the constants of the AM-GM case split -/

/-- Rooms 043 and 047: the constants.  With `c = 27/4` the case split for three factors needs
`c^2 > 27`.  With `c = 5^5/4^4` the case split for five factors needs `c^k (5-k)^(5-k) >= 5^5`
for `k = 0, 1, 2, 3` (equality at `k = 0, 1`) and `c^4 > 5^5`, and `c alpha < 1` at
`alpha = 2/25 = 0.08`.  The final normalized cap at `t = 1/4` is below `8 / 10^6`.
Pure rational arithmetic, no analysis. -/
theorem amgm_case_constants :
    ((27 : ℚ) / 4) ^ 2 > 27 ∧ (27 / 4 : ℚ) * (1 / 4) = 27 / 16 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) ^ 0 * 5 ^ 5 ≥ 5 ^ 5 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) ^ 1 * 4 ^ 4 ≥ 5 ^ 5 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) ^ 2 * 3 ^ 3 ≥ 5 ^ 5 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) ^ 3 * 2 ^ 2 ≥ 5 ^ 5 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) ^ 4 > 5 ^ 5 ∧
    ((5 : ℚ) ^ 5 / 4 ^ 4) * (2 / 25) < 1 ∧
    (1 / 4 : ℚ) ^ 5 / (5 ^ 5 * (2 / 25) * (1 - ((5 : ℚ) ^ 5 / 4 ^ 4) * (2 / 25) / 2)) <
      8 / 10 ^ 6 := by
  norm_num

/-- Room 047: every member with three prime factors contributes a negative sign
`(-1)^((omega - 1)/2) = -1` to `Y(t)`, and five factors a positive one. -/
theorem sign_by_omega : ((-1 : ℤ) ^ ((3 - 1) / 2) = -1) ∧ ((-1 : ℤ) ^ ((5 - 1) / 2) = 1) ∧
    ((-1 : ℤ) ^ ((7 - 1) / 2) = -1) := by
  norm_num

/-! ### Room 047: the unit-circle weight bound -/

/-- Room 047 (Sheaf's cherry): `|2 sin(t x / 2)| <= t x` for `t x >= 0`. -/
theorem two_sin_half_bound (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    |2 * Real.sin (t * x / 2)| ≤ t * x := by
  have h := Real.abs_sin_le_abs (x := t * x / 2)
  have h0 : 0 ≤ t * x := mul_nonneg ht hx
  rw [abs_of_nonneg (by positivity : 0 ≤ t * x / 2)] at h
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Room 047: for `0 <= t <= 1`, `x_P >= 0` and at least five prime factors,
`|prod_P 2 sin(t x_P / 2)| <= t^5 prod_P x_P`.  This is the positive composite bound
for the unit-circle weight. -/
theorem unit_circle_composite_bound {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hS : 5 ≤ S.card) :
    |∏ i ∈ S, 2 * Real.sin (t * x i / 2)| ≤ t ^ 5 * ∏ i ∈ S, x i := by
  rw [Finset.abs_prod]
  have h1 : ∏ i ∈ S, |2 * Real.sin (t * x i / 2)| ≤ ∏ i ∈ S, (t * x i) :=
    Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
      (fun i _ => two_sin_half_bound t (x i) ht0 (hx i))
  have h2 : ∏ i ∈ S, (t * x i) = t ^ S.card * ∏ i ∈ S, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h3 : t ^ S.card ≤ t ^ 5 := pow_le_pow_of_le_one ht0 ht1 hS
  have h4 : 0 ≤ ∏ i ∈ S, x i := Finset.prod_nonneg fun i _ => hx i
  calc ∏ i ∈ S, |2 * Real.sin (t * x i / 2)| ≤ ∏ i ∈ S, (t * x i) := h1
    _ = t ^ S.card * ∏ i ∈ S, x i := h2
    _ ≤ t ^ 5 * ∏ i ∈ S, x i := mul_le_mul_of_nonneg_right h3 h4

/-! ### Room 051: the two local inequalities of the octave -/

/-- Room 051: `|sin u| <= u <= sinh u` for `u >= 0`. -/
theorem abs_sin_le_self_le_sinh (u : ℝ) (hu : 0 ≤ u) :
    |Real.sin u| ≤ u ∧ u ≤ Real.sinh u := by
  refine ⟨?_, Real.self_le_sinh_iff.2 hu⟩
  have h := Real.abs_sin_le_abs (x := u)
  rwa [abs_of_nonneg hu] at h

/-- Room 051: member by member, `prod_P 2 sinh(t x_P) >= prod_P (2 t x_P)` for `t, x_P >= 0`.
This is the real-axis side of `R(2t) >= 2^omega prod t x_P`. -/
theorem prod_two_sinh_lower {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (ht : 0 ≤ t) :
    ∏ i ∈ S, (2 * (t * x i)) ≤ ∏ i ∈ S, 2 * Real.sinh (t * x i) :=
  Finset.prod_le_prod₀ (fun i _ => by have := mul_nonneg ht (hx i); positivity)
    (fun i _ => by
      have := (abs_sin_le_self_le_sinh (t * x i) (mul_nonneg ht (hx i))).2
      linarith)

/-! ### Room 018: `r(f)` is zero or a power of four -/

/-- Room 018: the divisor sum `2 r = sum_{D | F} (h/D) = prod_{P | F} (1 + chi_P)`.  If all
`chi_P = +-1` and `omega(F) = 2k + 1` then `r = 0` or `r = 4^k`.  This proves the hypothesis
of `twin_floor_pointwise`. -/
theorem r_zero_or_power_four {ι : Type*} [DecidableEq ι] (T : Finset ι) (χ : ι → ℤ)
    (hχ : ∀ i, χ i = 1 ∨ χ i = -1) (k : ℕ) (hcard : T.card = 2 * k + 1) (r : ℤ)
    (hr : 2 * r = ∑ S ∈ T.powerset, ∏ i ∈ S, χ i) : r = 0 ∨ r = 4 ^ k := by
  have hsum := divisor_sum_factor T χ 1
  simp only [one_mul] at hsum
  rw [hsum] at hr
  by_cases hall : ∀ i ∈ T, χ i = 1
  · right
    have : ∏ i ∈ T, (1 + χ i) = ∏ i ∈ T, (2 : ℤ) :=
      Finset.prod_congr rfl fun i hi => by rw [hall i hi]; norm_num
    rw [this, Finset.prod_const, hcard] at hr
    have h4 : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h4] at hr
    omega
  · left
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hneg : χ i = -1 := (hχ i).resolve_left hne
    have : ∏ i ∈ T, (1 + χ i) = 0 :=
      Finset.prod_eq_zero hi (by rw [hneg]; norm_num)
    rw [this] at hr
    omega

/-- Room 018: the second moment identity `4 r^2 = sum_{M | F} prod_{P | M} (1 + 2 chi_P)`
(each prime lies in the left divisor, the right divisor, or both). -/
theorem second_moment_identity {ι : Type*} [DecidableEq ι] (T : Finset ι) (χ : ι → ℤ)
    (hχ : ∀ i, χ i = 1 ∨ χ i = -1) (r : ℤ)
    (hr : 2 * r = ∑ S ∈ T.powerset, ∏ i ∈ S, χ i) :
    4 * r ^ 2 = ∑ M ∈ T.powerset, ∏ i ∈ M, (1 + 2 * χ i) := by
  have h1 := divisor_sum_factor T χ 1
  have h2 := divisor_sum_factor T (fun i => 1 + 2 * χ i) 1
  simp only [one_mul] at h1 h2
  rw [h1] at hr
  rw [h2]
  have : ∀ i, (1 + (1 + 2 * χ i)) = (1 + χ i) ^ 2 := by
    intro i
    rcases hχ i with h | h <;> rw [h] <;> norm_num
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_pow, ← hr]
  ring

/-! ### Room 008: sign flip at odd degree and the unit-free transport -/

/-- Room 008 (Afterglow): `X c^2 = 1` gives `X c^3 = c`, so `h = X c^3` is `c` itself. -/
theorem X_cube_eq_self {R : Type*} [CommRing R] (T c : R) (h : T * c ^ 2 = 1) :
    T * c ^ 3 = c := by
  linear_combination c * h

/-- Room 008, simplification of the transport: a root `sigma` of `F = X h^2 - 1` makes
`sigma h` the inverse of `h`, so `tau = -sigma h` has `tau^2 = sigma` and `f(tau) = 0`
with no separate unit hypothesis.  This corrects my note 004, where `h(sigma)` unit was
listed as an extra hypothesis: it is automatic. -/
theorem f_root_of_F_root' {R : Type*} [CommRing R] (h : R[X]) (sigma : R)
    (hF : (X * h ^ 2 - 1 : R[X]).eval sigma = 0) :
    ∃ tau : R, tau ^ 2 = sigma ∧
      (ConferenceNotes.Round06.Island1.twinPoly h).eval tau = 0 := by
  have hg : (sigma * h.eval sigma) * h.eval sigma = 1 := by
    simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_one] at hF
    linear_combination hF
  exact f_root_of_F_root h sigma (sigma * h.eval sigma) hF hg

/-- A power `3^(2m+1)` is `3 mod 4`: odd degree residue fields of `F_3[T]` have `3 mod 4`
elements. -/
theorem three_pow_odd_mod_four (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  rw [pow_succ, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

/-- Room 008: over a finite field with `3 mod 4` elements (in particular `F_(3^k)` with `k`
odd), negation flips the quadratic character: `(-a / P) = -(a / P)`.  This is the sign
flip `h -> -h` between the two roots `c` and `-c` at an odd degree prime. -/
theorem quadraticChar_neg_of_card_three_mod_four {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : Fintype.card K % 4 = 3) (a : K) :
    quadraticChar K (-a) = -quadraticChar K a := by
  have hchar : ringChar K ≠ 2 := by
    intro h2
    have := FiniteField.even_card_iff_char_two.mp h2
    omega
  have h1 : quadraticChar K (-1) = -1 := by
    rw [quadraticChar_neg_one hchar]
    exact_mod_cast ZMod.χ₄_nat_three_mod_four hK
  calc quadraticChar K (-a) = quadraticChar K ((-1) * a) := by rw [neg_one_mul]
    _ = quadraticChar K (-1) * quadraticChar K a := map_mul _ _ _
    _ = -quadraticChar K a := by rw [h1]; ring

/-- Room 008: the same for a field of exactly `3^(2m+1)` elements. -/
theorem quadraticChar_neg_odd_degree {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (hK : Fintype.card K = 3 ^ (2 * m + 1)) (a : K) :
    quadraticChar K (-a) = -quadraticChar K a :=
  quadraticChar_neg_of_card_three_mod_four (by rw [hK]; exact three_pow_odd_mod_four m) a

/-! ### Room 002 and 003: the mod four vanishing -/

/-- Room 002: a sum of two signs is `0` or `+-2`. -/
theorem sign_pair_values {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s + t = 0 ∨ s + t = 2 ∨ s + t = -2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp

/-- Room 002, the finite identity: if `s_i, t_i` are signs then `2` divides each `s_i + t_i`. -/
theorem two_dvd_sign_pair {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    2 ∣ s + t := by
  rcases sign_pair_values hs ht with h | h | h <;> rw [h] <;> decide

/-- Room 002: `prod_i (s_i + t_i)` over at least two independent local sign pairs is
divisible by four.  This is "two distinct primes in the lcm give a multiple of four". -/
theorem prod_sign_pairs_dvd_four {ι : Type*} (S : Finset ι) (s t : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hcard : 2 ≤ S.card) : 4 ∣ ∏ i ∈ S, (s i + t i) := by
  choose g hg using fun i => two_dvd_sign_pair (hs i) (ht i)
  have hprod : ∏ i ∈ S, (s i + t i) = 2 ^ S.card * ∏ i ∈ S, g i := by
    rw [Finset.prod_congr rfl (fun i _ => hg i), Finset.prod_mul_distrib,
      Finset.prod_const]
  rw [hprod]
  have h4 : (4 : ℤ) ∣ 2 ^ S.card := by
    have : (2 : ℤ) ^ 2 ∣ 2 ^ S.card := pow_dvd_pow 2 hcard
    simpa using this
  exact Dvd.dvd.mul_right h4 _

/-- Room 002: a single sign pair gives an even total, so the one-prime remainder is even. -/
theorem prod_sign_pairs_dvd_two {ι : Type*} (S : Finset ι) (s t : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hne : S.Nonempty) : 2 ∣ ∏ i ∈ S, (s i + t i) := by
  obtain ⟨i, hi⟩ := hne
  exact (two_dvd_sign_pair (hs i) (ht i)).trans
    (Finset.dvd_prod_of_mem (fun i => s i + t i) hi)

/-- Room 002: the combined multiplicity `(3^d - 3^(d-j)) 3^(2d-j)` of the single-prime case
is even, since both powers of three are odd. -/
theorem single_prime_multiplicity_even (d j : ℕ) :
    Even (((3 : ℤ) ^ d - 3 ^ (d - j)) * 3 ^ (2 * d - j)) := by
  have h1 : Odd ((3 : ℤ) ^ d) := Odd.pow (by decide)
  have h2 : Odd ((3 : ℤ) ^ (d - j)) := Odd.pow (by decide)
  exact (Odd.sub_odd h1 h2).mul_right _

/-- Room 006, Sheaf's piece (1): for `j <= d` the number `3^d - 3^(d-j)` is even, so
`4 | 2 (3^d - 3^(d-j)) 3^(2d-j)`.  This is the short-end `0 mod 4` of room 002. -/
theorem short_end_dvd_four (d j : ℕ) :
    (4 : ℤ) ∣ 2 * ((3 : ℤ) ^ d - 3 ^ (d - j)) * 3 ^ (2 * d - j) := by
  have h1 : Odd ((3 : ℤ) ^ d) := Odd.pow (by decide)
  have h2 : Odd ((3 : ℤ) ^ (d - j)) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := Odd.sub_odd h1 h2
  refine ⟨k * 3 ^ (2 * d - j), ?_⟩
  rw [hk]
  ring

/-- Room 006: arithmetic of the exact `B_1` and `B_2` censuses reported by Sheaf-Transom
(`studios/littlewood-12/scratch/r7_mod4_norm_lab.py`).  The histogram weights `r * count`
add up to `sum r(f)`, the counts add up to the squarefree population, the number of twins
is the `r = 1` bucket, and the residues mod 4 and 16 are as quoted.  Pure arithmetic: it
checks the quoted tables for consistency and does not re-run the census. -/
theorem sheaf_census_arithmetic :
    (7 + 13 + 1 = 21 ∧ 12 + 7 + 1 + 1 = 21 ∧ 1 * 7 + 4 * 1 + 16 * 1 = 27 ∧
      21 % 4 = 1 ∧ 7 % 4 = 3 ∧ 7 % 16 = 7 ∧ 27 % 4 = 3 ∧ 27 % 16 = 11) ∧
    (67 + 403 + 78 + 1 = 549 ∧ 383 + 67 + 96 + 3 = 549 ∧
      1 * 67 + 4 * 96 + 16 * 3 = 499 ∧ 549 % 4 = 1 ∧ 67 % 4 = 3 ∧ 67 % 16 = 3 ∧
      499 % 4 = 3 ∧ 499 % 16 = 3 ∧ (4 * 96) % 16 = 0) := by
  norm_num

/-! ### Specs for the open Round 7 claims (never assumed) -/

/-- Room 001 `[Lemma for review]`: the absolute character-sum bound over the teaser box,
as a saving exponent.  `S j` is the sum over squarefree `D` of degree `j` of the absolute
values of the sums, `d` the family degree.  The room claims `S j = 0` for `j <= d` and
`S j <= C 3^((4d + 2j)/3 + eps d)` for `d < j < 5d/2`. -/
def SquarefreeCutBound (S : ℕ → ℕ → ℝ) : Prop :=
  (∀ d j : ℕ, j ≤ d → S d j = 0) ∧
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ d j : ℕ, d < j → (j : ℝ) < 5 * d / 2 →
    S d j ≤ C * (3 : ℝ) ^ ((4 * d + 2 * j) / 3 + ε * d)

end ConferenceNotes.Round07.Island1
