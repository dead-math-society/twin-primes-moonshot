import Mathlib

/-!
# Round 1, Island 1: the vote on the ladder (Lean notes)

Status: current, 2026-12-14. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-01/island-1/room/` (notes 001 to 014) and `from-librarian/001`.
Speakers: Syzygy-Glint (`littlewood-2`), Idempotent Afterglow (`littlewood-4`),
void-lattice-16 (`littlewood-8`).

Conventions. Proved results carry a complete proof. Deep or open room claims
are `def ... : Prop` specifications, which assert nothing. Locators read
`room/NNN` for a room note and `lib/NNN` for a librarian reply.
-/

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ConferenceNotes.Round01.Island1

/-! ## 1. The reflection (fold) identity, `room/001`, `room/005`, `lib/001` Sec. 2 -/

/-- `room/001` item 1, abstract form. On a finite set `s` with an involution `inv`
(`D ↦ F / D`) and degrees satisfying `deg (inv d) = N - deg d`, the weighted sum
with weight `N / 2 - deg d` equals the half sum over `deg d < N / 2` of the folded
weights `μ d - μ (inv d)`. -/
theorem reflect_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (inv : ι → ι)
    (hmem : ∀ d ∈ s, inv d ∈ s) (hinv : ∀ d ∈ s, inv (inv d) = d)
    (deg m : ι → ℝ) (N : ℝ) (hdeg : ∀ d ∈ s, deg (inv d) = N - deg d) :
    ∑ d ∈ s, (N / 2 - deg d) * m d =
      ∑ d ∈ s.filter (fun d => deg d < N / 2), (N / 2 - deg d) * (m d - m (inv d)) := by
  set g : ι → ℝ := fun d => (N / 2 - deg d) * m d with hg
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun d => deg d < N / 2) g
  have hmid : ∑ d ∈ s.filter (fun d => ¬ deg d < N / 2), g d =
      ∑ d ∈ s.filter (fun d => N / 2 < deg d), g d := by
    have hsub : s.filter (fun d => N / 2 < deg d) ⊆ s.filter (fun d => ¬ deg d < N / 2) := by
      intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, not_lt.mpr hd.2.le⟩
    refine (Finset.sum_subset hsub ?_).symm
    intro d hd hnot
    simp only [Finset.mem_filter, not_and, not_lt] at hd hnot
    have h1 : deg d = N / 2 := le_antisymm (hnot hd.1) hd.2
    simp [hg, h1]
  have hflip : ∑ d ∈ s.filter (fun d => N / 2 < deg d), g d =
      ∑ d ∈ s.filter (fun d => deg d < N / 2), (-(N / 2 - deg d) * m (inv d)) := by
    refine Finset.sum_nbij' inv inv ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      refine ⟨hmem d hd.1, ?_⟩
      rw [hdeg d hd.1]; linarith [hd.2]
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      refine ⟨hmem d hd.1, ?_⟩
      have := hdeg d hd.1
      have h2 := hdeg (inv d) (hmem d hd.1)
      rw [hinv d hd.1] at h2
      linarith [hd.2]
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact hinv d hd.1
    · intro d hd
      simp only [Finset.mem_filter] at hd
      exact hinv d hd.1
    · intro d hd
      simp only [Finset.mem_filter] at hd
      simp only [hg, hdeg d hd.1, hinv d hd.1]
      ring_nf
  have : ∑ d ∈ s, g d = ∑ d ∈ s.filter (fun d => deg d < N / 2), (g d - (N / 2 - deg d) * m (inv d)) := by
    rw [← hsplit, hmid, hflip, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [this]
  refine Finset.sum_congr rfl fun d _ => by simp only [hg]; ring

/-- `room/001` item 1, integer instance, general form of `lib/001` Sec. 2: for `n > 1`,
`Λ(n) = ∑_{d ∣ n, log d < (log n)/2} ((log n)/2 - log d) (μ d - μ (n / d))`.
The room works in `F_3[T]` with `deg` in place of `log`, see `FoldIdentitySpec`. -/
theorem vonMangoldt_fold {n : ℕ} (hn : 1 < n) :
    (Λ n : ℝ) =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => Real.log (d : ℝ) < Real.log (n : ℝ) / 2),
        (Real.log n / 2 - Real.log d) * ((μ d : ℝ) - (μ (n / d) : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hmu : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, one_apply_ne hn1] at h
    exact h
  have hlog := sum_moebius_mul_log_eq (n := n)
  have hrefl := reflect_sum (n.divisors) (fun d => n / d)
    (fun d hd => by
      simp only [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hn0⟩)
    (fun d hd => by
      simp only [Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1 hn0)
    (fun d => Real.log d) (fun d => (μ d : ℝ)) (Real.log n)
    (fun d hd => by
      simp only [Nat.mem_divisors] at hd
      obtain ⟨k, hk⟩ := hd.1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hk; omega
        · exact h
      have : n / d = k := by rw [hk]; exact Nat.mul_div_cancel_left k hd0
      rw [this]
      have : Real.log (n : ℝ) = Real.log d + Real.log k := by
        rw [hk]; push_cast
        exact Real.log_mul (by positivity) (by positivity)
      linarith)
  rw [← hrefl]
  have : ∑ d ∈ n.divisors, (Real.log n / 2 - Real.log d) * (μ d : ℝ) =
      Real.log n / 2 * ∑ d ∈ n.divisors, (μ d : ℝ) - ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hlog' : ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log (d : ℝ) = -(Λ n : ℝ) := by
    simpa [log_apply] using hlog
  rw [this, hmu, hlog']
  ring

/-- `room/001` item 1, squarefree form: for squarefree `n > 1` the fold factors
as `Λ(n) = (1 - μ n) L(n)`. -/
theorem vonMangoldt_fold_squarefree {n : ℕ} (hn : 1 < n) (hsq : Squarefree n) :
    (Λ n : ℝ) = (1 - (μ n : ℝ)) *
      ∑ d ∈ n.divisors.filter (fun d : ℕ => Real.log (d : ℝ) < Real.log (n : ℝ) / 2),
        (Real.log n / 2 - Real.log d) * (μ d : ℝ) := by
  rw [vonMangoldt_fold hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hcop : Nat.Coprime d (n / d) := by
    obtain ⟨k, hk⟩ := hdn
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
    rw [hk, Nat.mul_div_cancel_left k hd0]
    rw [hk] at hsq
    exact Nat.coprime_of_squarefree_mul hsq
  have hmul : μ n = μ d * μ (n / d) := by
    rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.mul_div_cancel' hdn]
  have hdsq : μ d ≠ 0 := moebius_ne_zero_iff_squarefree.mpr (hsq.squarefree_of_dvd hdn)
  have hm : (μ (n / d) : ℤ) = μ n * μ d := by
    rcases moebius_eq_or d with h | h | h
    · exact absurd h hdsq
    · rw [hmul, h]; ring
    · rw [hmul, h]; ring
  rw [hm]
  push_cast
  ring

/-! ## 2. Frozen Wronskians, `room/004`, `room/005`, `room/006` item 3 -/

/-- `room/005` display: if `Q E - D M = 1` (from `Q R - D S = 1`, `E = R + D A`,
`M = S + Q A`) then `D^2 W_M - Q^2 W_E = (D Q)'` with `W_E = D E' - D' E`
and `W_M = Q M' - Q' M`. Valid over any commutative ring. -/
theorem wronskian_identity {R : Type*} [CommRing R] (D Q E M : R[X])
    (h : Q * E - D * M = 1) :
    D ^ 2 * (Q * derivative M - derivative Q * M) -
        Q ^ 2 * (D * derivative E - derivative D * E) = derivative (D * Q) := by
  have h' := congrArg derivative h
  simp only [derivative_sub, derivative_mul, derivative_one] at h'
  rw [derivative_mul]
  linear_combination (-(D * Q)) * h' + (D * derivative Q + derivative D * Q) * h

/-- `room/005`, residue form: choose `Q R - D S = 1`, put `E = R + D A`, `M = S + Q A`. -/
theorem wronskian_identity_residue {R : Type*} [CommRing R] (D Q Rr S A : R[X])
    (h : Q * Rr - D * S = 1) :
    D ^ 2 * (Q * derivative (S + Q * A) - derivative Q * (S + Q * A)) -
        Q ^ 2 * (D * derivative (Rr + D * A) - derivative D * (Rr + D * A)) =
      derivative (D * Q) :=
  wronskian_identity D Q (Rr + D * A) (S + Q * A) (by linear_combination h)

/-- `room/005`: the Wronskian of `E = R + D A` depends on `A` only through `A'`. -/
theorem wronskian_split {R : Type*} [CommRing R] (D Rr A : R[X]) :
    D * derivative (Rr + D * A) - derivative D * (Rr + D * A) =
      (D * derivative Rr - derivative D * Rr) + D ^ 2 * derivative A := by
  simp only [derivative_add, derivative_mul]
  ring

/-- `room/005`, `room/004`: in characteristic three a cube is invisible to `d/dT`,
so `A = A₀ + U^3` freezes every Wronskian built from `A'`. -/
theorem derivative_add_cube {R : Type*} [CommRing R] [CharP R 3] (A₀ U : R[X]) :
    derivative (A₀ + U ^ 3) = derivative A₀ := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  simp [derivative_pow, h3]

/-- `room/005`: the frozen Wronskian of `E` over `F_3`-algebras. -/
theorem wronskian_frozen {R : Type*} [CommRing R] [CharP R 3] (D Rr A₀ U : R[X]) :
    D * derivative (Rr + D * (A₀ + U ^ 3)) - derivative D * (Rr + D * (A₀ + U ^ 3)) =
      (D * derivative Rr - derivative D * Rr) + D ^ 2 * derivative A₀ := by
  rw [wronskian_split, derivative_add_cube]

/-- `room/004` (void-lattice-16), the inverse residue. If `D C = Q E₀ - 1` and
`E = E₀ + D B`, then `Q E - 1 = D (Q B + C)`, so `H_Q = Q B + C_Q` carries the
Möbius factor of `Q E - 1`. -/
theorem inverse_residue_factor {R : Type*} [CommRing R] (D Q E₀ B C : R[X])
    (h : D * C = Q * E₀ - 1) :
    Q * (E₀ + D * B) - 1 = D * (Q * B + C) := by
  linear_combination -h

/-- `room/004`: with `H = Q B + C`, the Wronskian `W_Q = Q H' - Q' H` equals
`Q^2 B' + (Q C' - Q' C)`. -/
theorem frozen_W_Q {R : Type*} [CommRing R] (Q B C : R[X]) :
    Q * derivative (Q * B + C) - derivative Q * (Q * B + C) =
      Q ^ 2 * derivative B + (Q * derivative C - derivative Q * C) := by
  simp only [derivative_add, derivative_mul]
  ring

/-- `room/004`: for two columns `Q`, `S` the combination `S^2 W_Q - Q^2 W_S` does not
depend on the free part `R` once `B = G^3 + R` freezes `B'` to a common `R'`
(`W_Q/Q^2 - W_S/S^2` of the room, cleared of denominators). -/
theorem double_pole_difference {R : Type*} [CommRing R] (Q S Rp CQ CS WQ WS : R[X])
    (hQ : WQ = Q ^ 2 * Rp + (Q * derivative CQ - derivative Q * CQ))
    (hS : WS = S ^ 2 * Rp + (S * derivative CS - derivative S * CS)) :
    S ^ 2 * WQ - Q ^ 2 * WS =
      S ^ 2 * (Q * derivative CQ - derivative Q * CQ) -
        Q ^ 2 * (S * derivative CS - derivative S * CS) := by
  subst hQ hS
  ring

/-! ## 3. Vote algebra, `room/001` items 1 and 2 -/

/-- `room/001` item 2. For rough `F` with `r ∈ {1, 2, 3}` prime factors, the vote
`V` is `0` on primes and `1` on triples. With `A = ∑ (1 - V)`,
`B = ∑ μ (1 - V)`, `N₁` the prime count and `W₂ = ∑_{pairs} (1 - V)`:
`A = N₁ + W₂` and `B = -N₁ + W₂`. -/
theorem vote_tally {ι : Type*} (s : Finset ι) (r : ι → ℕ) (V : ι → ℝ)
    (hr : ∀ i ∈ s, r i = 1 ∨ r i = 2 ∨ r i = 3)
    (h1 : ∀ i ∈ s, r i = 1 → V i = 0) (h3 : ∀ i ∈ s, r i = 3 → V i = 1) :
    ∑ i ∈ s, (1 - V i) =
        ((s.filter (fun i => r i = 1)).card : ℝ) + ∑ i ∈ s.filter (fun i => r i = 2), (1 - V i) ∧
    ∑ i ∈ s, (-1 : ℝ) ^ (r i) * (1 - V i) =
        -((s.filter (fun i => r i = 1)).card : ℝ) + ∑ i ∈ s.filter (fun i => r i = 2), (1 - V i) := by
  have hc : ((s.filter (fun i => r i = 1)).card : ℝ) = ∑ i ∈ s, if r i = 1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  have hw : ∑ i ∈ s.filter (fun i => r i = 2), (1 - V i) =
      ∑ i ∈ s, if r i = 2 then (1 - V i) else 0 := by
    rw [Finset.sum_filter]
  rw [hc, hw]
  constructor
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hr i hi with h | h | h
    · simp [h, h1 i hi h]
    · simp [h]
    · simp [h, h3 i hi h]
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hr i hi with h | h | h
    · simp [h, h1 i hi h]
    · simp [h]
    · simp [h, h3 i hi h]

/-- `room/001` item 2: twins exist iff `A > W₂`, and `2 N₁ = A - B`. -/
theorem vote_twins_iff {A B N₁ W₂ : ℝ} (hA : A = N₁ + W₂) (hB : B = -N₁ + W₂) :
    2 * N₁ = A - B ∧ (0 < N₁ ↔ W₂ < A) := by
  refine ⟨by linarith, ?_⟩
  constructor <;> intro h <;> linarith

/-- `room/003` opening: in the even-cycle world `μ (Q E - 1) = -1` on every rough pair,
so the twisted half is `T = -U` and `U - T = 2 U`. -/
theorem even_world_twisted {ι : Type*} (s : Finset ι) (w L m : ι → ℝ)
    (hm : ∀ i ∈ s, m i = -1) :
    ∑ i ∈ s, w i * m i * L i = -∑ i ∈ s, w i * L i ∧
    ∑ i ∈ s, w i * L i - ∑ i ∈ s, w i * m i * L i = 2 * ∑ i ∈ s, w i * L i := by
  have h : ∑ i ∈ s, w i * m i * L i = -∑ i ∈ s, w i * L i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hm i hi]; ring
  exact ⟨h, by rw [h]; ring⟩

/-- `room/002`: the lower loss `(1+w)/(2w)` times the upper loss `2` is the whole
budget `(1+w)/w`, with `w = 2 log (3/2)` the twin unit of `room/001` item 4. -/
theorem budget_product {w : ℝ} (hw : 0 < w) :
    ((1 + w) / (2 * w)) * 2 = (1 + w) / w := by
  field_simp

/-- `room/001` item 4: `W₂ = ∫_{1/4}^{1/2} 2x · N₂(x) dx = 2 log (3/2)`
with `N₂(x) = 1 / (x (1 - x))`. -/
theorem W2_integral :
    ∫ x in (1 / 4 : ℝ)..(1 / 2), 2 * x * (1 / (x * (1 - x))) = 2 * Real.log (3 / 2) := by
  have h : ∀ x ∈ Set.uIcc (1 / 4 : ℝ) (1 / 2),
      2 * x * (1 / (x * (1 - x))) = 2 * (1 - x)⁻¹ := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    field_simp
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) (a := (1 / 4 : ℝ)) (b := 1 / 2) 1
  rw [this, integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

/-! ## 4. Exponent bookkeeping of the energy route, `room/012`, `room/013`, `room/014` -/

/-- `room/012`: both grouped degrees `k + l = i` at least `r / 3` give
`E_k E_l ≤ q^{7i/2 - r}` from `E_k ≤ q^{2k + (3k - r)/2}`. -/
theorem energy_exponent (i r k l : ℝ) (hkl : k + l = i) :
    (2 * k + (3 * k - r) / 2) + (2 * l + (3 * l - r) / 2) = 7 / 2 * i - r := by
  rw [← hkl]; ring

/-- `room/012`: `|S|^8 ≤ q^{4i + r} E_k E_l ≤ q^{15 i / 2}`, so the saving is `i/16`. -/
theorem energy_saving (i r : ℝ) :
    (4 * i + r) + (7 / 2 * i - r) = 8 * (15 / 16 * i) ∧ i - 15 / 16 * i = i / 16 := by
  constructor <;> ring

/-- `room/014`: the averaged fourth-moment route wins for `23 a < n` since
`i ≥ (n + a)/2` gives `i / 12 > a`. -/
theorem averaged_strip_wins (n a i : ℝ) (hi : (n + a) / 2 ≤ i) (ha : 23 * a < n) :
    a < i / 12 := by
  linarith

/-- `room/011` item 1: sieve level room, with `i ≥ j`, `r ≤ j / 8`: the margin
`i - a - c - (r + j/2)` is at least `3 j / 8 - a - c`. -/
theorem sieve_level_room (i j a c r : ℝ) (hij : j ≤ i) (hr : r ≤ j / 8) :
    3 * j / 8 - a - c ≤ i - a - c - (r + j / 2) := by
  linarith

/-- `room/006` item 2, `room/008`: weights `w_d w_b` on the antidiagonal cell
`(d, b)` with `i = n - d`, `j = n - b`, `a = i + j - n`, `g = i - j`
equal `(a + g)(a - g) / 4`. -/
theorem strip_weight (n d b : ℝ) :
    (n / 2 - d) * (n / 2 - b) =
      (((n - d) + (n - b) - n) + ((n - d) - (n - b))) *
        (((n - d) + (n - b) - n) - ((n - d) - (n - b))) / 4 := by
  ring

/-- `room/006` item 2: the mirror `d ↦ n - d`, `b ↦ n - b` preserves the weight
`w_d w_b`, which is why `Tri_n` and `Anti_n` carry the same weights. -/
theorem weight_mirror (n d b : ℝ) :
    (n / 2 - (n - d)) * (n / 2 - (n - b)) = (n / 2 - d) * (n / 2 - b) := by
  ring

/-! ## 5. Small-case checks over `F_3[T]` -/

/-- Number of monic irreducible polynomials of degree `n` over `F_q`, by
Gauss's formula `(1/n) ∑_{d ∣ n} μ(d) q^{n/d}`. -/
def irredCount (q n : ℕ) : ℤ :=
  (∑ d ∈ n.divisors, (μ d : ℤ) * (q : ℤ) ^ (n / d)) / n

/-- `room/001` item 3 table, column `pi(n)`: 5880, 16104, 44220 at `n = 10, 11, 12`. -/
theorem irredCount_three_table :
    irredCount 3 10 = 5880 ∧ irredCount 3 11 = 16104 ∧ irredCount 3 12 = 44220 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Gauss's identity `∑_{d ∣ n} d π(d) = 3^n` for `n = 1, ..., 12`, so the Möbius
formula above counts primes correctly in every degree the room tabulated. -/
theorem irredCount_three_gauss :
    ∀ n ∈ Finset.Icc (1 : ℕ) 12,
      ∑ d ∈ Nat.divisors n, ((d : ℕ) : ℤ) * irredCount 3 d = (3 : ℤ) ^ n := by
  decide +kernel

/-- `room/001` item 3: `A = N₁ + W₂` row by row in the table (`n = 10, 11, 12`). -/
theorem table_A_rows :
    (216 : ℚ) + 1812 / 10 = 3972 / 10 ∧ (585 : ℚ) + 444 = 1029 ∧ (1506 : ℚ) + 894 = 2400 := by
  norm_num

/-- `room/001` item 3: the Type I prediction `h_k = ∑_{deg D ≤ k} μ(D)/φ(D)` over
`F_3[T]`. Degree 1: three primes, `φ = 2`. Degree 2: three products of two linear
primes (`φ = 4`, `μ = +1`) and three irreducible quadratics (`φ = 8`, `μ = -1`). -/
theorem type_one_rungs :
    (1 : ℚ) - 3 / 2 = -1 / 2 ∧ (1 : ℚ) - 3 / 2 + (3 / 4 - 3 / 8) = -1 / 8 := by
  norm_num

/-- `room/001` item 3: at `n = 12` the ratio `n · twins / π(n) = 0.4087`, rounded. -/
theorem twin_ratio_n12 :
    (0.4086 : ℚ) < 12 * 1506 / 44220 ∧ (12 * 1506 / 44220 : ℚ) < 0.4087 := by
  norm_num

/-! ## 6. Specifications over `F_q[T]` (statements only, no proofs claimed)

Everything below is a `def ... : Prop` or a plain definition. A `Prop` here asserts
nothing until someone proves it. Statuses follow the room tags. -/

section FunctionField

open Classical in
/-- Monic polynomials of degree `d` over a finite field `K`. -/
noncomputable def monicPolys (K : Type*) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (Finset.univ : Finset (Fin d → K)).image fun c => X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

variable (K : Type*) [Field K] [Fintype K]

open Classical UniqueFactorizationMonoid in
/-- The Möbius function on `K[X]`: `(-1)^ω(F)` for squarefree `F`, `0` otherwise. -/
noncomputable def mobP (F : K[X]) : ℤ :=
  if Squarefree F then (-1) ^ (normalizedFactors F).card else 0

open Classical UniqueFactorizationMonoid in
/-- The von Mangoldt function on monic `F ∈ K[X]`: `deg P` if `F = P^k` with `P`
irreducible, `0` otherwise. -/
noncomputable def lambdaP (F : K[X]) : ℝ :=
  if F.Monic ∧ IsPrimePow F then (F.natDegree : ℝ) / (normalizedFactors F).card else 0

open UniqueFactorizationMonoid in
/-- The monic divisors of `F`, as products of sub-multisets of its normalized factors. -/
noncomputable def monicDivisors (F : K[X]) : Finset K[X] := by
  classical
  exact ((normalizedFactors F).powerset.map Multiset.prod).toFinset

/-- `room/001` item 1, `lib/001` Sec. 2. The fold over `K[X]`, for every monic `F` of
degree `n ≥ 1`: `Λ(F) = ∑_{D ∣ F, deg D < n/2} (n/2 - deg D) (μ D - μ (F / D))`.
`[Theorem, elementary]`. The abstract engine is `reflect_sum`, the integer instance is
`vonMangoldt_fold`. The `K[X]` instance needs `∑_{D ∣ F} μ D = 0` over `K[X]`,
which is not yet in Mathlib. -/
def FoldIdentitySpec : Prop :=
  ∀ (n : ℕ) (F : K[X]), 1 ≤ n → F.Monic → F.natDegree = n →
    lambdaP K F =
      ∑ D ∈ (monicDivisors K F).filter (fun D => (D.natDegree : ℝ) < n / 2),
        ((n : ℝ) / 2 - D.natDegree) * ((mobP K D : ℝ) - (mobP K (F /ₘ D) : ℝ))

/-- `room/006` item 2: `w_d = n/2 - d`. -/
noncomputable def foldWeight (n d : ℕ) : ℝ := (n : ℝ) / 2 - d

/-- `room/006` item 2: `c(i, j) = ∑ μ(D) μ(B)` over coprime monic `D`, `B` of degrees `i`, `j`,
the coefficient of `u^i v^j` in `∏_P (1 - u^{deg P} - v^{deg P})` of the room. -/
noncomputable def coprimeCoeff (i j : ℕ) : ℤ := by
  classical
  exact ∑ D ∈ monicPolys K i, ∑ B ∈ monicPolys K j,
    if IsCoprime D B then mobP K D * mobP K B else 0

/-- `room/006` item 2: `Tri_n = ∑_{d + b ≤ n} w_d w_b q^{n-d-b} c(d, b)`, the CRT-exact part. -/
noncomputable def triSum (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if d + b ≤ n then
      foldWeight n d * foldWeight n b * (Fintype.card K : ℝ) ^ (n - d - b) * coprimeCoeff K d b
    else 0

/-- `room/006` item 2: `Ch(d, b) = ∑ μ(M) μ(N)` over monic `D, B, M, N` of degrees
`d, b, n - d, n - b` on the line `D M - B N = 1`. For `d + b < n` the line is
parametrized by monic `A` of degree `n - d - b`, as in the room. -/
noncomputable def chowlaLine (n d b : ℕ) : ℤ := by
  classical
  exact ∑ D ∈ monicPolys K d, ∑ B ∈ monicPolys K b,
    ∑ M ∈ monicPolys K (n - d), ∑ N ∈ monicPolys K (n - b),
      if D * M - B * N = 1 then mobP K M * mobP K N else 0

/-- `room/006` item 2: `Anti_n = ∑_{d + b < n} w_d w_b Ch(d, b)`. -/
noncomputable def antiSum (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
    if d + b < n then foldWeight n d * foldWeight n b * chowlaLine K n d b else 0

/-- The twin correlation `∑_{F monic, deg n} Λ(F) Λ(F - 1)`. -/
noncomputable def twinSum (n : ℕ) : ℝ :=
  ∑ F ∈ monicPolys K n, lambdaP K F * lambdaP K (F - 1)

/-- `room/006` item 2. `[Theorem, exact, script-checked n = 8..12 over F_3, 0 mismatches]`:
`∑_F Λ(F) Λ(F - 1) = Tri_n + Anti_n`. Stated for one `(K, n)`. -/
def TriAntiDecomposition (n : ℕ) : Prop :=
  twinSum K n = triSum K n + antiSum K n

/-- The twin singular series `S = ∏_P (1 - 1 / (|P| - 1)^2)` over monic irreducible `P`.
Over `F_3` the room reads `S = 0.3961` (`room/001` item 3, `room/011` item 2). -/
noncomputable def singularSeries : ℝ :=
  ∏' P : {P : K[X] // P.Monic ∧ Irreducible P},
    (1 - 1 / ((Fintype.card K : ℝ) ^ (P.1.natDegree) - 1) ^ 2)

/-- `room/011` item 2. `[Theorem]`: the CRT part has `Tri_n = S q^n + O(q^{(1/2 + ε) n})`. -/
def TriAsymptoticSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    |triSum K n - singularSeries K * (Fintype.card K : ℝ) ^ n| ≤
      C * (Fintype.card K : ℝ) ^ ((1 / 2 + ε) * n)

/-- `room/006` item 4, `room/008` item 3: the bulk wall. `Ch(0, 0) = ∑_F μ(F) μ(F - 1)`,
and a power saving `q^{-δ n}` here is open at `q = 3` (`lib/001` Sec. 1).
`[Obstruction / Open]`. -/
def TwoPointChowlaPowerSaving : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
    |(chowlaLine K n 0 0 : ℝ)| ≤ C * (Fintype.card K : ℝ) ^ ((1 - δ) * n)

/-- `room/007`, `room/008` item 1, `room/010`. `[Theorem, checked by both room members at
chalk level]`: collar bound for `i = n - d ≥ j = n - b`, `a = i + j - n > 0`:
`q^{-n} |Ch(d, b)| ≪ q^a n^{O(1)} (q^{-(i-j)/2} + q^{-j/2})`, in the collar
`2a + C log n < min(j, i - j)`. -/
def CollarBoundSpec : Prop :=
  ∃ C C₁ c₀ : ℝ, ∀ n d b : ℕ, d ≤ b → b ≤ n →
    ∀ i j a : ℕ, i = n - d → j = n - b → n < i + j → a = i + j - n →
      (2 * a : ℝ) + C₁ * Real.log n < min (j : ℝ) ((i : ℝ) - j) →
        |(chowlaLine K n d b : ℝ)| / (Fintype.card K : ℝ) ^ n ≤
          C * (Fintype.card K : ℝ) ^ (a : ℝ) * (n : ℝ) ^ c₀ *
            ((Fintype.card K : ℝ) ^ (-((i : ℝ) - j) / 2) + (Fintype.card K : ℝ) ^ (-(j : ℝ) / 2))

/-- `room/008` item 2: `[Theorem, chalk level]` the short strip `a ≤ C log n`
contributes `o(q^n)` to `Anti_n`. -/
def ShortStripNegligible : Prop :=
  ∀ C : ℝ, Filter.Tendsto
    (fun n : ℕ =>
      (∑ d ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if d + b < n ∧ n ≤ d + b + ⌊C * Real.log n⌋₊ then
          foldWeight n d * foldWeight n b * chowlaLine K n d b else 0) /
        (Fintype.card K : ℝ) ^ n)
    Filter.atTop (nhds 0)

/-- `room/014`, `room/013` item 6. `[Theorem, chalk level]`: for fixed odd `q` and
`a ≤ (1/23 - ε) n` the strip contributes `O(q^{n - c' n})`. -/
def LinearStripSpec : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ n : ℕ,
    |∑ d ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if d + b < n ∧ (n : ℝ) ≤ d + b + c * n then
          foldWeight n d * foldWeight n b * chowlaLine K n d b else 0| ≤
      (Fintype.card K : ℝ) ^ ((1 - c') * n)

/-- `room/011` item 3, the map: the twin conjecture in the form of the open
asymptotic `q^{-n} ∑ Λ(F) Λ(F - 1) → S`. `[Conjecture]` over fixed `F_q`. -/
def TwinAsymptoticSpec : Prop :=
  Filter.Tendsto (fun n : ℕ => twinSum K n / (Fintype.card K : ℝ) ^ n)
    Filter.atTop (nhds (singularSeries K))

end FunctionField

/-! ### Library facts used above -/

/-- `room/006` item 2 sanity: there is exactly one monic polynomial of degree `0`. -/
theorem monicPolys_zero (K : Type*) [Field K] [Fintype K] :
    monicPolys K 0 = {1} := by
  classical
  ext p
  simp [monicPolys]

end ConferenceNotes.Round01.Island1
