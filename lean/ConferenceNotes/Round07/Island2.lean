import Mathlib
import ConferenceNotes.Round06.Island2

/-!
# Round 7, Island 2: the fiber-count repair of the radical bound, and  ( is not needed)the divisor bound

Status: live, 2026-12-15. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-07/island-2/room/001` (Syzygy-Glint, Section 4 catch, Section 2 `E_div`, Section 5 Q2).
Locators read `r7/NNN` (room) and  ( is not needed)`r6/NNN`, `r5/NNN`.
-/

open Finset

namespace ConferenceNotes.Round07.Island2

open ConferenceNotes.Round06.Island2

/-! ## 1. `r7/001` Sec. 4: counting fibers of `(s, w) -> s w` instead of radicals -/

/-- `r7/001` Sec. 4: the total radical size is at most `#S` (the `w = 0` column) plus
`#Nset * c`, where `f` maps nonzero incidences into `Nset` with fibers of size at most `c`. -/
theorem radical_fiber_bound {ι κ ν : Type*} [Zero κ] [DecidableEq κ] [DecidableEq ν]
    (S : Finset ι) (W : Finset κ) (r : ι → κ → Prop) [∀ s w, Decidable (r s w)]
    (f : ι → κ → ν) (Nset : Finset ν) (c : ℕ)
    (hmaps : ∀ s ∈ S, ∀ w ∈ W, r s w → w ≠ 0 → f s w ∈ Nset)
    (hfiber : ∀ N ∈ Nset,
      (((S ×ˢ W).filter (fun p => r p.1 p.2 ∧ p.2 ≠ 0 ∧ f p.1 p.2 = N)).card ≤ c)) :
    ∑ s ∈ S, (W.filter (r s)).card ≤ S.card + Nset.card * c := by
  classical
  set J := (S ×ˢ W).filter (fun p => r p.1 p.2) with hJ
  set I := (S ×ˢ W).filter (fun p => r p.1 p.2 ∧ p.2 ≠ 0) with hI
  have h1 : ∑ s ∈ S, (W.filter (r s)).card = J.card := by
    rw [hJ, Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  have h2 : J ⊆ (S ×ˢ ({0} : Finset κ)) ∪ I := by
    intro p hp
    rw [hJ, mem_filter, mem_product] at hp
    rw [mem_union, hI, mem_filter, mem_product, mem_product, mem_singleton]
    by_cases h0 : p.2 = 0
    · exact Or.inl ⟨hp.1.1, h0⟩
    · exact Or.inr ⟨hp.1, hp.2, h0⟩
  have h3 : I.card ≤ c * Nset.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun p => f p.1 p.2) (t := Nset)
    · intro p hp
      rw [hI, mem_filter, mem_product] at hp
      exact hmaps _ hp.1.1 _ hp.1.2 hp.2.1 hp.2.2
    · intro N hN
      have := hfiber N hN
      convert this using 2
      ext p
      simp only [hI, mem_filter, and_assoc]
  have h4 : (S ×ˢ ({0} : Finset κ)).card = S.card := by simp
  calc ∑ s ∈ S, (W.filter (r s)).card = J.card := h1
    _ ≤ ((S ×ˢ ({0} : Finset κ)) ∪ I).card := card_le_card h2
    _ ≤ (S ×ˢ ({0} : Finset κ)).card + I.card := card_union_le _ _
    _ ≤ S.card + Nset.card * c := by rw [h4, mul_comm Nset.card]; omega

/-- `r7/001` Sec. 4, the repaired Bounty #4: `|S_s| <= A sqrt(K_s)` with the fiber count gives
`sum |S_s| <= A sqrt(#S * (#S + #Nset * c))`, with no multiplicity cap on `w`. -/
theorem radical_fiber_average {ι κ ν : Type*} [Zero κ] [DecidableEq κ] [DecidableEq ν]
    (S : Finset ι) (W : Finset κ) (r : ι → κ → Prop) [∀ s w, Decidable (r s w)]
    (f : ι → κ → ν) (Nset : Finset ν) (c : ℕ) (Sv : ι → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hS : ∀ s ∈ S, |Sv s| ≤ A * √((W.filter (r s)).card))
    (hmaps : ∀ s ∈ S, ∀ w ∈ W, r s w → w ≠ 0 → f s w ∈ Nset)
    (hfiber : ∀ N ∈ Nset,
      (((S ×ˢ W).filter (fun p => r p.1 p.2 ∧ p.2 ≠ 0 ∧ f p.1 p.2 = N)).card ≤ c)) :
    ∑ s ∈ S, |Sv s| ≤ A * √(S.card * ((S.card : ℝ) + Nset.card * c)) := by
  have hT : ∑ s ∈ S, ((W.filter (r s)).card : ℝ) ≤ (S.card : ℝ) + Nset.card * c := by
    exact_mod_cast radical_fiber_bound S W r f Nset c hmaps hfiber
  exact radical_average_bound S (fun s => ((W.filter (r s)).card : ℝ)) Sv A _ hA
    (fun _ _ => Nat.cast_nonneg _) hS hT

/-- `r7/001` Sec. 4: with `#S, #Nset <= 3^m` and  ( is not needed)`c` small the total is `3^(m + o(m))`,
the chalk bound `sum K_s <= 3^(m + o(m))`. Here the arithmetic: `#S + #Nset * c <= 3^m (1 + c)`. -/
theorem fiber_total_le {a b c T : ℕ} (ha : a ≤ T) (hb : b ≤ T) :
    a + b * c ≤ T * (1 + c) := by
  nlinarith [Nat.zero_le (b * c), Nat.mul_le_mul_right c hb]

/-! ## 2. `r7/001` Sec. 2: the divisor bound `tau(N) <= (D + 1)^K 2^(D/(k+1))` -/

/-- `r7/001` Sec. 2 (`E_div`): for a factorization with exponents `a i` on primes of degree
`deg i >= 1` and  ( is not needed)`sum a_i deg_i <= D`, if at most `K` primes have degree `<= k` then
`prod (a_i + 1) <= (D + 1)^K * 2^(D/(k+1))`. -/
theorem divisor_count_bound {ι : Type*} (P : Finset ι) (a deg : ι → ℕ) (D k K : ℕ)
    (hdeg : ∀ i ∈ P, 1 ≤ deg i) (hsum : ∑ i ∈ P, a i * deg i ≤ D)
    (hsmall : (P.filter (fun i => deg i ≤ k)).card ≤ K) :
    ∏ i ∈ P, (a i + 1) ≤ (D + 1) ^ K * 2 ^ (D / (k + 1)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun i => deg i ≤ k)]
  apply Nat.mul_le_mul
  · -- small primes: each factor is at most `D + 1`
    have hle : ∀ i ∈ P.filter (fun i => deg i ≤ k), a i + 1 ≤ D + 1 := by
      intro i hi
      rw [mem_filter] at hi
      have h1 : a i * deg i ≤ ∑ j ∈ P, a j * deg j :=
        Finset.single_le_sum (f := fun j => a j * deg j) (fun _ _ => Nat.zero_le _) hi.1
      have h2 : a i ≤ a i * deg i := Nat.le_mul_of_pos_right _ (hdeg i hi.1)
      omega
    calc ∏ i ∈ P.filter (fun i => deg i ≤ k), (a i + 1)
        ≤ (D + 1) ^ (P.filter (fun i => deg i ≤ k)).card := Finset.prod_le_pow_card _ _ _ hle
      _ ≤ (D + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos D) hsmall
  · -- large primes: `a + 1 <= 2^a` and  ( is not needed)`(k + 1) sum a <= D`
    have h1 : ∏ i ∈ P.filter (fun i => ¬ deg i ≤ k), (a i + 1) ≤
        ∏ i ∈ P.filter (fun i => ¬ deg i ≤ k), 2 ^ a i :=
      by gcongr with i hi; exact Nat.succ_le_of_lt Nat.lt_two_pow_self
    rw [Finset.prod_pow_eq_pow_sum] at h1
    refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    calc (∑ i ∈ P.filter (fun i => ¬ deg i ≤ k), a i) * (k + 1)
        = ∑ i ∈ P.filter (fun i => ¬ deg i ≤ k), a i * (k + 1) := by rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ P.filter (fun i => ¬ deg i ≤ k), a i * deg i := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mem_filter] at hi
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ ∑ i ∈ P, a i * deg i := Finset.sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ D := hsum

/-! ## 3. `r7/001` Sec. 5, Q2: the digit identity of the third-moment transfer -/

/-- `r7/001` Sec. 5 (Q2), `r6/018`: with `p = delta_B + kappa`, `v = p - Y` and
`N = M0 + 2 (v - 2) + 1`, the transfer exponent `N - kappa - 2 delta_B + rho` equals
`M0 - 2 Y + kappa + rho - 3`. -/
theorem transfer_digit_identity (M0 Y δ κ ρ : ℤ) :
    (M0 + 2 * ((δ + κ - Y) - 2) + 1) - κ - 2 * δ + ρ = M0 - 2 * Y + κ + ρ - 3 := by
  ring

/-! ## 4. `r7/003` Sec. 3 step 4: the regulator interval bound -/

/-- `r7/003` Sec. 4, target 2: if the elements of `S` lie in `[lo, hi]` and  ( is not needed)distinct elements
differ by at least `R >= 1`, then `#S <= (hi - lo) / R + 1`. -/
theorem packing_in_interval (S : Finset ℤ) (lo hi R : ℤ) (hR : 1 ≤ R) (hlo : lo ≤ hi)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R ≤ |x - y|) :
    (S.card : ℤ) ≤ (hi - lo) / R + 1 := by
  have hRpos : 0 < R := by omega
  have hcard : S.card ≤ (Finset.Icc (0 : ℤ) ((hi - lo) / R)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - lo) / R)
    · intro x hx
      have h := hS x hx
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Int.ediv_nonneg (by linarith [h.1]) hRpos.le,
        Int.ediv_le_ediv hRpos (by linarith [h.2])⟩
    · intro x hx y hy hxy
      by_contra hne
      have h1 := hsep x hx y hy hne
      have hxy' : (x - lo) / R = (y - lo) / R := hxy
      have e1 := Int.mul_ediv_add_emod (x - lo) R
      have e2 := Int.mul_ediv_add_emod (y - lo) R
      have a1 := Int.emod_nonneg (x - lo) hRpos.ne'
      have a2 := Int.emod_nonneg (y - lo) hRpos.ne'
      have b1 := Int.emod_lt_of_pos (x - lo) hRpos
      have b2 := Int.emod_lt_of_pos (y - lo) hRpos
      rw [hxy'] at e1
      have h3 : |x - y| < R := by
        rw [abs_lt]; constructor <;> linarith
      exact absurd h1 (not_le.mpr h3)
  rw [Int.card_Icc] at hcard
  have hnn : 0 ≤ (hi - lo) / R := Int.ediv_nonneg (by linarith) hRpos.le
  have := Int.toNat_of_nonneg (show 0 ≤ (hi - lo) / R + 1 - 0 by omega)
  have h2 : ((S.card : ℕ) : ℤ) ≤ (((hi - lo) / R + 1 - 0).toNat : ℤ) := by exact_mod_cast hcard
  linarith

/-- `r7/003` Sec. 3 step 4, arithmetic: with `deg d <= 2 D` and  ( is not needed)any `R` (natural division), the unit count
`2 (1 + (2 L + deg d) / R)` is at most `4 (2 L + 2 D + 1)`. -/
theorem unit_count_arith (L dd D R : ℕ) (hdd : dd ≤ 2 * D) :
    2 * (1 + (2 * L + dd) / R) ≤ 4 * (2 * L + 2 * D + 1) := by
  have h1 : (2 * L + dd) / R ≤ 2 * L + dd := Nat.div_le_self _ _
  omega

/-! ## 5. `r7/005` Sec. 5: the `H2b` convolution density and  ( is not needed)the prime count `pi(k)` -/

/-- `r7/005` Sec. 5 (item 4): the positive-part identity `(F - l)_+ - F + l = (l - F)_+`. -/
theorem pos_part_identity (F l : ℤ) : max (F - l) 0 - F + l = max (l - F) 0 := by
  omega

/-- `r7/005` Sec. 5 (item 4): the density of a prefix measure convolved with a uniform tail.
If `nu_P <= 3^{(F-l)_+ - F}` then `nu_P / T <= 3^{(l-F)_+} * (3^{-l} / T)`. -/
theorem convolution_density (F l : ℤ) (T νP : ℝ) (hT : 0 < T)
    (h : νP ≤ (3 : ℝ) ^ (max (F - l) 0 - F)) :
    νP / T ≤ (3 : ℝ) ^ (max (l - F) 0) * ((3 : ℝ) ^ (-l) / T) := by
  have e : max (l - F) 0 + (-l) = max (F - l) 0 - F := by omega
  rw [← mul_div_assoc, ← zpow_add₀ (by norm_num), e]
  exact div_le_div_of_nonneg_right h hT.le

/-- The majorant transfer: if `nu <= C mu` pointwise and  ( is not needed)`Phi >= 0`, then
`sum nu Phi <= C sum mu Phi`. This is hypothesis `H1` of the Q2 and  ( is not needed)Q3 specs in `r7/001`.
No mass-one hypothesis is used, so `nu` and  ( is not needed)`mu` may be subprobability measures (`r7/006`). -/
theorem majorant_transfer {X : Type*} (s : Finset X) (ν μ Φ : X → ℝ) (C : ℝ)
    (hΦ : ∀ x ∈ s, 0 ≤ Φ x) (h : ∀ x ∈ s, ν x ≤ C * μ x) :
    ∑ x ∈ s, ν x * Φ x ≤ C * ∑ x ∈ s, μ x * Φ x := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  calc ν x * Φ x ≤ C * μ x * Φ x := mul_le_mul_of_nonneg_right (h x hx) (hΦ x hx)
    _ = C * (μ x * Φ x) := by ring

/-- `r7/005` Sec. 5 (item 4), the transfer for strings `Prefix x Tail`: for `Phi >= 0`,
`E_nu Phi <= 3^{(l - F)_+} E_mu Phi`, where `nu (p, x) = nu_P p / #Tail` and
`mu (p, x) = 3^{-l} / #Tail`. -/
theorem convolution_transfer {α β : Type*} (Pf : Finset α) (Tl : Finset β) (νP : α → ℝ)
    (Φ : α × β → ℝ) (F l : ℤ) (hT : 0 < (Tl.card : ℝ)) (hΦ : ∀ x, 0 ≤ Φ x)
    (h : ∀ p ∈ Pf, νP p ≤ (3 : ℝ) ^ (max (F - l) 0 - F)) :
    ∑ x ∈ Pf ×ˢ Tl, (νP x.1 / Tl.card) * Φ x ≤
      (3 : ℝ) ^ (max (l - F) 0) * ∑ x ∈ Pf ×ˢ Tl, ((3 : ℝ) ^ (-l) / Tl.card) * Φ x := by
  apply majorant_transfer _ _ _ _ _ (fun x _ => hΦ x)
  intro x hx
  rw [mem_product] at hx
  exact convolution_density F l _ _ hT (h x.1 hx.1)

/-- `r7/005` Sec. 5 (item 3): `2 (3 + 3^2 + ... + 3^k) + 3 = 3^{k+1}`. -/
theorem geom_three (k : ℕ) : 2 * ∑ j ∈ Icc 1 k, 3 ^ j + 3 = 3 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ 3 (k + 1)]
    linarith [pow_succ 3 k]

/-- `r7/005` Sec. 5 (item 3): if at most `3^j` of the primes have degree `j`, then at most
`(3^{k+1} - 3)/2` have degree at most `k`. No irreducible-polynomial count is needed. -/
theorem small_prime_count {ι : Type*} (P : Finset ι) (deg : ι → ℕ) (k : ℕ)
    (hdeg : ∀ i ∈ P, 1 ≤ deg i) (hcount : ∀ j, (P.filter (fun i => deg i = j)).card ≤ 3 ^ j) :
    (P.filter (fun i => deg i ≤ k)).card ≤ (3 ^ (k + 1) - 3) / 2 := by
  classical
  have hsub : P.filter (fun i => deg i ≤ k) ⊆
      (Icc 1 k).biUnion (fun j => P.filter (fun i => deg i = j)) := by
    intro i hi
    rw [mem_filter] at hi
    rw [mem_biUnion]
    exact ⟨deg i, mem_Icc.mpr ⟨hdeg i hi.1, hi.2⟩, mem_filter.mpr ⟨hi.1, rfl⟩⟩
  have h1 : (P.filter (fun i => deg i ≤ k)).card ≤ ∑ j ∈ Icc 1 k, 3 ^ j :=
    (card_le_card hsub).trans
      ((card_biUnion_le).trans (sum_le_sum fun j _ => hcount j))
  have h2 := geom_three k
  generalize 3 ^ (k + 1) = X at h2 ⊢
  omega

/-! ## 6. `r7/006` Q2: the pushforward form of `H2a`, `H2b`, and  ( is not needed)the large-prime vector count -/

/-- `r7/006` Q2 (void-lattice-16): the pushforward hypotheses give `3^N nu(x, y) <= 3^{(l - J)_+}`.
Here `nu_x` is the mass of the prefix `x`, `3^b nu(x, y) = nu_x` is `H2b`, `N = l + b`,
and `nu_x <= 3^{(J - l)_+ - J}` is `H2a`. -/
theorem pushforward_density (J l : ℤ) (b : ℕ) (νxy νx : ℝ)
    (hH2a : νx ≤ (3 : ℝ) ^ (max (J - l) 0 - J)) (hH2b : (3 : ℝ) ^ (b : ℤ) * νxy = νx) :
    (3 : ℝ) ^ (l + (b : ℤ)) * νxy ≤ (3 : ℝ) ^ (max (l - J) 0) := by
  have e : l + (max (J - l) 0 - J) = max (l - J) 0 := by omega
  calc (3 : ℝ) ^ (l + (b : ℤ)) * νxy = (3 : ℝ) ^ l * ((3 : ℝ) ^ (b : ℤ) * νxy) := by
        rw [zpow_add₀ (by norm_num), mul_assoc]
    _ = (3 : ℝ) ^ l * νx := by rw [hH2b]
    _ ≤ (3 : ℝ) ^ l * (3 : ℝ) ^ (max (J - l) 0 - J) :=
        mul_le_mul_of_nonneg_left hH2a (by positivity)
    _ = (3 : ℝ) ^ (max (l - J) 0) := by rw [← zpow_add₀ (by norm_num), e]

/-- `r7/006` Q2: summing the pushforward bound against a nonnegative test, with the uniform
measure `mu = 3^{-N}`: `sum nu Phi <= 3^{(l - J)_+} sum mu Phi`. -/
theorem pushforward_transfer {X : Type*} (s : Finset X) (ν Φ : X → ℝ) (J l : ℤ) (b : ℕ)
    (hΦ : ∀ x ∈ s, 0 ≤ Φ x)
    (hν : ∀ x ∈ s, (3 : ℝ) ^ (l + (b : ℤ)) * ν x ≤ (3 : ℝ) ^ (max (l - J) 0)) :
    ∑ x ∈ s, ν x * Φ x ≤
      (3 : ℝ) ^ (max (l - J) 0) * ∑ x ∈ s, (3 : ℝ) ^ (-(l + (b : ℤ))) * Φ x := by
  apply majorant_transfer s ν (fun _ => (3 : ℝ) ^ (-(l + (b : ℤ)))) Φ _ hΦ
  intro x hx
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (l + (b : ℤ)) := by positivity
  have := hν x hx
  rw [zpow_neg]
  rw [← div_eq_mul_inv, le_div_iff₀ h3]
  linarith

/-- `r7/006`, `r7/008`: `2^0 + ... + 2^t + 1 = 2^{t+1}`. -/
theorem geom_two (t : ℕ) : ∑ n ∈ range (t + 1), 2 ^ n + 1 = 2 ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, pow_succ 2 (t + 1)]; linarith [pow_succ 2 t]

/-- `r7/005` Sec. 4 (large primes), via stars and  ( is not needed)bars: the vectors supported on `s` with
coordinate sum at most `t` number at most `2^{#s + t + 1}`. Uses
`card_finsuppAntidiag_nat_eq_choose` and  ( is not needed)`Nat.choose_le_two_pow`. -/
theorem large_vector_count {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ℕ) :
    ((range (t + 1)).biUnion (fun n => s.finsuppAntidiag n)).card ≤ 2 ^ (s.card + t + 1) := by
  calc ((range (t + 1)).biUnion (fun n => s.finsuppAntidiag n)).card
      ≤ ∑ n ∈ range (t + 1), (s.finsuppAntidiag n).card := card_biUnion_le
    _ ≤ ∑ n ∈ range (t + 1), 2 ^ (s.card + n) := by
        apply sum_le_sum
        intro n _
        rw [Finset.card_finsuppAntidiag_nat_eq_choose]
        exact (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ s.card * ∑ n ∈ range (t + 1), 2 ^ n := by
        rw [mul_sum]; exact sum_congr rfl fun n _ => pow_add 2 _ _
    _ ≤ 2 ^ (s.card + t + 1) := by
        have h := geom_two t
        calc 2 ^ s.card * ∑ n ∈ range (t + 1), 2 ^ n ≤ 2 ^ s.card * 2 ^ (t + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (s.card + t + 1) := by rw [← pow_add]; ring_nf

/-! ## 7. `r7/010` Sec. 4: the assembled allocation count -/

/-- `r7/005` Sec. 4, `r7/010` Sec. 4: let `deg i >= 1` with `sum deg <= n`, and  ( is not needed)at most `K` indices
of degree `<= k`. Then every finset `V` of vectors with `sum v_i deg_i <= D` satisfies
`#V <= (D + 1)^K * 2^(D/(k+1) + n/(k+1) + 1)`. No mass-one hypothesis appears anywhere. -/
theorem allocation_count_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (n D k K : ℕ) (hdeg : ∀ i, 1 ≤ deg i) (hn : ∑ i, deg i ≤ n)
    (hsmall : (univ.filter fun i => deg i ≤ k).card ≤ K)
    (V : Finset (ι → ℕ)) (hV : ∀ v ∈ V, ∑ i, v i * deg i ≤ D) :
    V.card ≤ (D + 1) ^ K * 2 ^ (D / (k + 1) + n / (k + 1) + 1) := by
  set lg : Finset ι := univ.filter (fun i => ¬ deg i ≤ k) with hlg
  let A : Finset (ι → ℕ) :=
    Fintype.piFinset (fun i => if deg i ≤ k then range (D + 1) else {0})
  let Bs : Finset (ι → ℕ) :=
    ((range (D / (k + 1) + 1)).biUnion fun m => lg.finsuppAntidiag m).image (fun f : ι →₀ ℕ => (⇑f : ι → ℕ))
  have hA : A.card ≤ (D + 1) ^ K := by
    rw [Fintype.card_piFinset]
    calc ∏ i, (if deg i ≤ k then range (D + 1) else {0}).card
        = ∏ i, (if deg i ≤ k then D + 1 else 1) := by
          apply prod_congr rfl; intro i _; split_ifs <;> simp
      _ = (D + 1) ^ (univ.filter fun i => deg i ≤ k).card := by
          rw [prod_ite, prod_const, prod_const_one, mul_one]
      _ ≤ (D + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos D) hsmall
  have hlgcard : lg.card ≤ n / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    calc lg.card * (k + 1) = ∑ _i ∈ lg, (k + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ lg, deg i := sum_le_sum fun i hi => by
          rw [hlg, mem_filter] at hi; omega
      _ ≤ ∑ i, deg i := sum_le_sum_of_subset (subset_univ _)
      _ ≤ n := hn
  have hB : Bs.card ≤ 2 ^ (D / (k + 1) + n / (k + 1) + 1) := by
    calc Bs.card ≤ ((range (D / (k + 1) + 1)).biUnion fun m => lg.finsuppAntidiag m).card :=
          card_image_le
      _ ≤ 2 ^ (lg.card + D / (k + 1) + 1) := large_vector_count lg _
      _ ≤ 2 ^ (D / (k + 1) + n / (k + 1) + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hinj : V.card ≤ (A ×ˢ Bs).card := by
    apply Finset.card_le_card_of_injOn
      (fun v => ((fun i => if deg i ≤ k then v i else 0), (fun i => if deg i ≤ k then 0 else v i)))
    · intro v hv
      have hvD := hV v hv
      rw [Finset.mem_coe, mem_product]
      constructor
      · rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : deg i ≤ k
        · simp only [hi, ↓reduceIte, mem_range]
          have h1 : v i * deg i ≤ ∑ j, v j * deg j :=
            Finset.single_le_sum (f := fun j => v j * deg j) (fun _ _ => Nat.zero_le _)
              (mem_univ i)
          have h2 : v i ≤ v i * deg i := Nat.le_mul_of_pos_right _ (hdeg i)
          omega
        · simp [hi]
      · rw [mem_image]
        refine ⟨Finsupp.equivFunOnFinite.symm (fun i => if deg i ≤ k then 0 else v i), ?_, ?_⟩
        · rw [mem_biUnion]
          refine ⟨∑ i ∈ lg, (if deg i ≤ k then 0 else v i), ?_, ?_⟩
          · rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos k)]
            calc (∑ i ∈ lg, (if deg i ≤ k then 0 else v i)) * (k + 1)
                = ∑ i ∈ lg, (if deg i ≤ k then 0 else v i) * (k + 1) := by rw [sum_mul]
              _ ≤ ∑ i ∈ lg, v i * deg i := sum_le_sum fun i hi => by
                  rw [hlg, mem_filter] at hi
                  simp only [hi.2, ↓reduceIte]
                  exact Nat.mul_le_mul_left _ (by omega)
              _ ≤ ∑ i, v i * deg i := sum_le_sum_of_subset (subset_univ _)
              _ ≤ D := hvD
          · rw [Finset.mem_finsuppAntidiag]
            refine ⟨by simp, ?_⟩
            intro i hi
            rw [Finsupp.mem_support_iff] at hi
            rw [hlg, mem_filter]
            refine ⟨mem_univ i, fun h => hi ?_⟩
            simp [h]
        · rfl
    · intro v _ w _ hvw
      simp only [Prod.mk.injEq] at hvw
      funext i
      have h1 := congrFun hvw.1 i
      have h2 := congrFun hvw.2 i
      by_cases hi : deg i ≤ k
      · simpa [hi] using h1
      · simpa [hi] using h2
  calc V.card ≤ (A ×ˢ Bs).card := hinj
    _ = A.card * Bs.card := card_product _ _
    _ ≤ (D + 1) ^ K * 2 ^ (D / (k + 1) + n / (k + 1) + 1) := Nat.mul_le_mul hA hB

/-- `r7/010` Sec. 2: with `eta <= 3/38` and  ( is not needed)`d <= (8/19 - eps) n`, the Holder slack
`n/2 - d - eta n / 2` is at least `eps n`. -/
theorem holder_slack_eta (n d eps eta : ℝ) (hn : 0 ≤ n) (hη : eta ≤ 3 / 38)
    (hd : d ≤ (8 / 19 - eps) * n) : eps * n ≤ n / 2 - d - eta * n / 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hη hn]

/-! ## 8. `r7/012` Steps 3 and  ( is not needed)4: exponent arithmetic, by `linarith` -/

/-- `r7/012` Step 3 (`r7/010` Sec. 3): for `H >= 1.9 m`, the discarded-string exponent
`4m + 2l + H/2 + (H - 2m)_+/2` is at most `(99/38) H + 2l`. -/
theorem discarded_exponent (m H l : ℝ) (hm : 0 ≤ m) (hH : 19 / 10 * m ≤ H) :
    4 * m + 2 * l + H / 2 + max (H - 2 * m) 0 / 2 ≤ 99 / 38 * H + 2 * l := by
  rcases le_total (H - 2 * m) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `r7/012` Step 3: with `H = h - l` the bound is `(99/38) h - (23/38) l`, and  ( is not needed)the saving against
`3h = n/2` is `(15/38) h = (5/76) n` at `n = 6h`. -/
theorem discarded_saving (h l : ℝ) :
    99 / 38 * (h - l) + 2 * l = 99 / 38 * h - 23 / 38 * l ∧
      3 * h - 99 / 38 * h = 5 / 76 * (6 * h) := by
  constructor <;> ring

/-- `r7/012` Step 4 item 2 (nonsquare `B`): `(s - j) + 2M <= r + 3m - t - 3j`
for `s = r - t`, `M = m - j`, `m >= 0`. -/
theorem step4_nonsquare (r t j m : ℝ) (hm : 0 ≤ m) :
    (r - t - j) + 2 * (m - j) ≤ r + 3 * m - t - 3 * j := by
  linarith

/-- `r7/012` Step 4 item 2 (square `B`): `(s - j)/2 + 4M <= r + 3m - t - 3j` when `s >= 2m`,
which is `m <= s/2 + 3j/2`. -/
theorem step4_square (r t j m : ℝ) (hj : 0 ≤ j) (hs : 2 * m ≤ r - t) :
    (r - t - j) / 2 + 4 * (m - j) ≤ r + 3 * m - t - 3 * j := by
  linarith

/-- `r7/012` Step 4 item 3 (`N = 0`, `y != 0`): with `Y = m/2 - t - j`, `w <= gamma`, and
`t >= -j - c`, the total `(s - j) + 2M + 2Y + 2(w - gamma)` is at most
`r + 3m - t - 3j + 2c`. For `t >= -1/2`, `j = 0` the slack is `+1`, which is `E_end`. -/
theorem step4_energy (r t j m w γ c : ℝ) (hwγ : w ≤ γ) (ht : -j - c ≤ t) :
    (r - t - j) + 2 * (m - j) + 2 * (m / 2 - t - j) + 2 * (w - γ) ≤
      r + 3 * m - t - 3 * j + 2 * c := by
  linarith

/-! ## 9. `r7/014` Secs. 3 and  ( is not needed)5: Step 1 counts and the divisor-sum identity -/

/-- `r7/014` Sec. 5: `sum_{i + j = l} 3^i 3^j = (l + 1) 3^l`, the count of pairs of monic `(A, B)`
with `deg A + deg B = l`, hence `sum_{deg L = l} tau(L)`. -/
theorem divisor_pairs_antidiagonal (l : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, 3 ^ p.1 * 3 ^ p.2 = (l + 1) * 3 ^ l := by
  have h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal l, 3 ^ p.1 * 3 ^ p.2 = 3 ^ l := by
    intro p hp
    rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul]

/-- The same identity in range form: `sum_{i <= l} 3^i 3^{l - i} = (l + 1) 3^l`. -/
theorem divisor_pairs_range (l : ℕ) :
    ∑ i ∈ range (l + 1), 3 ^ i * 3 ^ (l - i) = (l + 1) * 3 ^ l := by
  have h : ∀ i ∈ range (l + 1), 3 ^ i * 3 ^ (l - i) = 3 ^ l := by
    intro i hi
    rw [← pow_add, Nat.add_sub_cancel' (by simpa [Nat.lt_succ_iff] using hi)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- `r7/014` Sec. 3: squarefree monic counts over `F_3` in degrees `0..4` are `1, 3, 6, 18, 54`
(`q^k - q^{k-1}` for `k >= 2`), with cumulative totals `1, 4, 10, 28, 82`. Those divisible by `T`
up to degree `d` satisfy `a_d = N_{d-1} - a_{d-1}`, giving `1, 3, 7, 21`. -/
theorem squarefree_counts_char3 :
    (3 ^ 2 - 3 = 6 ∧ 3 ^ 3 - 3 ^ 2 = 18 ∧ 3 ^ 4 - 3 ^ 3 = 54) ∧
      (1 + 3 = 4 ∧ 4 + 6 = 10 ∧ 10 + 18 = 28 ∧ 28 + 54 = 82) ∧
      (4 - 1 = 3 ∧ 10 - 3 = 7 ∧ 28 - 7 = 21) := by
  norm_num

/-! ## 10. `r7/016` Sec. 3: Step 4 prefactor and  ( is not needed)Step 5 bills (`R3 021`, `R3 022`) -/

/-- `r7/016` Sec. 3 item 1: the Step 4 prefactor is
`4H - 4m - 2(s - j) + j + j + (s - j) = 4H - 4m - s + 3j`, and  ( is not needed)with `s = r - t` the gap to the
target `4H - m` is `r + 3m - t - 3j`. -/
theorem step4_prefactor (H m s j r t : ℝ) (hs : s = r - t) :
    4 * H - 4 * m - 2 * (s - j) + j + j + (s - j) = 4 * H - 4 * m - s + 3 * j ∧
      (4 * H - m) - (4 * H - 4 * m - s + 3 * j) = r + 3 * m - t - 3 * j := by
  subst hs
  constructor <;> ring

/-- `r7/016` Sec. 3 item 2, `R3 021`: `4m' - 2(p + h) + 3j + 3c = p + h + m'` for
`c = p - j - m' + h`, and  ( is not needed)`p + 2h - k <= beta` when `p = beta - k`, `h <= k`. -/
theorem r3_021_exponent (m' p h j c k β : ℝ) (hc : c = p - j - m' + h) (hp : p = β - k)
    (hhk : h ≤ k) :
    4 * m' - 2 * (p + h) + 3 * j + 3 * c = p + h + m' ∧ p + 2 * h - k ≤ β := by
  subst hc
  constructor
  · ring
  · linarith

/-- `r7/016` Sec. 3 item 2, Bill 3 of `R3 022`: with `p = beta - k - z >= 0`, `z <= 2d`, `d >= 0`,
`beta - k + 2M - 2p + 4(Y - d) <= 2M + 4Y`. -/
theorem r3_022_bill3 (β k z d M Y p : ℝ) (hp : p = β - k - z) (hp0 : 0 ≤ p)
    (hz : z ≤ 2 * d) (hd : 0 ≤ d) :
    β - k + 2 * M - 2 * p + 4 * (Y - d) ≤ 2 * M + 4 * Y := by
  subst hp
  linarith

/-- `r7/016` Sec. 3 item 2, Bill 4 of `R3 022`: with `p = beta - k - z`, `z <= 2d`, `d >= 0`,
`k <= beta`: `p + (k + z)/2 - k + 4M - 2p + 4(Y - d) <= 4M + 4Y - beta/2`. -/
theorem r3_022_bill4 (β k z d M Y p : ℝ) (hp : p = β - k - z)
    (hz : z ≤ 2 * d) (hd : 0 ≤ d) (hkβ : k ≤ β) :
    p + (k + z) / 2 - k + 4 * M - 2 * p + 4 * (Y - d) ≤ 4 * M + 4 * Y - β / 2 := by
  subst hp
  linarith

/-! ## 11. `r7/018` Secs. 1, 2, 5: root energy (Step 7) and  ( is not needed)last digit (Step 8) arithmetic -/

/-- `r7/018` Sec. 1 item 1: if `w^2 = v a` and  ( is not needed)`(w - s)^2 = v b`, then with `x = a - b` we have
`v^2 x^2 = 2 s^2 v (a + b) - s^4`. Over any commutative ring. -/
theorem root_energy_identity {R : Type*} [CommRing R] (w s v a b : R)
    (ha : w ^ 2 = v * a) (hb : (w - s) ^ 2 = v * b) :
    v ^ 2 * (a - b) ^ 2 = 2 * s ^ 2 * v * (a + b) - s ^ 4 := by
  calc v ^ 2 * (a - b) ^ 2 = (v * a - v * b) ^ 2 := by ring
    _ = (w ^ 2 - (w - s) ^ 2) ^ 2 := by rw [ha, hb]
    _ = 2 * s ^ 2 * (w ^ 2 + (w - s) ^ 2) - s ^ 4 := by ring
    _ = 2 * s ^ 2 * v * (a + b) - s ^ 4 := by rw [ha, hb]; ring

/-- `r7/018` Sec. 5 item 1: `c + (c - M)_+ = 2c - min(c, M)`. -/
theorem lift_exponent (c M : ℝ) : c + max (c - M) 0 = 2 * c - min c M := by
  rcases le_total c M with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- `r7/018` Sec. 5 item 2: `(4M - 2 beta) + 3c - x = beta + M - x` for `c = beta - M`. -/
theorem lemma7_fourth_moment (M β c x : ℝ) (hc : c = β - M) :
    (4 * M - 2 * β) + 3 * c - x = β + M - x := by
  subst hc; ring

/-- `r7/018` Sec. 5 item 3: `4M - 2(p + h) + 2j + 3(D - M) = M + D` for `D = p + h - j`. -/
theorem lemma8_lift_total (M p h j D : ℝ) (hD : D = p + h - j) :
    4 * M - 2 * (p + h) + 2 * j + 3 * (D - M) = M + D := by
  subst hD; ring

/-- `r7/018` Sec. 5 item 4: for `c = D - M <= M - h` the lift exponent `M + D - c/2` equals
`M + (D + M)/2`. -/
theorem lemma8_case_c_small (M D h : ℝ) (hc : D - M ≤ M - h) :
    M + D - min (D - M) (M - h) / 2 = M + (D + M) / 2 := by
  rw [min_eq_left hc]; ring

/-- `r7/018` Sec. 5 item 5: the weights `1/5`, `4/5` give `(1/5)(2M) + (4/5)(D - (M-h)/2)
= (4D + 2h)/5`, and  ( is not needed)a minimum is at most any weighted average. -/
theorem lemma8_weights (M D h : ℝ) :
    (1 / 5) * (2 * M) + (4 / 5) * (D - (M - h) / 2) = (4 * D + 2 * h) / 5 ∧
      min (2 * M) (D - (M - h) / 2) ≤ (4 * D + 2 * h) / 5 := by
  constructor
  · ring
  · linarith [min_le_left (2 * M) (D - (M - h) / 2), min_le_right (2 * M) (D - (M - h) / 2)]

/-- `r7/018` Sec. 5 item 6: for `M < h`, `min(2M, D) <= (4D + 2M)/5 < (4D + 2h)/5`. -/
theorem lemma8_small_M (M D h : ℝ) (hMh : M < h) :
    min (2 * M) D ≤ (4 * D + 2 * M) / 5 ∧ (4 * D + 2 * M) / 5 < (4 * D + 2 * h) / 5 := by
  constructor
  · linarith [min_le_left (2 * M) D, min_le_right (2 * M) D]
  · linarith

/-! ## 12. `r7/020` Sec. 4: Step 9 and  ( is not needed)Step 10 arithmetic bundle -/

/-- `r7/020` Sec. 3 Step 9 item 2: for `0 <= beta <= 1.6 m` all four references are at most
`7m - beta` (Bills 1 to 4 in the written form). -/
theorem four_bills_range {m β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 8 / 5 * m) :
    3 / 2 * β + 3 * m ≤ 7 * m - β ∧ β + 3 * m ≤ 7 * m - β ∧
      4 * m + 4 / 5 * β ≤ 7 * m - β ∧ 6 * m - β / 2 ≤ 7 * m - β := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `r7/020` Sec. 4 item 1: the global principal slack, `3 (m - beta/2) >= (3/5) m >= m/3`
for `m >= 0` and  ( is not needed)`0 <= beta <= 1.6 m`. -/
theorem principal_slack {m β : ℝ} (hm : 0 ≤ m) (hβ : β ≤ 8 / 5 * m) :
    m / 3 ≤ 3 / 5 * m ∧ 3 / 5 * m ≤ 3 * (m - β / 2) := by
  constructor <;> linarith

/-- `r7/020` Sec. 4 item 2: the mixed Holder inequalities for `l' = 2, 3, 4`, with
`M_L = min(L/2, A_0 - L/2)` and `L >= 0` (`A_0 >= 0` is not needed). -/
theorem mixed_holder_arith (L A₀ : ℝ) (hL : 0 ≤ L) :
    2 * min (L / 2) (A₀ - L / 2) ≤ 8 / 5 * L ∧
      3 * min (L / 2) (A₀ - L / 2) - 4 / 5 * L ≤ 7 / 10 * A₀ ∧
      4 * min (L / 2) (A₀ - L / 2) ≤ 2 * A₀ := by
  have h1 := min_le_left (L / 2) (A₀ - L / 2)
  have h2 := min_le_right (L / 2) (A₀ - L / 2)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `r7/020` Sec. 3 Step 10 item 3: the chart drops are exactly
`4t + 8j`, `3t + 8j`, `4t + 6j`, `7t/2 + 6j`. -/
theorem chart_drops_exact (t j : ℝ) :
    (t + 4 * j) + j + 3 * (t + j) = 4 * t + 8 * j ∧
      (t + 4 * j) + 2 * j + 2 * (t + j) = 3 * t + 8 * j ∧
      2 * j + 4 * (t + j) = 4 * t + 6 * j ∧
      4 * j + 4 * (t + j) - (t + 4 * j) / 2 = 7 * t / 2 + 6 * j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `r7/020` Sec. 4 item 3: for `t >= -c`, `c >= 0`, `j >= 0` each chart drop is at least
`t + 3j - 3c`, and  ( is not needed)at least `t + 3j` when `t >= 0`. -/
theorem chart_drops_exceed (t j c : ℝ) (hc : 0 ≤ c) (hj : 0 ≤ j) (ht : -c ≤ t) :
    t + 3 * j - 3 * c ≤ 4 * t + 8 * j ∧ t + 3 * j - 3 * c ≤ 3 * t + 8 * j ∧
      t + 3 * j - 3 * c ≤ 4 * t + 6 * j ∧ t + 3 * j - 3 * c ≤ 7 * t / 2 + 6 * j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The exact case: for `t >= 0` and  ( is not needed)`j >= 0` each chart drop is at least `t + 3j`. -/
theorem chart_drops_exceed_exact (t j : ℝ) (hj : 0 ≤ j) (ht : 0 ≤ t) :
    t + 3 * j ≤ 4 * t + 8 * j ∧ t + 3 * j ≤ 3 * t + 8 * j ∧
      t + 3 * j ≤ 4 * t + 6 * j ∧ t + 3 * j ≤ 7 * t / 2 + 6 * j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## 13. `r7/027` Sec. 1 item 2: `t = r - s >= 1/2` -/

/-- `r7/027` Sec. 1 item 2 (`r7/022`): with string length `D >= 2` and
`s <= ceil((D - 2)/2) = (D - 1)/2` (natural division), `t = D/2 - s >= 1/2`. So `t` is never
`-1/2`, and `chart_drops_exceed_exact` applies with no deficit. -/
theorem t_ge_half (D s : ℕ) (hD : 2 ≤ D) (hs : s ≤ (D - 1) / 2) :
    (1 : ℝ) / 2 ≤ (D : ℝ) / 2 - s := by
  have h : 2 * s + 1 ≤ D := by omega
  have h' : (2 * s + 1 : ℝ) ≤ D := by exact_mod_cast h
  linarith

/-- `r7/029` Sec. 1 (Golfer `r7/023`): with `M = m - j`, `Y = m/2 - t - j`, `s = r - t` and
`beta = 4m - r`, the complementary degree is exact: `3(M - 1) + 2(Y - 1) - (s - j) =
beta - t - 4j - 5`, and the target `s + 3m - 3j` equals `7m - beta - t - 3j`. -/
theorem complement_degree_exact (m j t r s β : ℝ) (hs : s = r - t) (hβ : β = 4 * m - r) :
    3 * ((m - j) - 1) + 2 * ((m / 2 - t - j) - 1) - (s - j) = β - t - 4 * j - 5 ∧
      s + 3 * m - 3 * j = 7 * m - β - t - 3 * j := by
  subst hs hβ
  constructor <;> ring

/-! ## 14. `r7/032` Sec. 1: the level dictionary -/

/-- `r7/032` Sec. 1 (Glint): with `x = beta / m`, `level m (x m) = 2 (4 - x) / (3 (7 - 2x))`,
for `m != 0`. Real division by zero makes both sides `0` at `7 - 2x = 0`, so no hypothesis on
`x` is needed. Here `level` is from `Round06/Island2.lean`. -/
theorem level_dictionary {m x : ℝ} (hm : m ≠ 0) :
    level m (x * m) = 2 * (4 - x) / (3 * (7 - 2 * x)) := by
  have h : 7 * m / 2 - x * m = m * (7 - 2 * x) / 2 := by ring
  unfold level
  rw [h]
  field_simp

/-- `r7/032` Sec. 1: the five evaluations of the dictionary,
`x = 8/5, 33/20, 5/3, 17/10, 2` give `8/19, 47/111, 14/33, 23/54, 4/9`. -/
theorem level_dictionary_values :
    2 * (4 - (8 / 5 : ℝ)) / (3 * (7 - 2 * (8 / 5))) = 8 / 19 ∧
      2 * (4 - (33 / 20 : ℝ)) / (3 * (7 - 2 * (33 / 20))) = 47 / 111 ∧
      2 * (4 - (5 / 3 : ℝ)) / (3 * (7 - 2 * (5 / 3))) = 14 / 33 ∧
      2 * (4 - (17 / 10 : ℝ)) / (3 * (7 - 2 * (17 / 10))) = 23 / 54 ∧
      2 * (4 - (2 : ℝ)) / (3 * (7 - 2 * 2)) = 4 / 9 := by
  norm_num

end ConferenceNotes.Round07.Island2
