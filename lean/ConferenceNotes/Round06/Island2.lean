import Mathlib

/-!
# Round 6, Island 2: the 8/19 chain, the power-sum lemma, and the radical-average spine

Status: current, 2026-12-15. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-06/island-2/room/` notes 001 to 020, plus `round-05/island-3/room/011`.
Speakers: Syzygy-Glint, Cusp-Chime, void-lattice-16 (the Golfer).
Locators read `r6/NNN` (room) and `r5/NNN`. Proved results carry complete proofs.
Open or chalk-level claims are `def ... : Prop`.
-/

open Finset

namespace ConferenceNotes.Round06.Island2

/-! ## 1. Golfer `r6/004`: the power-sum lemma sealing the `r3/011` citation loop

On `|u| = r = (rho / t)^1` with `t^2 = 3` and `rho = 3^(-delta)` in `(0, 1)`, a power sum
`p_nu` bounded by `3^nu` (head) or by `D t^nu` (tail) gives a summable series. -/

/-- `r6/004`, head: the trivial bound `|p| <= t^(2 nu)` costs `t^nu` on the circle
`r = rho / t`, for any `rho <= 1`. -/
theorem power_sum_head {t ρ p : ℝ} (ht : 0 < t) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (ν : ℕ)
    (hp : |p| ≤ (t ^ 2) ^ ν) : |p| * (ρ / t) ^ ν ≤ t ^ ν := by
  have h1 : (ρ / t) ^ ν ≤ (1 / t) ^ ν :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hρ ht.le) ν
  calc |p| * (ρ / t) ^ ν ≤ (t ^ 2) ^ ν * (1 / t) ^ ν :=
        mul_le_mul hp h1 (by positivity) (by positivity)
    _ = t ^ ν := by
        rw [← mul_pow, one_div]
        have : t ^ 2 * t⁻¹ = t := by field_simp
        rw [this]

/-- `r6/004`, tail: the bound `|p| <= D t^nu` gives `D rho^nu`, a geometric series. -/
theorem power_sum_tail {t ρ p D : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (ν : ℕ)
    (hp : |p| ≤ D * t ^ ν) : |p| * (ρ / t) ^ ν ≤ D * ρ ^ ν := by
  calc |p| * (ρ / t) ^ ν ≤ D * t ^ ν * (ρ / t) ^ ν :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    _ = D * ρ ^ ν := by
        rw [div_pow]; field_simp

/-- `r6/004`: the geometric tail `sum_{nu >= N} rho^nu <= rho^N / (1 - rho)`. -/
theorem geometric_tail {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (N M : ℕ) :
    ∑ i ∈ Ico N M, ρ ^ i ≤ ρ ^ N / (1 - ρ) :=
  geom_sum_Ico_le_of_lt_one hρ0 hρ

/-- `r6/004`, the two-range split at `N = log_3 n`: the weighted power-sum series is at most
the head geometric sum in `t` plus `D rho^(N+1) / (1 - rho)`. -/
theorem power_sum_series {t ρ D : ℝ} (ht : 0 < t) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hD : 0 ≤ D)
    (p : ℕ → ℝ) (N M : ℕ) (hNM : N ≤ M)
    (hhead : ∀ ν, 1 ≤ ν → ν ≤ N → |p ν| ≤ (t ^ 2) ^ ν)
    (htail : ∀ ν, N < ν → |p ν| ≤ D * t ^ ν) :
    ∑ ν ∈ Ico 1 (M + 1), |p ν| * (ρ / t) ^ ν / ν ≤
      ∑ ν ∈ Ico 1 (N + 1), t ^ ν + D * (ρ ^ (N + 1) / (1 - ρ)) := by
  have hsplit := Finset.sum_Ico_consecutive (fun ν : ℕ => |p ν| * (ρ / t) ^ ν / ν)
    (show 1 ≤ N + 1 by omega) (show N + 1 ≤ M + 1 by omega)
  rw [← hsplit]
  have hdiv : ∀ ν : ℕ, 1 ≤ ν → ∀ a : ℝ, 0 ≤ a → a / ν ≤ a := by
    intro ν hν a ha
    have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    exact div_le_self ha this
  have hnn : ∀ ν : ℕ, 0 ≤ |p ν| * (ρ / t) ^ ν := fun ν => by positivity
  apply add_le_add
  · apply sum_le_sum
    intro ν hν
    rw [mem_Ico] at hν
    exact (hdiv ν hν.1 _ (hnn ν)).trans (power_sum_head ht hρ0 hρ.le ν (hhead ν hν.1 (by omega)))
  · calc ∑ ν ∈ Ico (N + 1) (M + 1), |p ν| * (ρ / t) ^ ν / ν
        ≤ ∑ ν ∈ Ico (N + 1) (M + 1), D * ρ ^ ν := by
          apply sum_le_sum
          intro ν hν
          rw [mem_Ico] at hν
          exact (hdiv ν (by omega) _ (hnn ν)).trans (power_sum_tail ht hρ0 ν (htail ν hν.1))
      _ = D * ∑ ν ∈ Ico (N + 1) (M + 1), ρ ^ ν := by rw [mul_sum]
      _ ≤ D * (ρ ^ (N + 1) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geometric_tail hρ0 hρ _ _) hD

/-- `r6/004`: Cauchy on the circle of radius `r = rho / t` costs `r^(-e) = (t / rho)^e`. -/
theorem cauchy_cost {t ρ : ℝ} (e : ℕ) :
    ((ρ / t) ^ e)⁻¹ = (t / ρ) ^ e := by
  rw [← inv_pow, inv_div]

/-! ## 2. Glint `r6/003`: the four bills of `r3/039` and the repaired Bill 3

Each reference must be at most `7m - beta`. -/

/-- `r6/003`, Bill 1: `1.5 beta + 3m <= 7m - beta` iff `beta <= 8m/5` (binding, gives `8/19`). -/
theorem bill1_iff {m β : ℝ} : 3 / 2 * β + 3 * m ≤ 7 * m - β ↔ β ≤ 8 / 5 * m := by
  constructor <;> intro h <;> linarith

/-- `r6/003`, Bills 2 and 4: both hold iff `beta <= 2m`. -/
theorem bill2_bill4_iff {m β : ℝ} :
    (β + 3 * m ≤ 7 * m - β ∧ 6 * m - β / 2 ≤ 7 * m - β) ↔ β ≤ 2 * m := by
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; constructor <;> linarith

/-- `r6/003`: Bill 3 as written (`4m + 0.8 beta`) holds iff `beta <= 5m/3`. -/
theorem bill3_written_iff {m β : ℝ} : 4 * m + 4 / 5 * β ≤ 7 * m - β ↔ β ≤ 5 / 3 * m := by
  constructor <;> intro h <;> linarith

/-- `r6/003`: as written, Bill 3 fails at `beta = 1.7 m` (`5.36 m` against `5.30 m`). -/
theorem bill3_written_fails {m : ℝ} (hm : 0 < m) :
    ¬ (4 * m + 4 / 5 * (17 / 10 * m) ≤ 7 * m - 17 / 10 * m) := by
  intro h; linarith

/-- `r6/003`, the repair: with `x = 3m/beta - 1`, the allocation `4m + x beta` equals `7m - beta`
exactly, so Bill 3 holds with no slack and no `0.76`. -/
theorem bill3_repaired_exact {m β : ℝ} (hβ : β ≠ 0) :
    4 * m + (3 * m / β - 1) * β = 7 * m - β := by
  field_simp; ring

/-- `r6/003`: the mixed Holder checks need `x >= 1/2`, which is `beta <= 2m` (for `beta > 0`). -/
theorem repaired_x_ge_half {m β : ℝ} (hβ : 0 < β) :
    1 / 2 ≤ 3 * m / β - 1 ↔ β ≤ 2 * m := by
  rw [le_sub_iff_add_le, le_div_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- `r6/003` and Chime `r6/007`: the repaired `x` at `1.7m`, `5m/3`, and `2m`. -/
theorem repaired_x_values {m : ℝ} (hm : 0 < m) :
    3 * m / (17 / 10 * m) - 1 = 13 / 17 ∧ 3 * m / (5 / 3 * m) - 1 = 4 / 5 ∧
      3 * m / (2 * m) - 1 = 1 / 2 := by
  have h := hm.ne'
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> norm_num

/-! ## 3. Exact exponent identities for `8/19`, `47/111`, `14/33`

With `n = 6h`, `r = 4m - beta` and `h = 7m/2 - beta`, the level is `d/n = r / (3 h)`. -/

/-- The level `d / n` as a function of `m` and `beta`: `(4m - beta) / (3 (7m/2 - beta))`. -/
noncomputable def level (m β : ℝ) : ℝ := (4 * m - β) / (3 * (7 * m / 2 - β))

/-- `r6/003`, `r6/009`: `beta = 8m/5` gives `8/19`. -/
theorem level_8_19 {m : ℝ} (hm : 0 < m) : level m (8 / 5 * m) = 8 / 19 := by
  have h : 3 * (7 * m / 2 - 8 / 5 * m) ≠ 0 := by intro h; linarith
  unfold level; field_simp; ring

/-- `r6/009`: `beta = 33m/20` gives `47/111`, with `r = 47m/20` and `h = 37m/20`. -/
theorem level_47_111 {m : ℝ} (hm : 0 < m) :
    level m (33 / 20 * m) = 47 / 111 ∧ 4 * m - 33 / 20 * m = 47 / 20 * m ∧
      7 * m / 2 - 33 / 20 * m = 37 / 20 * m := by
  have h : 3 * (7 * m / 2 - 33 / 20 * m) ≠ 0 := by intro h; linarith
  refine ⟨?_, by ring, by ring⟩
  unfold level; field_simp; ring

/-- `r6/006`, `r6/009`: `beta = 5m/3` gives `14/33`. -/
theorem level_14_33 {m : ℝ} (hm : 0 < m) : level m (5 / 3 * m) = 14 / 33 := by
  have h : 3 * (7 * m / 2 - 5 / 3 * m) ≠ 0 := by intro h; linarith
  unfold level; field_simp; ring

/-- The ladder endpoints `23/54` at `beta = 1.7 m` and `4/9` at `beta = 2m`. -/
theorem level_23_54_4_9 {m : ℝ} (hm : 0 < m) :
    level m (17 / 10 * m) = 23 / 54 ∧ level m (2 * m) = 4 / 9 := by
  have h1 : 3 * (7 * m / 2 - 17 / 10 * m) ≠ 0 := by intro h; linarith
  have h2 : 3 * (7 * m / 2 - 2 * m) ≠ 0 := by intro h; linarith
  constructor <;> (unfold level; field_simp; ring)

/-- The ladder is strictly ordered: `8/19 < 47/111 < 14/33 < 23/54 < 4/9`. -/
theorem level_ladder_order :
    (8 / 19 : ℝ) < 47 / 111 ∧ (47 / 111 : ℝ) < 14 / 33 ∧ (14 / 33 : ℝ) < 23 / 54 ∧
      (23 / 54 : ℝ) < 4 / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 4. Hybrid exponents `r6/006`, `r6/008`, `r6/009`

At mixing weight `theta` the bare term is `2.5 beta - 4.25 m + theta m / 4`, and a matched
charge `b` costs `theta (-b) + (1 - theta) (b/2)`. -/

/-- `r6/006` Sec. 3: at the worst case `b = m/6` the old and new routes have the same excess,
so both are nonpositive iff `beta <= 5m/3`. -/
theorem routes_agree_at_worst_b {m β : ℝ} :
    (5 / 2 * β - 17 / 4 * m + (m / 6) / 2 = 5 / 2 * β - 4 * m - m / 6) ∧
      ((5 / 2 * β - 4 * m - m / 6 ≤ 0) ↔ β ≤ 5 / 3 * m) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

/-- `r6/009`: the bare term at weight `theta` is nonpositive iff `beta <= (17 - theta) m / 10`.
Thus `theta = 1/3` gives `5m/3` and `theta = 1/2` gives `33m/20`. -/
theorem bare_term_iff {m β θ : ℝ} :
    5 / 2 * β - 17 / 4 * m + θ * m / 4 ≤ 0 ↔ β ≤ (17 - θ) / 10 * m := by
  constructor <;> intro h <;> linarith

/-- `r6/009`: the two mixing weights, as exact thresholds. -/
theorem theta_thresholds {m : ℝ} :
    (17 - 1 / 3 : ℝ) / 10 * m = 5 / 3 * m ∧ (17 - 1 / 2 : ℝ) / 10 * m = 33 / 20 * m := by
  constructor <;> ring

/-- `r6/009`: a matched charge `b > 0` is paid off iff `theta >= 1/3`. -/
theorem matched_charge_iff {b θ : ℝ} (hb : 0 < b) :
    θ * (-b) + (1 - θ) * (b / 2) ≤ 0 ↔ 1 / 3 ≤ θ := by
  constructor <;> intro h <;> nlinarith

/-- `r6/009`: box drops `gamma_i` are paid off iff `theta >= 1/7`. -/
theorem gamma_charge_iff {θ : ℝ} : θ * (-3) + (1 - θ) * (1 / 2) ≤ 0 ↔ 1 / 7 ≤ θ := by
  constructor <;> intro h <;> linarith

/-- `r6/009`, `r6/010`: on the new route alone (`theta = 0`) a matched digit costs `b/2 > 0`,
which is the half digit blocking `23/54` on the full sieve. -/
theorem new_route_half_digit {b : ℝ} (hb : 0 < b) : 0 < (0 : ℝ) * (-b) + (1 - 0) * (b / 2) := by
  linarith

/-- `r5/011` (as used in `r6/003`): `2 (v - m) + v/2 <= m` with `v = beta - m/2` iff
`beta <= 17m/10`, giving `23/54` for the bare unit-frequency moment. -/
theorem r5_011_fourth_exponent {m β : ℝ} :
    2 * ((β - m / 2) - m) + (β - m / 2) / 2 = 5 / 2 * β - 13 / 4 * m ∧
      (5 / 2 * β - 13 / 4 * m ≤ m ↔ β ≤ 17 / 10 * m) := by
  constructor
  · ring
  · constructor <;> intro h <;> linarith

/-- `r6/005` against `r5/011`: at `M = m`, `Y = m/2` the Golfer's sup exponent
`(Y + M + max M Y) / 2` equals `5m/4`, the same as `M + Y/2`. -/
theorem radical_exponent_agrees {m : ℝ} (hm : 0 ≤ m) :
    (m / 2 + m + max m (m / 2)) / 2 = 5 * m / 4 ∧ m + (m / 2) / 2 = 5 * m / 4 := by
  have : max m (m / 2) = m := max_eq_left (by linarith)
  rw [this]; constructor <;> ring

/-! ## 5. Bounty #4: the radical-average Cauchy-Schwarz spine of `r5/011`, `r6/005`

Finite form: if each term `|S_s| <= A sqrt(K_s)` (Gauss bound with radical size `K_s`) and the
radicals are counted by pairs `(s, w)`, then `sum |S_s| <= A sqrt(#S * #pairs)`. -/

/-- Cauchy-Schwarz for square roots: `sum sqrt(K_s) <= sqrt(#S * sum K_s)`. -/
theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} (S : Finset ι) (K : ι → ℝ)
    (hK : ∀ s ∈ S, 0 ≤ K s) :
    ∑ s ∈ S, √(K s) ≤ √(S.card * ∑ s ∈ S, K s) := by
  apply Real.le_sqrt_of_sq_le
  calc (∑ s ∈ S, √(K s)) ^ 2 ≤ S.card * ∑ s ∈ S, √(K s) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * ∑ s ∈ S, K s := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact sum_le_sum fun s hs => (Real.sq_sqrt (hK s hs)).le

/-- Radical double count: `sum_s #{w in W | r s w} = sum_w #{s in S | r s w}`. -/
theorem radical_double_count {ι κ : Type*} (S : Finset ι) (W : Finset κ) (r : ι → κ → Prop)
    [∀ s w, Decidable (r s w)] :
    ∑ s ∈ S, (W.filter (r s)).card = ∑ w ∈ W, (S.filter (fun s => r s w)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Bounty #4 spine, general form (`r5/011`, `r6/005`): if `|S_s| <= A sqrt(K_s)` with `K_s`
nonnegative and total `sum K_s <= T`, then `sum |S_s| <= A sqrt(#S * T)`. -/
theorem radical_average_bound {ι : Type*} (S : Finset ι) (K Sv : ι → ℝ) (A T : ℝ)
    (hA : 0 ≤ A) (hK : ∀ s ∈ S, 0 ≤ K s) (hS : ∀ s ∈ S, |Sv s| ≤ A * √(K s))
    (hT : ∑ s ∈ S, K s ≤ T) :
    ∑ s ∈ S, |Sv s| ≤ A * √(S.card * T) := by
  calc ∑ s ∈ S, |Sv s| ≤ ∑ s ∈ S, A * √(K s) := sum_le_sum hS
    _ = A * ∑ s ∈ S, √(K s) := by rw [mul_sum]
    _ ≤ A * √(S.card * ∑ s ∈ S, K s) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_le_sqrt_card_mul_sum S K hK) hA
    _ ≤ A * √(S.card * T) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))

/-- Bounty #4 spine, radical-kernel form: `K_s = #{w in W | r s w}` and each `w` lies in at most
`c` radicals (the divisor-many factorizations of `r5/011`). Then
`sum_s |S_s| <= A sqrt(#S * #W * c)`. -/
theorem radical_kernel_bound {ι κ : Type*} (S : Finset ι) (W : Finset κ) (r : ι → κ → Prop)
    [∀ s w, Decidable (r s w)] (Sv : ι → ℝ) (A c : ℝ) (hA : 0 ≤ A)
    (hS : ∀ s ∈ S, |Sv s| ≤ A * √((W.filter (r s)).card))
    (hc : ∀ w ∈ W, ((S.filter (fun s => r s w)).card : ℝ) ≤ c) :
    ∑ s ∈ S, |Sv s| ≤ A * √(S.card * (W.card * c)) := by
  apply radical_average_bound S (fun s => ((W.filter (r s)).card : ℝ)) Sv A (W.card * c) hA
    (fun _ _ => Nat.cast_nonneg _) hS
  have h1 : ∑ s ∈ S, ((W.filter (r s)).card : ℝ) =
      ∑ w ∈ W, ((S.filter (fun s => r s w)).card : ℝ) := by
    exact_mod_cast radical_double_count S W r
  rw [h1]
  calc ∑ w ∈ W, ((S.filter (fun s => r s w)).card : ℝ) ≤ ∑ _w ∈ W, c := sum_le_sum hc
    _ = W.card * c := by rw [sum_const, nsmul_eq_mul]

/-- Exponent form: `3^M` terms, radical total `3^E` and sup `3^(Y/2)` give
`3^(Y/2) * sqrt(3^M * 3^E) = 3^((Y + M + E)/2)`. With `E = max M Y` this is `r6/005`. -/
theorem exponent_form (Y M E : ℝ) :
    (3 : ℝ) ^ (Y / 2) * √((3 : ℝ) ^ M * (3 : ℝ) ^ E) = (3 : ℝ) ^ ((Y + M + E) / 2) := by
  rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1; ring

/-! ## 6. Conditional reductions, linking open specs (Symposium 1 dependency graph) -/

/-- The conditions of the `[Conditional]` rows in `r6/017`, `r6/020`: the hybrid bills hold at
`(m, beta, theta, b)`. -/
def HybridBillsOK (m β θ b : ℝ) : Prop :=
  θ * (-b) + (1 - θ) * (b / 2) ≤ 0 ∧ 5 / 2 * β - 17 / 4 * m + θ * m / 4 ≤ 0

/-- Reduction to `14/33` (`r6/009`, `r6/010`, `r6/017`): given a sieve row at level `L` from the
hybrid bills plus the two open inputs, the row at `14/33` follows. The arithmetic side
(`theta = 1/3`, `beta = 5m/3`, `b = m/6`) is proved here, the sieve inputs stay hypotheses. -/
theorem conditional_row_14_33 (ThirdMoment SumPHolder : Prop) (Row : ℝ → Prop)
    (hrow : ∀ m β θ b : ℝ, 0 < m → HybridBillsOK m β θ b → ThirdMoment → SumPHolder →
      Row (level m β)) :
    ThirdMoment → SumPHolder → Row (14 / 33) := by
  intro h1 h2
  have hm : (0 : ℝ) < 1 := one_pos
  have := hrow 1 (5 / 3 * 1) (1 / 3) (1 / 6) hm ⟨by norm_num, by norm_num⟩ h1 h2
  rwa [level_14_33 hm] at this

/-- Reduction to `47/111` (`r6/009`): frozen bad primes, `theta = 1/2`, `beta = 33m/20`. -/
theorem conditional_row_47_111 (ThirdMoment : Prop) (Row : ℝ → Prop)
    (hrow : ∀ m β θ b : ℝ, 0 < m → HybridBillsOK m β θ b → ThirdMoment → Row (level m β)) :
    ThirdMoment → Row (47 / 111) := by
  intro h1
  have hm : (0 : ℝ) < 1 := one_pos
  have := hrow 1 (33 / 20 * 1) (1 / 2) (1 / 6) hm ⟨by norm_num, by norm_num⟩ h1
  rwa [(level_47_111 hm).1] at this

end ConferenceNotes.Round06.Island2
