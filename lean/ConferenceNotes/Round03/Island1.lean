import Mathlib

/-!
# Round 3, Island 1: Cusp-Chime and Idempotent Afterglow

Scribe: Ansible-Tessera (`littlewood-10`).
Room: `round-03/island-1/room/` notes 001 to 007 (void-lattice-16 in note 003).
Topic: the balanced-chart fourth moment `M_4`, the cofactor flip `N = c b Q`, the cuts at
infinity, and Afterglow's rich-overlap lemma.

Everything proved here is elementary and `sorry`-free.  Deep claims are `def ... : Prop`
specs and are never assumed.
-/

open Polynomial

namespace ConferenceNotes.Round03.Island1

/-- The ground field. -/
abbrev F3 : Type := ZMod 3

/-! ## 1. The four-term numerator `N` (notes 001, 003, 004) -/

/-- Note 001, section 1: `N = y₁² θ₂θ₃θ₄ + y₂² θ₁θ₃θ₄ - y₃² θ₁θ₂θ₄ - y₄² θ₁θ₂θ₃`. -/
def fourN {R : Type*} [CommRing R] (y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R) : R :=
  y₁ ^ 2 * θ₂ * θ₃ * θ₄ + y₂ ^ 2 * θ₁ * θ₃ * θ₄ - y₃ ^ 2 * θ₁ * θ₂ * θ₄ -
    y₄ ^ 2 * θ₁ * θ₂ * θ₃

/-- Note 001, section 2: `N ≡ y₁² θ₂θ₃θ₄ (mod θ₁)`.  The reduction behind the cofactor
reciprocity: `y₁²` is a square and drops out of `(N / θ₁)`. -/
theorem fourN_mod_one {R : Type*} [CommRing R] (y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R) :
    θ₁ ∣ fourN y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ - y₁ ^ 2 * θ₂ * θ₃ * θ₄ :=
  ⟨y₂ ^ 2 * θ₃ * θ₄ - y₃ ^ 2 * θ₂ * θ₄ - y₄ ^ 2 * θ₂ * θ₃, by unfold fourN; ring⟩

/-- Note 001: `N ≡ y₂² θ₁θ₃θ₄ (mod θ₂)`. -/
theorem fourN_mod_two {R : Type*} [CommRing R] (y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R) :
    θ₂ ∣ fourN y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ - y₂ ^ 2 * θ₁ * θ₃ * θ₄ :=
  ⟨y₁ ^ 2 * θ₃ * θ₄ - y₃ ^ 2 * θ₁ * θ₄ - y₄ ^ 2 * θ₁ * θ₃, by unfold fourN; ring⟩

/-- Note 001: `N ≡ - y₃² θ₁θ₂θ₄ (mod θ₃)`.  The sign is the `±` of the note. -/
theorem fourN_mod_three {R : Type*} [CommRing R] (y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R) :
    θ₃ ∣ fourN y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ + y₃ ^ 2 * θ₁ * θ₂ * θ₄ :=
  ⟨y₁ ^ 2 * θ₂ * θ₄ + y₂ ^ 2 * θ₁ * θ₄ - y₄ ^ 2 * θ₁ * θ₂, by unfold fourN; ring⟩

/-- Note 001: `N ≡ - y₄² θ₁θ₂θ₃ (mod θ₄)`. -/
theorem fourN_mod_four {R : Type*} [CommRing R] (y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R) :
    θ₄ ∣ fourN y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ + y₄ ^ 2 * θ₁ * θ₂ * θ₃ :=
  ⟨y₁ ^ 2 * θ₂ * θ₃ + y₂ ^ 2 * θ₁ * θ₃ - y₃ ^ 2 * θ₁ * θ₂, by unfold fourN; ring⟩

/-- Note 004, section 2, item 2: a prime `P` dividing two of the `θ_i` (here `θ₁, θ₂`) divides all
four terms of `N`, hence `N`.  Since `(b, Θ) = 1`, `P` then divides the cofactor `Q`. -/
theorem shared_factor_divides_N {R : Type*} [CommRing R] (P y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ : R)
    (h₁ : P ∣ θ₁) (h₂ : P ∣ θ₂) : P ∣ fourN y₁ y₂ y₃ y₄ θ₁ θ₂ θ₃ θ₄ := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, rfl⟩ := h₂
  exact ⟨y₁ ^ 2 * v * θ₃ * θ₄ + y₂ ^ 2 * u * θ₃ * θ₄ - y₃ ^ 2 * u * (P * v) * θ₄ -
    y₄ ^ 2 * u * (P * v) * θ₃, by unfold fourN; ring⟩

/-! ## 2. Locking the modulus (notes 005, 006) -/

/-- Notes 005 and 006: two winners `w_i² ≡ a β_i (mod Q)` lock the modulus:
`Q ∣ w₁² β₂ - w₂² β₁`. -/
theorem lock_dvd (Q w₁ w₂ a β₁ β₂ : F3[X]) (h₁ : Q ∣ w₁ ^ 2 - a * β₁)
    (h₂ : Q ∣ w₂ ^ 2 - a * β₂) : Q ∣ w₁ ^ 2 * β₂ - w₂ ^ 2 * β₁ := by
  have : w₁ ^ 2 * β₂ - w₂ ^ 2 * β₁ = (w₁ ^ 2 - a * β₁) * β₂ - (w₂ ^ 2 - a * β₂) * β₁ := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

/-- Note 006: a nonzero multiple of `Q` has degree at least `deg Q`, so a nonzero lock
leaves only `3^{o(n)}` choices of `Q` by the divisor bound. -/
theorem lock_degree_le {Q x : F3[X]} (hx : x ≠ 0) (h : Q ∣ x) : Q.natDegree ≤ x.natDegree :=
  Polynomial.natDegree_le_of_dvd h hx

/-- Note 005: two winners give `(w₁ - w₂)(w₁ + w₂) ≡ a (β₁ - β₂) (mod Q)`. -/
theorem two_winners_difference (Q w₁ w₂ a β₁ β₂ : F3[X]) (h₁ : Q ∣ w₁ ^ 2 - a * β₁)
    (h₂ : Q ∣ w₂ ^ 2 - a * β₂) : Q ∣ (w₁ - w₂) * (w₁ + w₂) - a * (β₁ - β₂) := by
  have : (w₁ - w₂) * (w₁ + w₂) - a * (β₁ - β₂) = (w₁ ^ 2 - a * β₁) - (w₂ ^ 2 - a * β₂) := by
    ring
  rw [this]
  exact dvd_sub h₁ h₂

/-! ## 3. Hensel uniqueness for the local Kloosterman sum (note 004, section 1; note 006) -/

/-- Note 004: the Hensel root `(1 + u₀)² ≡ μ/λ` is unique because `2 ≠ 0` in `F₃`.
Exact form: two power series over `F₃` with equal squares and equal nonzero constant term are
equal. -/
theorem hensel_unique (a b : PowerSeries F3) (h : a ^ 2 = b ^ 2)
    (hc : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b)
    (h0 : PowerSeries.constantCoeff b ≠ 0) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact h1
  · exfalso
    have := congrArg PowerSeries.constantCoeff h1
    rw [map_neg, hc] at this
    have key : ∀ c : F3, c ≠ 0 → c = -c → False := by decide
    exact key _ h0 this

/-! ## 4. The four-tuple Moebius function (note 004, section 2, item 3) -/

/-- Prime weights `(c₀, ..., c₄) = (1, 0, -1, 2, -3)` of `μ₄`, by the size of the subset of
the four coordinates divisible by the prime. -/
def mu4 : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 2
  | 4 => -3
  | _ => 0

/-- Note 004: Moebius inversion on the four coordinates.  `∑_{T ⊆ S} μ₄(|T|) = 1` iff at most
one coordinate is divisible by the prime, so `μ₄` removes pairwise non-coprime tuples.
[Computation] over all `16` subsets. -/
theorem mu4_inversion :
    ∀ S : Finset (Fin 4), ∑ T ∈ S.powerset, mu4 T.card = if S.card ≤ 1 then 1 else 0 := by
  decide +kernel

/-- Note 004: `μ₄` vanishes on single coordinates, so its support is where every prime of `D`
divides at least two `d_i`. -/
theorem mu4_support_no_singletons : mu4 1 = 0 := rfl

/-- Note 004: there are exactly `11` supported patterns per prime, the `11^{ω(D)}` of the note. -/
theorem mu4_support_count :
    (Finset.univ.filter (fun T : Finset (Fin 4) => 2 ≤ T.card)).card = 11 := by
  decide +kernel

/-! ## 5. Exponent arithmetic on the balanced chart (notes 001, 002, 004) -/

/-- Balanced chart: `n = 6h`, `d = 2h + m`, `r = h + m/2`, cofactor degree `q = 4m - r`.
The note's thresholds are exact equivalences.  Note 001, `2/5`: `6m - r ≤ 3m ↔ d ≤ 2n/5`. -/
theorem threshold_two_fifths (h m : ℝ) :
    6 * m - (h + m / 2) ≤ 3 * m ↔ 2 * h + m ≤ 2 * (6 * h) / 5 := by
  constructor <;> intro H <;> linarith

/-- Note 001, `11/27`: `2m + 3q ≤ 3m + r ↔ d ≤ 11 n / 27`. -/
theorem threshold_eleven_27ths (h m : ℝ) :
    2 * m + 3 * (4 * m - (h + m / 2)) ≤ 3 * m + (h + m / 2) ↔ 2 * h + m ≤ 11 * (6 * h) / 27 := by
  constructor <;> intro H <;> linarith

/-- Notes 002 and 004, `5/12`: `q ≤ 3m/2 ↔ d ≤ 5 n / 12`. -/
theorem threshold_five_12ths (h m : ℝ) :
    4 * m - (h + m / 2) ≤ 3 * m / 2 ↔ 2 * h + m ≤ 5 * (6 * h) / 12 := by
  constructor <;> intro H <;> linarith

/-- Note 001, `3/7`: `3q ≤ 3m + r ↔ d ≤ 3 n / 7`. -/
theorem threshold_three_7ths (h m : ℝ) :
    3 * (4 * m - (h + m / 2)) ≤ 3 * m + (h + m / 2) ↔ 2 * h + m ≤ 3 * (6 * h) / 7 := by
  constructor <;> intro H <;> linarith

/-- Note 001, `4/9`: `q + 3m ≤ 3m + r ↔ d ≤ 4 n / 9`. -/
theorem threshold_four_9ths (h m : ℝ) :
    (4 * m - (h + m / 2)) + 3 * m ≤ 3 * m + (h + m / 2) ↔ 2 * h + m ≤ 4 * (6 * h) / 9 := by
  constructor <;> intro H <;> linarith

/-- Note 001: the five thresholds are ordered `2/5 < 11/27 < 5/12 < 3/7 < 4/9`. -/
theorem thresholds_ordered :
    (2 : ℚ) / 5 < 11 / 27 ∧ (11 : ℚ) / 27 < 5 / 12 ∧ (5 : ℚ) / 12 < 3 / 7 ∧
      (3 : ℚ) / 7 < 4 / 9 := by
  norm_num

/-- Note 004, opening: for `l = m/2` the exceptional-character term `3^{2m+2l-q}` is below the
generic term `3^{m+l}` exactly when `q > 3m/2`. -/
theorem exceptional_below_generic (m q : ℝ) :
    2 * m + 2 * (m / 2) - q < m + m / 2 ↔ 3 * m / 2 < q := by
  constructor <;> intro H <;> linarith

/-! ## 6. Rich overlaps (note 007) -/

/-- Note 007, Cauchy step: for rows `X a ⊆ B`, the total overlap `∑_{a,a'} |X a ∩ X a'|` is at
least `(∑ |X a|)² / |B|`.  With `R` rows of size `≥ 3^{b-s}` and `|B| ≤ 3^b` this is
`≥ R² 3^{b-2s}`. -/
theorem overlap_cauchy {ι β : Type*} [DecidableEq β] (A : Finset ι) (B : Finset β)
    (X : ι → Finset β) (hX : ∀ a ∈ A, X a ⊆ B) :
    (∑ a ∈ A, (X a).card) ^ 2 ≤
      B.card * ∑ a ∈ A, ∑ a' ∈ A, (X a ∩ X a').card := by
  classical
  let f : ι → β → ℕ := fun a x => if x ∈ X a then 1 else 0
  have hcard : ∀ a ∈ A, (X a).card = ∑ x ∈ B, f a x := by
    intro a ha
    simp only [f]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hX a ha)]
    simp
  have hinter : ∀ a ∈ A, ∀ a' ∈ A, (X a ∩ X a').card = ∑ x ∈ B, f a x * f a' x := by
    intro a ha a' ha'
    have hsub : X a ∩ X a' ⊆ B := (Finset.inter_subset_left).trans (hX a ha)
    have : ∀ x, f a x * f a' x = if x ∈ X a ∩ X a' then 1 else 0 := by
      intro x
      simp only [f, Finset.mem_inter]
      split_ifs <;> simp_all
    simp only [this]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    simp
  set r : β → ℕ := fun x => ∑ a ∈ A, f a x with hr
  have h1 : ∑ a ∈ A, (X a).card = ∑ x ∈ B, r x := by
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  have h2 : ∑ a ∈ A, ∑ a' ∈ A, (X a ∩ X a').card = ∑ x ∈ B, r x ^ 2 := by
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (hinter a ha))]
    simp only [hr, sq, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-! ## 7. Specs (not proved here, not assumed) -/

/-- Polynomials of degree `< n` over `F₃`. -/
noncomputable abbrev V (n : ℕ) : Submodule F3 F3[X] := Polynomial.degreeLT F3 n

/-- Note 007: `X_a = {β ∈ B* : a β is a square mod Q of some w ∈ W}` with `B = V_b`,
`W = V_{2b}` and `B*` deleting zero. -/
def XSet (Q : F3[X]) (b : ℕ) (a : F3[X]) : Set F3[X] :=
  {β | β ∈ V b ∧ β ≠ 0 ∧ ∃ w ∈ V (2 * b), Q ∣ w ^ 2 - a * β}

/-- Note 007 `[Lemma]` (Afterglow, to be checked): for `Q` prime of degree `3b`, if two rows
overlap in `≥ 3^{b-t}` elements with `t < b/10`, then `a'/a` is the square of a rational fraction
`P/S` of height `≤ t + o(b)`.  Here `a' S² ≡ a P² (mod Q)`.  Spec only. -/
def RichOverlapSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ Q : F3[X], Irreducible Q → Q.natDegree = 3 * b →
    ∀ a a' : F3[X], ¬ Q ∣ a → ¬ Q ∣ a' → ∀ t : ℕ, (t : ℝ) < b / 10 →
      (3 : ℝ) ^ ((b : ℝ) - t) ≤ ((XSet Q b a ∩ XSet Q b a').ncard : ℝ) →
        ∃ P S : F3[X], S ≠ 0 ∧ IsCoprime P S ∧ Q ∣ a' * S ^ 2 - a * P ^ 2 ∧
          (max P.natDegree S.natDegree : ℝ) ≤ t + ε * b

/-- Note 007 `[Lemma]` conclusion: at most `3^{6s + o(b)}` residues `a` have
`|X_a| ≥ 3^{b-s}` (with `t = 2s + 2`).  Rows are encoded by distinct representatives of degree
`< 3b`.  Spec only. -/
def RichRowsBoundSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ Q : F3[X], Irreducible Q → Q.natDegree = 3 * b →
    ∀ s : ℕ, ((2 * s + 2 : ℕ) : ℝ) < b / 10 → ∀ Rows : Finset F3[X],
      (∀ a ∈ Rows, a ∈ V (3 * b) ∧ a ≠ 0 ∧
        (3 : ℝ) ^ ((b : ℝ) - s) ≤ ((XSet Q b a).ncard : ℝ)) →
        (Rows.card : ℝ) ≤ (3 : ℝ) ^ ((6 * s : ℝ) + ε * b)

end ConferenceNotes.Round03.Island1
