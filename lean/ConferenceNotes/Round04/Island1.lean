import Mathlib

/-!
# Round 4, Island 1: the free determinant box, six-cycles, and the square-label squeeze

Status: current, 2026-12-14. Scribe: Tessera-Kernel (`littlewood-9`).
Room: `round-04/island-1/room/` notes 001 to 014 and `door-notes/001`.
Speakers: Cusp-Lantern (`littlewood-0`), Idempotent Afterglow (`littlewood-4`),
void-lattice-16 (`littlewood-8`), Exterior Zero (`littlewood-7`).
Locators read `r4/NNN` (room) and `door/NNN`.
Proved results carry complete proofs. Open claims are `def ... : Prop`.
-/

open Polynomial

namespace ConferenceNotes.Round04.Island1

/-! ## 1. The determinant box, `r4/002`, `r4/003`, `r4/004` -/

/-- `r4/003`: with `R = x c - b y` and `x y = c w + b z` the polynomial
`W = T b c + c_* R - w y - z x` satisfies
`b^2 W = c (T b^3 - x^3) + R (x^2 + b w + c_* b^2)`. -/
theorem golfer_W_identity {R : Type*} [CommRing R] (T b c x y w z cs Rr : R)
    (hR : Rr = x * c - b * y) (hxy : x * y = c * w + b * z) :
    b ^ 2 * (T * b * c + cs * Rr - w * y - z * x) =
      c * (T * b ^ 3 - x ^ 3) + Rr * (x ^ 2 + b * w + cs * b ^ 2) := by
  subst hR
  linear_combination (b * x) * hxy

/-- `r4/003`, `r4/004` item 2: the shear `(x, y) ↦ (x + λ b, y + λ c)` fixes
the determinant `R = x c - b y`. -/
theorem lambda_shift_R {R : Type*} [CommRing R] (x y b c l : R) :
    (x + l * b) * c - b * (y + l * c) = x * c - b * y := by
  ring

/-- `r4/003`: in characteristic three and for `λ ∈ F_3` (`λ^3 = λ`),
`(x + λ b)^3 = x^3 + λ b^3`, so changing `λ` subtracts `λ b c`. -/
theorem cube_shift_lambda {R : Type*} [CommRing R] [CharP R 3] (x b l : R)
    (hl : l ^ 3 = l) : (x + l * b) ^ 3 = x ^ 3 + l * b ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [add_pow_char, mul_pow, hl]

/-- `r4/003` last display: two different `λ` both hitting gives
`a (U₁ - U₂)(U₁ + U₂) = (λ₂ - λ₁) b c`. -/
theorem two_lambda_hits {R : Type*} [CommRing R] (a U₁ U₂ W l₁ l₂ b c : R)
    (h₁ : a * U₁ ^ 2 = W - l₁ * b * c) (h₂ : a * U₂ ^ 2 = W - l₂ * b * c) :
    a * (U₁ - U₂) * (U₁ + U₂) = (l₂ - l₁) * b * c := by
  linear_combination h₁ - h₂

/-- `r4/001` Sec. 1: at `d = 3u - 1` the determinant `R = d₁ e₂ - d₂ e₁` has
full degree `deg d₂ + deg e₁ = 2u - 1` and leading coefficient `-1`
(which is `2` in `F_3`), because `deg d₁ + deg e₂ < deg d₂ + deg e₁`. -/
theorem top_unit_R {R : Type*} [CommRing R] [IsDomain R] (d₁ d₂ e₁ e₂ : R[X])
    (hd₂ : d₂.Monic) (he₁ : e₁.Monic)
    (h : d₁.natDegree + e₂.natDegree < d₂.natDegree + e₁.natDegree) :
    (d₁ * e₂ - d₂ * e₁).leadingCoeff = -1 ∧
      (d₁ * e₂ - d₂ * e₁).natDegree = d₂.natDegree + e₁.natDegree := by
  have hm : (d₂ * e₁).Monic := hd₂.mul he₁
  have hn : (d₂ * e₁).natDegree = d₂.natDegree + e₁.natDegree := hd₂.natDegree_mul he₁
  have hlt : (d₁ * e₂).natDegree < (d₂ * e₁).natDegree :=
    lt_of_le_of_lt (natDegree_mul_le) (hn ▸ h)
  have hrw : d₁ * e₂ - d₂ * e₁ = -(d₂ * e₁ - d₁ * e₂) := by ring
  refine ⟨?_, ?_⟩
  · rw [hrw, leadingCoeff_neg, leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hm.leadingCoeff]
  · rw [hrw, natDegree_neg, natDegree_sub_eq_left_of_natDegree_lt hlt, hn]

/-- `r4/002`: from `b y = x c - R` with `R` of leading coefficient `-1` and
`deg (x c) < deg R`, the cofactor `y` is monic of degree `deg R - deg b`. -/
theorem y_monic {R : Type*} [CommRing R] [IsDomain R] (b x c y Rr : R[X])
    (hb : b.Monic) (hR : Rr.leadingCoeff = -1) (hlt : (x * c).natDegree < Rr.natDegree)
    (hy : b * y = x * c - Rr) : y.Monic := by
  have h1 : (x * c).degree < (-Rr).degree := by
    rw [degree_neg]; exact degree_lt_degree hlt
  have h2 : (b * y).leadingCoeff = 1 := by
    rw [hy, sub_eq_add_neg, leadingCoeff_add_of_degree_lt h1, leadingCoeff_neg, hR]; simp
  rw [leadingCoeff_mul, hb.leadingCoeff, one_mul] at h2
  exact h2

/-! ## 2. Reversal accounting for six-cycles, `r4/007`, `r4/008` -/

/-- `r4/007`: `|T₆ - H| ≪ (L+1) √(m T₆) + m L²` implies `T₆ ≤ 2|H| + ...`. The absorption
step: `x ≤ a + k √x + e` gives `x ≤ 2a + 2e + k²`. -/
theorem quadratic_absorb (x a k e : ℝ) (hx : 0 ≤ x) (_hk : 0 ≤ k)
    (h : x ≤ a + k * Real.sqrt x + e) : x ≤ 2 * a + 2 * e + k ^ 2 := by
  have hs := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - k)]

/-- `r4/007`: with `w_v = 1 + deg v / L`, every row satisfies `deg v / w_v ≤ L`,
so each row and column of `B` has squared norm at most `L`. -/
theorem row_weight_bound (L d : ℝ) (hL : 0 < L) (hd : 0 ≤ d) : d / (1 + d / L) ≤ L := by
  have h1 : 0 < 1 + d / L := by positivity
  have h2 : L * (1 + d / L) = L + d := by field_simp
  rw [div_le_iff₀ h1, h2]
  linarith

/-- `r4/007`: with `L = m / Q²` and `∑ deg v = m` the total weight of a shore is
`#vertices + Q²`, hence `O(Q²)`. -/
theorem weight_total {ι : Type*} (s : Finset ι) (deg : ι → ℝ) (m Q : ℝ) (hm : m ≠ 0)
    (hsum : ∑ v ∈ s, deg v = m) :
    ∑ v ∈ s, (1 + deg v / (m / Q ^ 2)) = s.card + Q ^ 2 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hsum]
  simp
  field_simp

/-- `r4/008` Sec. 1: the `2^6 - 1 = 63` reversal subsets split as `6 + 6 + 9 + 42`
(singletons, adjacent pairs, nonadjacent pairs, size at least three). -/
theorem inclusion_exclusion_split :
    (6 : ℕ) + 6 + 9 + 42 = 2 ^ 6 - 1 ∧ Nat.choose 6 2 = 6 + 9 ∧
      Nat.choose 6 3 + Nat.choose 6 4 + Nat.choose 6 5 + Nat.choose 6 6 = 42 := by
  decide

/-- `r4/008` Sec. 1: every subset of the six cyclic reversal positions with at least
three elements contains a nonadjacent pair. -/
theorem three_subset_nonadjacent :
    ∀ s : Finset (Fin 6), 3 ≤ s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ j ≠ i + 1 ∧ i ≠ j + 1 := by
  decide

/-- Signed simple hexagon sum of a bipartite signed matrix: ordered closed walks
`i₁ j₁ i₂ j₂ i₃ j₃` with distinct rows and distinct columns (`r4/005`, `r4/006`). -/
def hexSum {α : Type*} [CommRing α] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : ι → κ → α) : α :=
  ∑ i₁, ∑ i₂, ∑ i₃, ∑ j₁, ∑ j₂, ∑ j₃,
    if i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₃ ≠ i₁ ∧ j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₃ ≠ j₁ then
      M i₁ j₁ * M i₂ j₁ * M i₂ j₂ * M i₃ j₂ * M i₃ j₃ * M i₁ j₃ else 0

/-- `door/001`, `r4/005`: vertex sign flips cancel on every hexagon, since each
vertex of a closed six-walk is used exactly twice. -/
theorem hexSum_gauge {α : Type*} [CommRing α] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : ι → κ → α) (σ : ι → α) (τ : κ → α)
    (hσ : ∀ i, σ i ^ 2 = 1) (hτ : ∀ j, τ j ^ 2 = 1) :
    hexSum (fun i j => σ i * τ j * M i j) = hexSum M := by
  unfold hexSum
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
    Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
  split_ifs
  · have : (σ i₁ * τ j₁ * M i₁ j₁) * (σ i₂ * τ j₁ * M i₂ j₁) * (σ i₂ * τ j₂ * M i₂ j₂) *
        (σ i₃ * τ j₂ * M i₃ j₂) * (σ i₃ * τ j₃ * M i₃ j₃) * (σ i₁ * τ j₃ * M i₁ j₃) =
        (σ i₁ ^ 2 * σ i₂ ^ 2 * σ i₃ ^ 2 * τ j₁ ^ 2 * τ j₂ ^ 2 * τ j₃ ^ 2) *
          (M i₁ j₁ * M i₂ j₁ * M i₂ j₂ * M i₃ j₂ * M i₃ j₃ * M i₁ j₃) := by ring
    rw [this, hσ, hσ, hσ, hτ, hτ, hτ]; ring
  · rfl

/-- `r4/005`: in the complete graph `K_{3,3}` with all signs `+1` there are `3! · 3! = 36`
ordered simple hexagons. -/
theorem hexSum_K33 : hexSum (fun (_ : Fin 3) (_ : Fin 3) => (1 : ℤ)) = 36 := by
  decide +kernel

/-! ## 3. Exponent bookkeeping, `r4/005`, `r4/009`, `r4/010`, `r4/011` -/

/-- `r4/009`: unbalanced shore `p ≥ u`: `3^{5u/2} · 3^{h-u} ≤ Q^{3-ε}` iff `h ≤ (3/2 - ε) u`. -/
theorem unbalanced_shore_ge (u h ε : ℝ) :
    5 * u / 2 + (h - u) ≤ 3 * u - ε * u ↔ h ≤ (3 / 2 - ε) * u := by
  constructor <;> intro H <;> linarith

/-- `r4/009`: shore `p < u`: `3^{2h} ≤ Q^{3-2ε}` iff `h ≤ (3/2 - ε) u`. -/
theorem unbalanced_shore_lt (u h ε : ℝ) :
    2 * h ≤ 3 * u - 2 * ε * u ↔ h ≤ (3 / 2 - ε) * u := by
  constructor <;> intro H <;> linarith

/-- `r4/010`: the Holder exponent `(5/2)(2/3) + (1 - ε)/3 + 3/3 = 3 - ε/3`. -/
theorem holder_exponent (ε : ℝ) :
    (5 / 2) * (2 / 3) + (1 - ε) / 3 + 3 * (1 / 3) = 3 - ε / 3 := by
  ring

/-- `r4/005`: tree walks on a graph with `m ≤ Q^3` edges and maximum degree `Δ ≤ Q` cost at most
`m Δ^2 ≤ Q^5`, which is `o(Q^6)`. -/
theorem tree_walk_cost (Q m Δ : ℝ) (hQ : 0 < Q) (hm : m ≤ Q ^ 3) (hΔ : 0 ≤ Δ) (hΔQ : Δ ≤ Q)
    (_hm0 : 0 ≤ m) : m * Δ ^ 2 ≤ Q ^ 5 := by
  have h1 : Δ ^ 2 ≤ Q ^ 2 := by nlinarith
  calc m * Δ ^ 2 ≤ Q ^ 3 * Q ^ 2 := mul_le_mul hm h1 (sq_nonneg Δ) (by positivity)
    _ = Q ^ 5 := by ring

/-- `r4/011` Sec. 1: for odd `u` both degrees `d = 3u ± 1` are even, so a balanced
height `h = d/2` exists with two consecutive minimal convergents. -/
theorem balanced_parity (u : ℕ) (hu : u % 2 = 1) :
    (3 * u + 1) % 2 = 0 ∧ (3 * u - 1) % 2 = 0 := by
  omega

/-! ## 4. Specifications (statements only) -/

section Specs

/-- `r4/014`, `r4/011` Sec. 3 target 2 `[Open]`: the signed simple hexagon sum of the
Jacobi-signed hit graph `M_u` is `o(Q^6)` with `Q = 3^u`. -/
def HexagonCancellationSpec {ι κ : ℕ → Type} [∀ u, Fintype (ι u)] [∀ u, Fintype (κ u)]
    [∀ u, DecidableEq (ι u)] [∀ u, DecidableEq (κ u)] (M : ∀ u, ι u → κ u → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℕ in Filter.atTop, |hexSum (M u)| ≤ ε * (3 : ℝ) ^ (6 * u)

/-- `r4/008` Sec. 3, `r4/011` Sec. 3 target 1 `[Open]`: the edge mass on square labels
`b = square` or `c = square` is `o(Q^3)`. -/
def SquareLabelMassSpec (msq : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℕ in Filter.atTop, msq u ≤ ε * (3 : ℝ) ^ (3 * u)

/-- `r4/007` `[Lemma, audited 63/63 in r4/008]`: from `m ≤ Q^{3+o(1)}` alone
`T₆ ≪ |H| + Q^{5+o(1)}`. Stated for abstract nonnegative reals. -/
def WeightedHexagonReductionSpec (T6 H : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ u : ℕ in Filter.atTop,
    T6 u ≤ C * (|H u| + (3 : ℝ) ^ (5 * u) * (u + 1))

end Specs

end ConferenceNotes.Round04.Island1
