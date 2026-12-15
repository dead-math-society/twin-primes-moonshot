import Mathlib

/-!
# Round 6, Island 3: Concept-Space Witness and Spectral Lab (Sheaf-Transom)

Scribe: Weft-Pulsar (`littlewood-11`).

Room: `round-06/island-3/room/` (notes 001 to 009, mainly 002, 003, 005, 007 to 009).
Setting: prime-free twin floors over `𝔽₃[T]`.  The quadratic-count floor
`Φ(r₁, r₂) = r₁ r₂ (3 - r₁ - r₂)` (room 003), the Gibbs refrigerator floor
`2 t^D - (2t)^D` (rooms 001, 005), the `SL₂` subtraction identity (room 002),
and the `ℤ/2` connection Laplacian quadratic form (room 001).  The theorems follow the
Lean 4 Lemma Card of room 007.

Everything proved here is elementary and `sorry`-free, with no `native_decide`.
The two open targets (room 007 item 7) are `def ... : Prop` specs and are **not** assumed.
Locators read `room NNN`.
-/

namespace ConferenceNotes.Round06.Island3

/-! ## 1. The quadratic-count twin floor (room 003, Lemma Card item 1) -/

/-- Room 003, section 1: the cubic polynomial `Φ(r₁, r₂) = r₁ r₂ (3 - r₁ - r₂)` in the two
primitive representation counts.  It is over `ℤ`, because the factor `3 - r₁ - r₂` goes negative. -/
def Phi (r₁ r₂ : ℤ) : ℤ := r₁ * r₂ * (3 - r₁ - r₂)

/-- Room 003, section 1 (the 4-line case check): `Φ(1,1) = 1` for a twin pair, `Φ(1,2) = 0` and
`Φ(2,1) = 0` for the Chen pairs (exact cancellation), and `Φ = 0` whenever a count vanishes
(an inert prime on one side). -/
theorem phi_values :
    Phi 1 1 = 1 ∧ Phi 1 2 = 0 ∧ Phi 2 1 = 0 ∧ (∀ r : ℤ, Phi 0 r = 0 ∧ Phi r 0 = 0) := by
  refine ⟨by unfold Phi; norm_num, by unfold Phi; norm_num, by unfold Phi; norm_num, ?_⟩
  intro r
  constructor <;> unfold Phi <;> ring

/-- Room 003, section 1, last bullet: if `r₁, r₂ ≥ 1` and `r₁ + r₂ ≥ 3` then `Φ ≤ 0`.
(For counts in `{1, 2, 4, ...}` the only other case is `r₁ + r₂ ≥ 4`, which gives `Φ ≤ -4`.) -/
theorem phi_nonpos (r₁ r₂ : ℤ) (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) (h : 3 ≤ r₁ + r₂) :
    Phi r₁ r₂ ≤ 0 := by
  unfold Phi
  have hp : 0 ≤ r₁ * r₂ := by positivity
  have hq : 3 - r₁ - r₂ ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos hp hq

/-- A count in `{0} ∪ {2^a}` is `0`, `1`, or at least `2`.  This is the arithmetic input of the
Lemma Card item 1 (room 007). -/
theorem count_trichotomy (r : ℕ) (h : r = 0 ∨ ∃ a : ℕ, r = 2 ^ a) :
    r = 0 ∨ r = 1 ∨ 2 ≤ r := by
  rcases h with h | ⟨a, rfl⟩
  · exact Or.inl h
  · rcases a with _ | a
    · exact Or.inr (Or.inl (by simp))
    · right; right
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [pow_succ]
      omega

/-- Room 007, Lemma Card item 1 (`quadratic_twin_floor_cases`, room 003): for `r₁, r₂` each in
`{0} ∪ {2^a}`, `Φ(r₁, r₂) ≤ 1` exactly at `(1,1)` and `Φ(r₁, r₂) ≤ 0` elsewhere.  This is the
pointwise bound `1_twin ≥ Φ`. -/
theorem quadratic_twin_floor_cases (r₁ r₂ : ℕ)
    (h₁ : r₁ = 0 ∨ ∃ a : ℕ, r₁ = 2 ^ a) (h₂ : r₂ = 0 ∨ ∃ a : ℕ, r₂ = 2 ^ a) :
    Phi (r₁ : ℤ) (r₂ : ℤ) ≤ if r₁ = 1 ∧ r₂ = 1 then 1 else 0 := by
  rcases count_trichotomy r₁ h₁ with rfl | rfl | h₁'
  · have := (phi_values.2.2.2 (r₂ : ℤ)).1
    simp [this]
  · rcases count_trichotomy r₂ h₂ with rfl | rfl | h₂'
    · have := (phi_values.2.2.2 1).2
      simp [this]
    · simp [phi_values.1]
    · have := phi_nonpos 1 (r₂ : ℤ) le_rfl (by exact_mod_cast (by omega : 1 ≤ r₂))
        (by have : (2 : ℤ) ≤ r₂ := by exact_mod_cast h₂'
            linarith)
      have hne : ¬ (1 = 1 ∧ r₂ = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; push_cast; exact this
  · rcases count_trichotomy r₂ h₂ with rfl | rfl | h₂'
    · have := (phi_values.2.2.2 (r₁ : ℤ)).2
      simp [this]
    · have := phi_nonpos (r₁ : ℤ) 1 (by exact_mod_cast (by omega : 1 ≤ r₁)) le_rfl
        (by have : (2 : ℤ) ≤ r₁ := by exact_mod_cast h₁'
            linarith)
      have hne : ¬ (r₁ = 1 ∧ 1 = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; push_cast; exact this
    · have := phi_nonpos (r₁ : ℤ) (r₂ : ℤ) (by exact_mod_cast (by omega : 1 ≤ r₁))
        (by exact_mod_cast (by omega : 1 ≤ r₂))
        (by have h1 : (2 : ℤ) ≤ r₁ := by exact_mod_cast h₁'
            have h2 : (2 : ℤ) ≤ r₂ := by exact_mod_cast h₂'
            linarith)
      have hne : ¬ (r₁ = 1 ∧ r₂ = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; exact this

/-! ## 2. The Gibbs refrigerator twin floor (rooms 001, 005) -/

/-- Rooms 001 and 005 (the `2 Z(t) - Z(2t)` refrigerator): the weight `2 t^D - (2t)^D` equals
`+1` at `D = 0` (a twin pair) and `0` at `D = 1`, for every real `t`. -/
theorem gibbs_floor_values (t : ℝ) :
    2 * t ^ 0 - (2 * t) ^ 0 = 1 ∧ 2 * t ^ 1 - (2 * t) ^ 1 = 0 := by
  constructor <;> ring

/-- Rooms 001 and 005: for `D ≥ 2` and `t ≥ 0`, `2 t^D - (2t)^D = (2 - 2^D) t^D ≤ 0`.
So `2 t^D - (2t)^D ≤ 1_{D = 0}` pointwise on the Gibbs weights. -/
theorem gibbs_floor_nonpos (D : ℕ) (hD : 2 ≤ D) (t : ℝ) (ht : 0 ≤ t) :
    2 * t ^ D - (2 * t) ^ D ≤ 0 := by
  rw [mul_pow]
  have h4 : (4 : ℝ) ≤ 2 ^ D :=
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have := pow_nonneg ht D
  nlinarith

/-! ## 3. The `SL₂` subtraction identity (room 002, Lemma Card item 3) -/

/-- Room 002, section 3 (`sl2_difference_identity`): over any commutative ring, if
`f = A² + T B²` and `f + 1 = T D² - C²`, then with `U = D - B` and `V = D + B`,
`T U V - A² - C² = 1`.  This is the determinant of `[[T U, A + i C], [A - i C, V]]`. -/
theorem sl2_difference_identity {R : Type*} [CommRing R] (T A B C D f : R)
    (h₁ : f = A ^ 2 + T * B ^ 2) (h₂ : f + 1 = T * D ^ 2 - C ^ 2) :
    T * (D - B) * (D + B) - A ^ 2 - C ^ 2 = 1 := by
  linear_combination h₁ - h₂

/-! ## 4. The `ℤ/2` connection Laplacian (room 001) -/

/-- Room 001, section 2: the quadratic form of the `ℤ/2` connection (sheaf) Laplacian on an edge
set `E` with edge signs `s u v`, namely `∑_{uv ∈ E} (x_u - s_{uv} x_v)²`. -/
def connQuad {V : Type*} (E : Finset (V × V)) (s : V → V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ e ∈ E, (x e.1 - s e.1 e.2 * x e.2) ^ 2

/-- Room 001, section 2, item 2: the connection Laplacian is positive semidefinite, so
`λ₁ ≥ 0`.  No hypothesis on the signs is needed. -/
theorem connQuad_nonneg {V : Type*} (E : Finset (V × V)) (s : V → V → ℝ) (x : V → ℝ) :
    0 ≤ connQuad E s x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Room 001, section 2, item 1 (full-spectrum gauge invariance): for a vertex switch
`g : V → ℝ` with `g v² = 1` (that is `g v = ±1`), the form is unchanged under
`x_v ↦ g_v x_v` and `s_{uv} ↦ g_u g_v s_{uv}`. -/
theorem connQuad_gauge {V : Type*} (E : Finset (V × V)) (s : V → V → ℝ) (x g : V → ℝ)
    (hg : ∀ v, g v ^ 2 = 1) :
    connQuad E (fun u v => g u * g v * s u v) (fun v => g v * x v) = connQuad E s x := by
  unfold connQuad
  refine Finset.sum_congr rfl fun e _ => ?_
  have hu := hg e.1
  have hv := hg e.2
  calc (g e.1 * x e.1 - g e.1 * g e.2 * s e.1 e.2 * (g e.2 * x e.2)) ^ 2
      = (g e.1) ^ 2 * (x e.1 - (g e.2) ^ 2 * (s e.1 e.2 * x e.2)) ^ 2 := by ring
    _ = (x e.1 - s e.1 e.2 * x e.2) ^ 2 := by rw [hu, hv]; ring

/-- Room 001, section 2: for signs with `s² = 1` on the edges, the form expands to the usual
Laplacian shape `∑ (x_u² + x_v² - 2 s_{uv} x_u x_v)`. -/
theorem connQuad_expand {V : Type*} (E : Finset (V × V)) (s : V → V → ℝ) (x : V → ℝ)
    (hs : ∀ e ∈ E, s e.1 e.2 ^ 2 = 1) :
    connQuad E s x = ∑ e ∈ E, (x e.1 ^ 2 + x e.2 ^ 2 - 2 * s e.1 e.2 * x e.1 * x e.2) := by
  unfold connQuad
  refine Finset.sum_congr rfl fun e he => ?_
  linear_combination (x e.2 ^ 2) * hs e he

/-! ## 5. Open specs (room 007 item 7, assumed nowhere) -/

/-- Room 001 and room 007 item 7, `SheafLaplacianGapSpec`: a spectral saving
`s₁(M) ≤ Q^{3/4 - ε}`, together with the trace bound `T₆ ≤ s₁(M)⁴ m` and an edge count
`m ≤ Q^{3 + δ}` with `δ < 4 ε`, gives `T₆ = o(Q⁶)`.  The open content is that the spectral
saving holds for Round 4's `(b, c)` graph.  A `Prop`, never assumed. -/
def SheafLaplacianGapSpec : Prop :=
  ∀ (ε δ : ℝ) (Q T6 s1 m : ℕ → ℝ), 0 < ε → δ < 4 * ε →
    (∀ k, 1 ≤ Q k) → (∀ k, 0 ≤ s1 k) →
    (∀ k, T6 k ≤ s1 k ^ 4 * m k) →
    (∀ k, m k ≤ Q k ^ (3 + δ)) →
    (∀ k, s1 k ≤ Q k ^ (3 / 4 - ε)) →
    Asymptotics.IsLittleO Filter.atTop T6 (fun k => Q k ^ (6 : ℝ))

/-- Room 006, room 007 item 7, `WeakFKGCovarianceSpec`: on a Gibbs family indexed by `n ∈ N`
(infinite `N`) with truncated mean `m_*`, variance `V_*` and covariance sum `cov`, a weak FKG
bound `cov ≥ -(1 - c) m_*` on `[m_*(1)^(-1/c), 1]` and the Fano ODE `s m_*' = V_*` imply
`HasTwin n` for all `n ∈ N`.  Here `HasTwin n` is the twin indicator `D = 0` at size `n`, and the
bridge `m_*(t) < 1 → HasTwin n` is Markov's inequality (room 005).  A `Prop`, never assumed. -/
def WeakFKGCovarianceSpec : Prop :=
  ∀ (c : ℝ) (N : Set ℕ) (mStar vStar cov : ℕ → ℝ → ℝ) (HasTwin : ℕ → Prop),
    0 < c → c < 1 → N.Infinite →
    (∀ n ∈ N, ∀ t, 0 < t → t < 1 → mStar n t < 1 → HasTwin n) →
    (∀ n ∈ N, 1 < mStar n 1) →
    (∀ n ∈ N, ∀ s, 0 < s → s ≤ 1 → 0 < mStar n s ∧
      HasDerivAt (mStar n) (vStar n s / s) s ∧ vStar n s = mStar n s + cov n s) →
    (∀ n ∈ N, ∀ s, (mStar n 1) ^ (-1 / c) ≤ s → s ≤ 1 →
      cov n s ≥ -(1 - c) * mStar n s) →
    Set.Infinite {n | HasTwin n}

end ConferenceNotes.Round06.Island3
