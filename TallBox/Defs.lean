import Mathlib

/-!
# Boxes in tall blocks: definitions (FROZEN — do not edit)

Written by Claude for Rob Foster. `Check.lean` restates the results in terms of these
definitions, so the proofs are about exactly these notions.
-/

namespace TallBox

/-- The cells of an `r`-dimensional block whose side lengths are `m 0, …, m (r-1)`. -/
abbrev Cell {r : ℕ} (m : Fin r → ℕ) := (i : Fin r) → Fin (m i)

/-- `T` picks `s i` coordinates in every direction `i`. Its cells, `Fintype.piFinset T`, form
a box. The chosen coordinates need not be next to each other. -/
def IsBox {r : ℕ} {m : Fin r → ℕ} (s : Fin r → ℕ) (T : (i : Fin r) → Finset (Fin (m i))) :
    Prop :=
  ∀ i, (T i).card = s i

/-- No box has all its cells filled. -/
def BoxFree {r : ℕ} {m : Fin r → ℕ} (s : Fin r → ℕ) (S : Finset (Cell m)) : Prop :=
  ∀ T, IsBox s T → ¬ Fintype.piFinset T ⊆ S

/-- Exactly one box has all its cells filled. -/
def OneBox {r : ℕ} {m : Fin r → ℕ} (s : Fin r → ℕ) (S : Finset (Cell m)) : Prop :=
  ∃! T, IsBox s T ∧ Fintype.piFinset T ⊆ S

/-- The possible numbers of filled cells when no box is filled. The answer to the box
problem is the largest number in this set. -/
def Sizes {r : ℕ} (m s : Fin r → ℕ) : Set ℕ :=
  {n | ∃ S : Finset (Cell m), BoxFree s S ∧ S.card = n}

/-- `(s k - 1)` times the number of boxes in the directions before `k`. -/
def need {r : ℕ} (m s : Fin r → ℕ) (k : Fin r) : ℕ :=
  (s k - 1) * ∏ i ∈ Finset.univ.filter (· < k), (m i).choose (s i)

/-- The formula: sum over `k` of `need k` times the side lengths after `k`. -/
def formula {r : ℕ} (m s : Fin r → ℕ) : ℕ :=
  ∑ k, need m s k * ∏ i ∈ Finset.univ.filter (k < ·), m i

/-- The three-dimensional problem in elementary terms: all 8 corners of a box are filled. -/
def HasBox3 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) : Prop :=
  ∃ x₁ x₂ y₁ y₂ z₁ z₂, x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
    (x₁, y₁, z₁) ∈ S ∧ (x₁, y₁, z₂) ∈ S ∧ (x₁, y₂, z₁) ∈ S ∧ (x₁, y₂, z₂) ∈ S ∧
    (x₂, y₁, z₁) ∈ S ∧ (x₂, y₁, z₂) ∈ S ∧ (x₂, y₂, z₁) ∈ S ∧ (x₂, y₂, z₂) ∈ S

/-- The possible numbers of filled cells of an `a × b × c` block with no filled box. -/
def Sizes3 (a b c : ℕ) : Set ℕ :=
  {n | ∃ S : Finset (Fin a × Fin b × Fin c), ¬ HasBox3 S ∧ S.card = n}

end TallBox
