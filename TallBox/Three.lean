import TallBox.Defs
import TallBox.Split
import TallBox.Formula

open Finset

namespace TallBox.Three
open TallBox

/-- Triples and cells of the block with sides `![a, b, c]` are the same thing. -/
def cell3 (a b c : ℕ) : Fin a × Fin b × Fin c ≃ Cell ![a, b, c] where
  toFun p := fun i => match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

/-- The coordinate projections of `cell3`, all true by definition. -/
theorem cell3_zero (a b c : ℕ) (p : Fin a × Fin b × Fin c) : cell3 a b c p 0 = p.1 := rfl
theorem cell3_one (a b c : ℕ) (p : Fin a × Fin b × Fin c) : cell3 a b c p 1 = p.2.1 := rfl
theorem cell3_two (a b c : ℕ) (p : Fin a × Fin b × Fin c) : cell3 a b c p 2 = p.2.2 := rfl

/-- A cell is in the image of `S` exactly when its triple is in `S`. -/
theorem mem_image_cell3 {a b c : ℕ} {S : Finset (Fin a × Fin b × Fin c)} {p : _} :
    cell3 a b c p ∈ S.map (cell3 a b c).toEmbedding ↔ p ∈ S := by
  rw [Finset.mem_map_equiv]; simp

/-- A `Finset` of size two is `{x, y}` with `x < y`. -/
theorem exists_pair_of_card_two {n : ℕ} {T : Finset (Fin n)} (h : T.card = 2) :
    ∃ x y : Fin n, x < y ∧ T = {x, y} := by
  rw [Finset.card_eq_two] at h
  obtain ⟨x, y, hne, hT⟩ := h
  rcases lt_or_ge x y with hxlt | hyge
  · exact ⟨x, y, hxlt, hT⟩
  · refine ⟨y, x, ?_, ?_⟩
    · exact lt_of_le_of_ne hyge (fun hh => hne hh.symm)
    · rw [hT]; ext i; simp [or_comm]

/-- Membership in the three-coordinate box. -/
theorem mem_piFinset_three {a b c : ℕ} {X : Finset (Fin a)} {Y : Finset (Fin b)}
    {Z : Finset (Fin c)} {x y z : _} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) :
    cell3 a b c (x, y, z) ∈ Fintype.piFinset
      ((fun i => match i with | 0 => X | 1 => Y | 2 => Z) :
        (i : Fin 3) → Finset (Fin (![a, b, c] i))) := by
  have e : ∀ i : Fin 3,
      cell3 a b c (x, y, z) i = match i with | 0 => x | 1 => y | 2 => z := fun _ => rfl
  rw [Fintype.mem_piFinset]
  intro i
  rw [e]
  fin_cases i <;> assumption

/-- All eight corners of the coordinate box lie in the image of `S`. -/
theorem corners_in {a b c : ℕ} {S : Finset (Fin a × Fin b × Fin c)}
    (x₁ x₂ : Fin a) (y₁ y₂ : Fin b) (z₁ z₂ : Fin c)
    (hS : ∀ x ∈ ({x₁, x₂} : Finset (Fin a)), ∀ y ∈ ({y₁, y₂} : Finset (Fin b)),
      ∀ z ∈ ({z₁, z₂} : Finset (Fin c)), (x, y, z) ∈ S) :
    Fintype.piFinset ((fun i : Fin 3 => match i with
        | 0 => ({x₁, x₂} : Finset (Fin a))
        | 1 => ({y₁, y₂} : Finset (Fin b))
        | 2 => ({z₁, z₂} : Finset (Fin c))) :
      (i : Fin 3) → Finset (Fin (![a, b, c] i))) ⊆
    S.map (cell3 a b c).toEmbedding := by
  intro g hg
  have hpi := Fintype.mem_piFinset.mp hg
  have h0 : g 0 ∈ ({x₁, x₂} : Finset (Fin a)) := hpi 0
  have h1 : g 1 ∈ ({y₁, y₂} : Finset (Fin b)) := hpi 1
  have h2 : g 2 ∈ ({z₁, z₂} : Finset (Fin c)) := hpi 2
  have hmem : (cell3 a b c).symm g ∈ S := by
    have key : (cell3 a b c).symm g = (g 0, g 1, g 2) := rfl
    rw [key]
    exact hS _ h0 _ h1 _ h2
  have key2 : cell3 a b c ((cell3 a b c).symm g) = g := Equiv.apply_symm_apply _ _
  rw [← key2]
  exact mem_image_cell3.mpr hmem

/-- 4a -/
theorem hasBox3_iff {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) :
    HasBox3 S ↔ ¬ BoxFree ![2, 2, 2] (S.map (cell3 a b c).toEmbedding) := by
  constructor
  · rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx1, hy1, hz1, hc111, hc112, hc121, hc122,
      hc211, hc212, hc221, hc222⟩
    intro hbf
    let T : (i : Fin 3) → Finset (Fin (![a, b, c] i)) := fun i => match i with
      | 0 => {x₁, x₂}
      | 1 => {y₁, y₂}
      | 2 => {z₁, z₂}
    have hIsBox : IsBox ![2, 2, 2] T := by
      intro i
      fin_cases i
      · show ({x₁, x₂} : Finset (Fin (![a, b, c] 0))).card = 2
        exact Finset.card_pair (ne_of_lt hx1)
      · show ({y₁, y₂} : Finset (Fin (![a, b, c] 1))).card = 2
        exact Finset.card_pair (ne_of_lt hy1)
      · show ({z₁, z₂} : Finset (Fin (![a, b, c] 2))).card = 2
        exact Finset.card_pair (ne_of_lt hz1)
    have hsub : Fintype.piFinset T ⊆ S.map (cell3 a b c).toEmbedding := by
      apply corners_in x₁ x₂ y₁ y₂ z₁ z₂
      intro u hu v hv w hw
      have hud : u = x₁ ∨ u = x₂ := by simpa using hu
      have hvd : v = y₁ ∨ v = y₂ := by simpa using hv
      have hwd : w = z₁ ∨ w = z₂ := by simpa using hw
      rcases hud with rfl | rfl <;> rcases hvd with rfl | rfl <;>
        rcases hwd with rfl | rfl
      · exact hc111
      · exact hc112
      · exact hc121
      · exact hc122
      · exact hc211
      · exact hc212
      · exact hc221
      · exact hc222
    exact hbf T hIsBox hsub
  · intro hnb
    rw [BoxFree] at hnb
    push_neg at hnb
    obtain ⟨T, hTIsBox, hTsub⟩ := hnb
    have hc0 : (T 0).card = 2 := by simpa using hTIsBox 0
    have hc1 : (T 1).card = 2 := by simpa using hTIsBox 1
    have hc2 : (T 2).card = 2 := by simpa using hTIsBox 2
    obtain ⟨x₁, x₂, hx12, hT0⟩ := exists_pair_of_card_two hc0
    obtain ⟨y₁, y₂, hy12, hT1⟩ := exists_pair_of_card_two hc1
    obtain ⟨z₁, z₂, hz12, hT2⟩ := exists_pair_of_card_two hc2
    have key : ∀ x ∈ ({x₁, x₂} : Finset (Fin a)),
        ∀ y ∈ ({y₁, y₂} : Finset (Fin b)),
        ∀ z ∈ ({z₁, z₂} : Finset (Fin c)), (x, y, z) ∈ S := by
      intro u hu v hv w hw
      have hu' : u ∈ T 0 := by rw [hT0]; exact hu
      have hv' : v ∈ T 1 := by rw [hT1]; exact hv
      have hw' : w ∈ T 2 := by rw [hT2]; exact hw
      have himage : cell3 a b c (u, v, w) ∈ S.map (cell3 a b c).toEmbedding :=
        hTsub (mem_piFinset_three hu' hv' hw')
      exact mem_image_cell3.mp himage
    have mx1 : x₁ ∈ ({x₁, x₂} : Finset (Fin a)) := Finset.mem_insert.mpr (Or.inl rfl)
    have mx2 : x₂ ∈ ({x₁, x₂} : Finset (Fin a)) :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have my1 : y₁ ∈ ({y₁, y₂} : Finset (Fin b)) := Finset.mem_insert.mpr (Or.inl rfl)
    have my2 : y₂ ∈ ({y₁, y₂} : Finset (Fin b)) :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have mz1 : z₁ ∈ ({z₁, z₂} : Finset (Fin c)) := Finset.mem_insert.mpr (Or.inl rfl)
    have mz2 : z₂ ∈ ({z₁, z₂} : Finset (Fin c)) :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    refine ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12,
      key _ mx1 _ my1 _ mz1,
      key _ mx1 _ my1 _ mz2,
      key _ mx1 _ my2 _ mz1,
      key _ mx1 _ my2 _ mz2,
      key _ mx2 _ my1 _ mz1,
      key _ mx2 _ my1 _ mz2,
      key _ mx2 _ my2 _ mz1,
      key _ mx2 _ my2 _ mz2⟩

/-- Mapping a set of cells to triples and back gives the original set. -/
theorem map_symm_map_cell3 {a b c : ℕ} (T : Finset (Cell ![a, b, c])) :
    (T.map (cell3 a b c).symm.toEmbedding).map (cell3 a b c).toEmbedding = T := by
  ext p
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨r, hr, hqr⟩ := hq
    have h2 : p = r := by
      rw [← hqp]
      show cell3 a b c q = r
      rw [← hqr]
      exact Equiv.apply_symm_apply _ r
    rw [h2]; exact hr
  · intro hp
    refine ⟨(cell3 a b c).symm p, ?_, ?_⟩
    · exact ⟨p, hp, by simp⟩
    · show (cell3 a b c).toEmbedding ((cell3 a b c).symm p) = p
      exact Equiv.apply_symm_apply _ _

/-- 4b -/
theorem sizes3_eq (a b c : ℕ) : Sizes3 a b c = Sizes ![a, b, c] ![2, 2, 2] := by
  ext n
  constructor
  · rintro ⟨S, hnb, rfl⟩
    refine ⟨S.map (cell3 a b c).toEmbedding, ?_, by rw [Finset.card_map]⟩
    by_contra hnf
    exact hnb (hasBox3_iff S |>.mpr hnf)
  · rintro ⟨T, hbf, rfl⟩
    refine ⟨T.map (cell3 a b c).symm.toEmbedding, ?_, by rw [Finset.card_map]⟩
    intro hHasBox
    have hneg := (hasBox3_iff _).mp hHasBox
    rw [map_symm_map_cell3 (T := T)] at hneg
    exact hneg hbf

/-- 4c -/
theorem need3 (a b c : ℕ) :
    need ![a, b, c] ![2, 2, 2] 0 = 1 ∧ need ![a, b, c] ![2, 2, 2] 1 = a.choose 2 ∧
      need ![a, b, c] ![2, 2, 2] 2 = a.choose 2 * b.choose 2 := by
  have h0 : (Finset.univ.filter fun i : Fin 3 => i < 0) = ∅ := by decide
  have h1 : (Finset.univ.filter fun i : Fin 3 => i < 1) = {0} := by decide
  have h2 : (Finset.univ.filter fun i : Fin 3 => i < 2) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · show (![2, 2, 2] 0 - 1) * ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i < 0),
      (![a, b, c] i).choose (![2, 2, 2] i) = 1
    rw [h0]; simp
  · show (![2, 2, 2] 1 - 1) * ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i < 1),
      (![a, b, c] i).choose (![2, 2, 2] i) = a.choose 2
    rw [h1]; simp
  · show (![2, 2, 2] 2 - 1) * ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i < 2),
      (![a, b, c] i).choose (![2, 2, 2] i) = a.choose 2 * b.choose 2
    rw [h2]; simp

/-- 4d -/
theorem formula3 (a b c : ℕ) :
    formula ![a, b, c] ![2, 2, 2] = c * (b + a.choose 2) + a.choose 2 * b.choose 2 := by
  have h0 : (Finset.univ.filter fun i : Fin 3 => (0 : Fin 3) < i) = {1, 2} := by decide
  have h1 : (Finset.univ.filter fun i : Fin 3 => (1 : Fin 3) < i) = {2} := by decide
  have h2 : (Finset.univ.filter fun i : Fin 3 => (2 : Fin 3) < i) = ∅ := by decide
  rw [TallBox.formula, Fin.sum_univ_three, need3 a b c |>.1, need3 a b c |>.2.1,
    need3 a b c |>.2.2, h0, h1, h2]
  simp; ring

end TallBox.Three
