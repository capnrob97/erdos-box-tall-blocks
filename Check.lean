import TallBox.Proofs
import TallBox.Six

/-!
# Final check (FROZEN — do not edit)

Each `example` restates a result in terms of the frozen definitions in TallBox/Defs.lean.
If Proofs.lean proves anything weaker or different, this file fails to compile.
`#print axioms` must list only propext, Classical.choice and Quot.sound.
-/

open TallBox

/-- 1. Upper bound, for every block: a box-free set never exceeds the formula. -/
example {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i) (S : Finset (Cell m))
    (hS : BoxFree s S) : S.card ≤ formula m s :=
  TallBox.card_le_formula m s hs S hS

/-- 2. Exact value: each side is longer than `need`; for the last side, equal is enough. -/
example {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k : Fin r, k.val + 1 < r → need m s k < m k)
    (hlast : ∀ k : Fin r, k.val + 1 = r → need m s k ≤ m k) :
    IsGreatest (Sizes m s) (formula m s) :=
  TallBox.isGreatest_formula m s hs hm hlast

/-- 3. One more direction, over any base with best value `z`: the general upper bound. -/
example {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (S : Finset (Cell m)) (hS : BoxFree s S) :
    S.card ≤ m (Fin.last r) * z + need m s (Fin.last r) :=
  TallBox.card_le_layers m s hs z hz S hS

/-- 4. For tall blocks, that bound is reached exactly when some base set with `z + 1` cells
has exactly one filled box. -/
example {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (hlast : 2 ≤ s (Fin.last r))
    (hsm : ∀ i : Fin r, s i.castSucc ≤ m i.castSucc) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (htall : need m s (Fin.last r) ≤ m (Fin.last r)) :
    IsGreatest (Sizes m s) (m (Fin.last r) * z + need m s (Fin.last r)) ↔
      ∃ B : Finset (Cell (fun i : Fin r => m i.castSucc)),
        B.card = z + 1 ∧ OneBox (fun i => s i.castSucc) B :=
  TallBox.isGreatest_layers_iff m s hs hlast hsm z hz htall

/-- 5. Three dimensions, ordinary 8-corner boxes. -/
example (a b c : ℕ) (ha : 2 ≤ a) (hb : a.choose 2 < b)
    (hc : a.choose 2 * b.choose 2 ≤ c) :
    IsGreatest (Sizes3 a b c) (c * (b + a.choose 2) + a.choose 2 * b.choose 2) :=
  TallBox.isGreatest_sizes3 a b c ha hb hc

/-- 6. The smallest example with a 3 × 4 base. -/
example : IsGreatest (Sizes3 3 4 18) 144 := TallBox.sizes3_3_4_18

/-! ## Added in v1.1: seven small bases that the formula above does not cover -/

/-- 7. Tall blocks on a 3 × 3 base. -/
example (c : ℕ) (hc : 3 ≤ c) : IsGreatest (Sizes3 3 3 c) (6 * c + 4) :=
  TallBox.Small.sizes3_3_3 c hc

/-- 8. Tall blocks on a 4 × 4 base. -/
example (c : ℕ) (hc : 8 ≤ c) : IsGreatest (Sizes3 4 4 c) (9 * c + 18) :=
  TallBox.Small.sizes3_4_4 c hc

/-- 9. Tall blocks on a 4 × 6 base. -/
example (c : ℕ) (hc : 40 ≤ c) : IsGreatest (Sizes3 4 6 c) (12 * c + 45) :=
  TallBox.Bases.sizes3_4_6 c hc

/-- 10. Tall blocks on a 5 × 6 base. -/
example (c : ℕ) (hc : 70 ≤ c) : IsGreatest (Sizes3 5 6 c) (14 * c + 75) :=
  TallBox.Bases.sizes3_5_6 c hc

/-- 11. Tall blocks on a 6 × 6 base. -/
example (c : ℕ) (hc : 75 ≤ c) : IsGreatest (Sizes3 6 6 c) (16 * c + 150) :=
  TallBox.Six.sizes3_6_6 c hc

/-- 12. Tall blocks on a 6 × 7 base. -/
example (c : ℕ) (hc : 69 ≤ c) : IsGreatest (Sizes3 6 7 c) (18 * c + 157) :=
  TallBox.Bases.sizes3_6_7 c hc

/-- 13. Tall blocks on a 7 × 7 base. -/
example (c : ℕ) (hc : 21 ≤ c) : IsGreatest (Sizes3 7 7 c) (21 * c + 147) :=
  TallBox.Bases.sizes3_7_7 c hc

#print axioms TallBox.card_le_formula
#print axioms TallBox.isGreatest_formula
#print axioms TallBox.card_le_layers
#print axioms TallBox.isGreatest_layers_iff
#print axioms TallBox.isGreatest_sizes3
#print axioms TallBox.sizes3_3_4_18
#print axioms TallBox.Small.sizes3_3_3
#print axioms TallBox.Small.sizes3_4_4
#print axioms TallBox.Bases.sizes3_4_6
#print axioms TallBox.Bases.sizes3_5_6
#print axioms TallBox.Six.sizes3_6_6
#print axioms TallBox.Bases.sizes3_6_7
#print axioms TallBox.Bases.sizes3_7_7
