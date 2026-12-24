import TallBox.Defs

open Finset

namespace TallBox.Small

/-- The rectangles (two rows, two columns) with all four corners in `A`. -/
def rects {a b : ℕ} (A : Finset (Fin a × Fin b)) : Finset (Finset (Fin a) × Finset (Fin b)) :=
  (powersetCard 2 univ ×ˢ powersetCard 2 univ).filter (fun R => R.1 ×ˢ R.2 ⊆ A)

/-- The layer of `S` at height `k`. -/
def lay {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (k : Fin c) : Finset (Fin a × Fin b) :=
  univ.filter (fun p => (p.1, p.2, k) ∈ S)

/-- A 3 × 3 × 3 block with 22 filled cells; each number lists the cells of one layer. -/
def wit33 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  univ.filter (fun p => Nat.testBit (![383, 478, 499] p.2.2) (3 * p.1.val + p.2.1.val) = true)

/-- A 4 × 4 × 8 block with 90 filled cells. -/
def wit44 : Finset (Fin 4 × Fin 4 × Fin 8) :=
  univ.filter (fun p => Nat.testBit
    (![31725, 31963, 39806, 42910, 48765, 54718, 59347, 60855] p.2.2) (4 * p.1.val + p.2.1.val) = true)

-- Helpers for 6a.

/-- Number fact: every natural number is at most `C(d, 2) + 1`. -/
theorem le_choose_two_add_one (d : ℕ) : d ≤ d.choose 2 + 1 := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | (m + 3) =>
    have h : m + 3 = (m + 2) + 1 := by omega
    rw [h]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- Number fact: `2 * k ≤ C(k, 2) + 3` for every natural number. -/
theorem two_mul_le_choose_two_add_three (k : ℕ) :
    2 * k ≤ k.choose 2 + 3 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | (m + 2) =>
      have hrec : (m + 2).choose 2 = m + 1 + (m + 1).choose 2 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
      have hih : 2 * (m + 1) ≤ (m + 1).choose 2 + 3 := ih (m + 1) (by omega)
      omega

/-- The cells of `A` in column `y`. -/
def col {a b : ℕ} (A : Finset (Fin a × Fin b)) (y : Fin b) :
    Finset (Fin a) := univ.filter (fun x => (x, y) ∈ A)

/-- The rows that are filled in every column of `P`. -/
def both {a b : ℕ} (A : Finset (Fin a × Fin b)) (P : Finset (Fin a)) :
    Finset (Fin b) := univ.filter (fun y => ∀ x ∈ P, (x, y) ∈ A)

/-- `col` and membership agree. -/
theorem mem_col {a b : ℕ} {A : Finset (Fin a × Fin b)} {x : Fin a} {y : Fin b} :
    x ∈ col A y ↔ (x, y) ∈ A := by
  simp [col]

/-- `both` and membership agree. -/
theorem mem_both {a b : ℕ} {A : Finset (Fin a × Fin b)}
    {P : Finset (Fin a)} {y : Fin b} :
    y ∈ both A P ↔ ∀ x ∈ P, (x, y) ∈ A := by
  simp [both]

/-- `both` is contained in `univ`. -/
theorem both_subset_univ {a b : ℕ} (A : Finset (Fin a × Fin b))
    (P : Finset (Fin a)) : both A P ⊆ univ := by
  simp [both]

/-- The product of two sets is contained in `A` iff the second set is inside `both`. -/
theorem prod_subset_iff {a b : ℕ} {A : Finset (Fin a × Fin b)}
    {P : Finset (Fin a)} {Q : Finset (Fin b)} :
    P ×ˢ Q ⊆ A ↔ Q ⊆ both A P := by
  constructor
  · intro h y hy
    rw [mem_both]
    intro x hx
    exact h (Finset.mem_product.mpr ⟨hx, hy⟩)
  · intro h p hp
    obtain ⟨x, y⟩ := p
    have hp' : x ∈ P ∧ y ∈ Q := Finset.mem_product.mp hp
    exact mem_both.mp (h hp'.2) x hp'.1

/-- Double count: `∑ P d_P = ∑ y C(k_y, 2)`, where for a pair of rows `P`, `d_P` is the number
of columns in which both rows are filled, and `k_y` is the size of column `y`. -/
theorem sum_both_card_eq_sum_choose_col {a b : ℕ} (A : Finset (Fin a × Fin b)) :
    ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card =
      ∑ y ∈ univ, (col A y).card.choose 2 := by
  classical
    -- Step 1: express `(both A P).card` as a double sum over columns.
    have hL : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card =
        ∑ y ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          if ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := by
      calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card
          = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
              ∑ y ∈ univ, if ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro P _
            have hboth : both A P = univ.filter fun y => ∀ x ∈ P, (x, y) ∈ A := rfl
            rw [hboth, Finset.card_filter]
        _ = ∑ y ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
              if ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := by
            rw [Finset.sum_comm]
    -- Step 2: for fixed `y`, the pairs `P` that count are exactly those in
    -- `powersetCard 2 (col A y)`.
    have hinner : ∀ y ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
        (if ∀ x ∈ P, (x, y) ∈ A then 1 else 0) = (powersetCard 2 (col A y)).card := by
      intro y _
      have hsum : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          (if ∀ x ∈ P, (x, y) ∈ A then 1 else 0) =
          ((powersetCard 2 (univ : Finset (Fin a))).filter
            fun P => ∀ x ∈ P, (x, y) ∈ A).card := by
        rw [Finset.card_filter]
      rw [hsum]
      have hfil : (powersetCard 2 (univ : Finset (Fin a))).filter
          (fun P => ∀ x ∈ P, (x, y) ∈ A) = powersetCard 2 (col A y) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hPu, hPc⟩, hcond⟩
          refine ⟨?_, hPc⟩
          intro x hx
          exact mem_col.mpr (hcond x hx)
        · rintro ⟨hsub, hPc⟩
          refine ⟨⟨hsub.trans (subset_univ _), hPc⟩, ?_⟩
          intro x hx
          exact mem_col.mp (hsub hx)
      rw [hfil]
    calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card
        = ∑ y ∈ univ, ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
            if ∀ x ∈ P, (x, y) ∈ A then 1 else 0 := hL
      _ = ∑ y ∈ univ, (powersetCard 2 (col A y)).card := by
          apply Finset.sum_congr rfl
          intro y hy
          exact hinner y hy
      _ = ∑ y ∈ univ, (col A y).card.choose 2 := by
          apply Finset.sum_congr rfl
          intro y _
          exact Finset.card_powersetCard 2 (col A y)

/-- The rectangles are counted by pairs of rows: for each row pair `P`, the column pairs inside
`both A P`. -/
theorem card_rects_eq_sum_choose_both {a b : ℕ} (A : Finset (Fin a × Fin b)) :
    (rects A).card =
      ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card.choose 2 := by
  classical
    -- Rewrite the filter over the product as a double sum of indicators.
    have h1 : rects A = ((powersetCard 2 (univ : Finset (Fin a))) ×ˢ
        powersetCard 2 (univ : Finset (Fin b))).filter fun R => R.2 ⊆ both A R.1 := by
      ext ⟨P, Q⟩
      simp only [rects, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, hR⟩
        exact ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, prod_subset_iff.mp hR⟩
      · rintro ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, hsub⟩
        exact ⟨⟨⟨hPu, hPc⟩, ⟨hQu, hQc⟩⟩, prod_subset_iff.mpr hsub⟩
    rw [h1]
    -- Write the card of a filter as a double sum over the product.
    have h2 : (((powersetCard 2 (univ : Finset (Fin a))) ×ˢ
        powersetCard 2 (univ : Finset (Fin b))).filter fun R => R.2 ⊆ both A R.1).card =
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
          ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
            if Q ⊆ both A P then 1 else 0 := by
      rw [Finset.card_filter]
      -- `card_filter` gives the sum over the product; split it into two sums.
      have hsplit : (∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
          powersetCard 2 (univ : Finset (Fin b)),
            if R.2 ⊆ both A R.1 then 1 else 0) =
            ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
              ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
                if Q ⊆ both A P then 1 else 0 := by
        have hcur : (∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
            powersetCard 2 (univ : Finset (Fin b)),
              if R.2 ⊆ both A R.1 then 1 else 0) =
            ∑ R ∈ powersetCard 2 (univ : Finset (Fin a)) ×ˢ
              powersetCard 2 (univ : Finset (Fin b)),
                (fun P Q => if Q ⊆ both A P then 1 else 0) R.1 R.2 := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rfl
        rw [hcur, Finset.sum_product]
      rw [hsplit]
    rw [h2]
    -- For fixed `P`, the column pairs that count are those in `powersetCard 2 (both A P)`.
    refine Finset.sum_congr rfl fun P _ => ?_
    have h3 : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin b)),
        (if Q ⊆ both A P then 1 else 0) =
        ((powersetCard 2 (univ : Finset (Fin b))).filter fun Q => Q ⊆ both A P).card := by
      rw [Finset.card_filter]
    rw [h3]
    have h4 : (powersetCard 2 (univ : Finset (Fin b))).filter
        (fun Q => Q ⊆ both A P) = powersetCard 2 (both A P) := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hQu, hQc⟩, hsub⟩
        exact ⟨hsub, hQc⟩
      · rintro ⟨hsub, hQc⟩
        exact ⟨⟨Finset.Subset.trans hsub (subset_univ _), hQc⟩, hsub⟩
    rw [h4]
    exact Finset.card_powersetCard 2 (both A P)

/-- The number of cells equals the sum of the column sizes. -/
theorem card_eq_sum_col {a b : ℕ} (A : Finset (Fin a × Fin b)) :
    A.card = ∑ y ∈ univ, (col A y).card := by
  classical
    -- The fiber over `y` under the second projection has the same cardinality as column `y`,
    -- via the bijection `(x, y) ↔ x`.
    have hfib : ∀ y ∈ (univ : Finset (Fin b)),
        ((A.filter fun p => p.2 = y)).card = (col A y).card := by
      intro y _
      refine Finset.card_bij' (i := fun p _ => p.1) (j := fun x _ => (x, y)) ?hi ?hj ?li ?ri
      · intro p hp
        obtain ⟨hpA, hpy⟩ := Finset.mem_filter.mp hp
        simp only [col, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hpy]
        exact hpA
      · intro x hx
        refine Finset.mem_filter.mpr ⟨mem_col.mp hx, rfl⟩
      · intro p hp
        obtain ⟨hpA, hpy⟩ := Finset.mem_filter.mp hp
        show (p.1, y) = p
        rw [Prod.ext_iff]
        exact ⟨rfl, hpy.symm⟩
      · intro x hx
        rfl
    have hf : A.card = ∑ y ∈ (univ : Finset (Fin b)), ((A.filter fun p => p.2 = y)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun x _ => Finset.mem_univ _)
    rw [hf]
    apply Finset.sum_congr rfl
    intro y hy
    exact hfib y hy

/-- 6a -/
theorem two_mul_card_le {a b : ℕ} (A : Finset (Fin a × Fin b)) :
    2 * A.card ≤ 3 * b + a.choose 2 + (rects A).card := by
  classical
    have h1 : ∑ y ∈ univ, 2 * (col A y).card = 2 * A.card := by
      rw [← Finset.mul_sum]
      rw [← card_eq_sum_col A]
    have h2 : ∑ y ∈ univ, 2 * (col A y).card ≤
        ∑ y ∈ univ, ((col A y).card.choose 2 + 3) :=
      Finset.sum_le_sum fun y _ => two_mul_le_choose_two_add_three (col A y).card
    have h3 : ∑ y ∈ univ, ((col A y).card.choose 2 + 3) =
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card + b * 3 := by
      have hsplit : ∑ y ∈ univ, ((col A y).card.choose 2 + 3) =
          (∑ y ∈ univ, (col A y).card.choose 2) +
            ∑ _y ∈ (univ : Finset (Fin b)), (3 : ℕ) := by
        rw [show (fun y => (col A y).card.choose 2 + 3)
              = (fun y => (col A y).card.choose 2) + fun _ => (3 : ℕ) from by ext; simp]
        exact Finset.sum_add_distrib
      rw [hsplit, sum_both_card_eq_sum_choose_col]
      have hconst : ∑ _y ∈ (univ : Finset (Fin b)), (3 : ℕ) = b * 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        simp
      rw [hconst]
    have h4 : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card ≤
        a.choose 2 + (rects A).card := by
      calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card
          ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
              ((both A P).card.choose 2 + 1) :=
            Finset.sum_le_sum fun P _ => le_choose_two_add_one (both A P).card
        _ = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card.choose 2
            + (powersetCard 2 (univ : Finset (Fin a))).card := by
              have hsplit : ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)),
                  ((both A P).card.choose 2 + 1) =
                    (∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card.choose 2) +
                      ∑ _P ∈ powersetCard 2 (univ : Finset (Fin a)), (1 : ℕ) := by
                rw [show (fun P => (both A P).card.choose 2 + 1)
                      = (fun P => (both A P).card.choose 2) + fun _ => (1 : ℕ) from by ext; simp]
                exact Finset.sum_add_distrib
              have hconst : ∑ _P ∈ powersetCard 2 (univ : Finset (Fin a)), (1 : ℕ) =
                  (powersetCard 2 (univ : Finset (Fin a))).card := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                simp
              rw [hsplit, hconst]
        _ = (rects A).card + (powersetCard 2 (univ : Finset (Fin a))).card := by
              rw [card_rects_eq_sum_choose_both]
        _ ≤ a.choose 2 + (rects A).card := by
            have hpow : (powersetCard 2 (univ : Finset (Fin a))).card = a.choose 2 := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            omega
    calc 2 * A.card = ∑ y ∈ univ, 2 * (col A y).card := h1.symm
      _ ≤ ∑ y ∈ univ, ((col A y).card.choose 2 + 3) := h2
      _ = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card + b * 3 := h3
      _ ≤ (a.choose 2 + (rects A).card) + b * 3 := by omega
      _ = 3 * b + a.choose 2 + (rects A).card := by ring

/-- A `Finset` of size two is `{x, y}` with `x < y`. Copied from `Three.lean`. -/
theorem exists_pair_of_card_two {n : ℕ} {T : Finset (Fin n)} (h : T.card = 2) :
    ∃ x y : Fin n, x < y ∧ T = {x, y} := by
  rw [Finset.card_eq_two] at h
  obtain ⟨x, y, hne, hT⟩ := h
  rcases lt_or_ge x y with hxlt | hyge
  · exact ⟨x, y, hxlt, hT⟩
  · refine ⟨y, x, ?_, ?_⟩
    · exact lt_of_le_of_ne hyge (fun hh => hne hh.symm)
    · rw [hT]; ext i; simp [or_comm]

/-- 6b, piece 1: two layers that share a full rectangle make a box. -/
theorem hasBox3_of_common {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) {k k' : Fin c}
    (hk : k < k') (R : Finset (Fin a) × Finset (Fin b))
    (h : R ∈ rects (lay S k)) (h' : R ∈ rects (lay S k')) : HasBox3 S := by
  rw [rects, Finset.mem_filter] at h h'
  obtain ⟨hprod, hsub⟩ := h
  obtain ⟨_, hsub'⟩ := h'
  have hx : R.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).1).2
  have hy : R.2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).2).2
  obtain ⟨x₁, x₂, hxlt, hRx⟩ := exists_pair_of_card_two hx
  obtain ⟨y₁, y₂, hylt, hRy⟩ := exists_pair_of_card_two hy
  have cell : ∀ i j (z : Fin c), (i, j, z) ∈ S ↔ (i, j) ∈ lay S z := by
    intro i j z
    rw [lay, Finset.mem_filter]
    simp
  refine ⟨x₁, x₂, y₁, y₂, k, k', hxlt, hylt, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [cell]
  all_goals
    first
      | refine hsub ?_; simp [Finset.mem_product, hRx, hRy]
      | refine hsub' ?_; simp [Finset.mem_product, hRx, hRy]

/-- 6b, piece 2 -/
theorem rects_disjoint {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c))
    (hS : ¬ HasBox3 S) {k k' : Fin c} (hk : k ≠ k') :
    Disjoint (rects (lay S k)) (rects (lay S k')) := by
  rw [Finset.disjoint_left]
  intro R hR hR'
  rcases lt_or_gt_of_ne hk with hk' | hk'
  · exact hS (hasBox3_of_common S hk' R hR hR')
  · exact hS (hasBox3_of_common S hk' R hR' hR)

/-- 6b, piece 3 -/
theorem sum_rects_le {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    ∑ k, (rects (lay S k)).card ≤ a.choose 2 * b.choose 2 := by
  have hpd : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint
      (fun k => rects (lay S k)) := by
    intro i _ j _ hij
    exact rects_disjoint S hS hij
  calc ∑ k, (rects (lay S k)).card
      = ((Finset.univ : Finset (Fin c)).biUnion (fun k => rects (lay S k))).card :=
        (Finset.card_biUnion hpd).symm
    _ ≤ (powersetCard 2 (Finset.univ : Finset (Fin a)) ×ˢ
          powersetCard 2 (Finset.univ : Finset (Fin b))).card := by
        refine Finset.card_le_card ?_
        intro R hR
        rw [Finset.mem_biUnion] at hR
        obtain ⟨k, _, hk⟩ := hR
        rw [rects, Finset.mem_filter] at hk
        exact hk.1
    _ = a.choose 2 * b.choose 2 := by
        simp only [Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- 6b, piece 4 -/
theorem card_eq_sum_lay {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) :
    S.card = ∑ k, (lay S k).card := by
  classical
    -- The fiber over `k` under the third projection has the same cardinality as layer `k`,
    -- via the bijection `(x, y) ↔ (x, (y, k))`.
    have hfib : ∀ k ∈ (Finset.univ : Finset (Fin c)),
        ((S.filter fun p => p.2.2 = k)).card = (lay S k).card := by
      intro k _
      refine Finset.card_bij' (i := fun p _ => (p.1, p.2.1)) (j := fun q _ => (q.1, (q.2, k)))
        ?hi ?hj ?li ?ri
      · intro p hp
        obtain ⟨hpS, hpk⟩ := Finset.mem_filter.mp hp
        simp only [lay, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hpk]
        exact hpS
      · intro q hq
        simp only [lay, Finset.mem_filter] at hq
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        simpa using hq.2
      · intro p hp
        obtain ⟨hpS, hpk⟩ := Finset.mem_filter.mp hp
        show ((p.1, p.2.1).1, (p.1, p.2.1).2, k) = p
        rw [Prod.ext_iff]
        exact ⟨rfl, Prod.ext rfl hpk.symm⟩
      · intro q hq
        rfl
    have hf : S.card = ∑ k ∈ (Finset.univ : Finset (Fin c)),
        ((S.filter fun p => p.2.2 = k)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := fun p : Fin a × Fin b × Fin c =>
        p.2.2) (fun x _ => Finset.mem_univ _)
    rw [hf]
    apply Finset.sum_congr rfl
    intro k hk
    exact hfib k hk

/-- 6b -/
theorem two_mul_card_le_of_not_hasBox3 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c))
    (hS : ¬ HasBox3 S) :
    2 * S.card ≤ c * (3 * b + a.choose 2) + a.choose 2 * b.choose 2 := by
  classical
    have h1 : 2 * S.card = ∑ k ∈ (Finset.univ : Finset (Fin c)), 2 * (lay S k).card := by
      rw [← Finset.mul_sum, ← card_eq_sum_lay S]
    calc 2 * S.card
        = ∑ k ∈ (Finset.univ : Finset (Fin c)), 2 * (lay S k).card := h1
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin c)),
            ((3 * b + a.choose 2) + (rects (lay S k)).card) := by
          apply Finset.sum_le_sum
          intro k _
          exact two_mul_card_le (lay S k)
      _ = (∑ _k ∈ (Finset.univ : Finset (Fin c)), (3 * b + a.choose 2)) +
            ∑ k ∈ (Finset.univ : Finset (Fin c)), (rects (lay S k)).card := by
          rw [show (fun k => (3 * b + a.choose 2) + (rects (lay S k)).card)
                = (fun _ => (3 * b + a.choose 2))
                  + fun k => (rects (lay S k)).card from by ext; simp]
          exact Finset.sum_add_distrib
      _ = c * (3 * b + a.choose 2) + ∑ k ∈ (Finset.univ : Finset (Fin c)),
            (rects (lay S k)).card := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ ≤ c * (3 * b + a.choose 2) + a.choose 2 * b.choose 2 :=
          Nat.add_le_add_left (sum_rects_le S hS) _

/-- 6c -/
theorem wit33_ok : ¬ HasBox3 wit33 ∧ wit33.card = 22 := by
  constructor
  · rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx, hy, hz, h⟩
    simp only [wit33, mem_filter, mem_univ, true_and] at h
    revert x₁ x₂ y₁ y₂ z₁ z₂
    decide
  · decide

set_option maxRecDepth 100000 in
/-- 6d -/
theorem wit44_ok : ¬ HasBox3 wit44 ∧ wit44.card = 90 := by
  constructor
  · rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx, hy, hz, h⟩
    simp only [wit44, mem_filter, mem_univ, true_and] at h
    revert x₁ x₂ y₁ y₂ z₁ z₂
    decide
  · decide

/-- 6e, piece 1: a box is a rectangle that is full in two layers. -/
theorem exists_common_of_hasBox3 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c))
    (h : HasBox3 S) : ∃ k k' : Fin c, k < k' ∧ ∃ R, R ∈ rects (lay S k) ∧ R ∈ rects (lay S k') := by
  obtain ⟨x₁, x₂, y₁, y₂, z₁, z₂, hxlt, hylt, hzlt,
    h11, h12, h21, h22, h31, h32, h41, h42⟩ := h
  have cell : ∀ i j (z : Fin c), (i, j) ∈ lay S z ↔ (i, j, z) ∈ S := by
    intro i j z
    rw [lay, Finset.mem_filter]
    simp
  have cardx : ({x₁, x₂} : Finset (Fin a)).card = 2 :=
    Finset.card_pair (ne_of_lt hxlt)
  have cardy : ({y₁, y₂} : Finset (Fin b)).card = 2 :=
    Finset.card_pair (ne_of_lt hylt)
  have memprod : (({x₁, x₂} : Finset (Fin a)), ({y₁, y₂} : Finset (Fin b))) ∈
      powersetCard 2 (univ : Finset (Fin a)) ×ˢ
        powersetCard 2 (univ : Finset (Fin b)) := by
    rw [Finset.mem_product]
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cardx⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cardy⟩⟩
  have sub1 : ∀ p ∈ ({x₁, x₂} : Finset (Fin a)) ×ˢ
      ({y₁, y₂} : Finset (Fin b)), p ∈ lay S z₁ := by
    intro ⟨x, y⟩ hp
    rw [cell]
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact h11 | exact h21 | exact h31 | exact h41
  have sub2 : ∀ p ∈ ({x₁, x₂} : Finset (Fin a)) ×ˢ
      ({y₁, y₂} : Finset (Fin b)), p ∈ lay S z₂ := by
    intro ⟨x, y⟩ hp
    rw [cell]
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact h12 | exact h22 | exact h32 | exact h42
  refine ⟨z₁, z₂, hzlt, ({x₁, x₂}, {y₁, y₂}), ?_, ?_⟩
  · rw [rects, Finset.mem_filter]
    exact ⟨memprod, sub1⟩
  · rw [rects, Finset.mem_filter]
    exact ⟨memprod, sub2⟩

/-- `S` with `d` extra layers on top, each a copy of `A`. -/
def addLay {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (A : Finset (Fin a × Fin b)) (d : ℕ) :
    Finset (Fin a × Fin b × Fin (c + d)) :=
  univ.filter (fun p => if h : p.2.2.val < c then (p.1, p.2.1, (⟨p.2.2.val, h⟩ : Fin c)) ∈ S
    else (p.1, p.2.1) ∈ A)

/-- 6e, piece 2 -/
theorem lay_addLay_lt {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (A : Finset (Fin a × Fin b))
    (d : ℕ) (k : Fin (c + d)) (h : k.val < c) : lay (addLay S A d) k = lay S ⟨k.val, h⟩ := by
  ext p
  simp only [lay, addLay, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_pos h]

/-- 6e, piece 3 -/
theorem lay_addLay_ge {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (A : Finset (Fin a × Fin b))
    (d : ℕ) (k : Fin (c + d)) (h : c ≤ k.val) : lay (addLay S A d) k = A := by
  ext p
  simp only [lay, addLay, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dif_neg (Nat.not_lt.mpr h)]

/-- 6e, piece 4 -/
theorem addLay_noBox {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    (A : Finset (Fin a × Fin b)) (hA : rects A = ∅) (d : ℕ) : ¬ HasBox3 (addLay S A d) := by
  intro hB
  obtain ⟨k, k', hkk', R, hR1, hR2⟩ := exists_common_of_hasBox3 _ hB
  rcases lt_or_ge k'.val c with hc' | hc'
  · have hk : k.val < c := Nat.lt_trans hkk' hc'
    rw [lay_addLay_lt S A d k hk] at hR1
    rw [lay_addLay_lt S A d k' hc'] at hR2
    exact hS (hasBox3_of_common S (Fin.mk_lt_mk.mpr hkk') R hR1 hR2)
  · rw [lay_addLay_ge S A d k' hc'] at hR2
    rw [hA] at hR2
    exact Finset.notMem_empty R hR2

/-- 6e, piece 5 -/
theorem card_addLay {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) (A : Finset (Fin a × Fin b))
    (d : ℕ) : (addLay S A d).card = S.card + d * A.card := by
  rw [card_eq_sum_lay (addLay S A d), card_eq_sum_lay S, Fin.sum_univ_add]
  have h1 : ∑ i : Fin c, (lay (addLay S A d) (Fin.castAdd d i)).card = ∑ i : Fin c, (lay S i).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show lay (addLay S A d) (Fin.castAdd d i) = lay S ⟨i.val, i.isLt⟩ from
      lay_addLay_lt S A d (Fin.castAdd d i) (by simp), Fin.eta]
  have h2 : ∑ j : Fin d, (lay (addLay S A d) (Fin.natAdd c j)).card = ∑ _j : Fin d, A.card := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lay_addLay_ge S A d (Fin.natAdd c j) (by simp)]
  rw [h1, h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

/-- 6e -/
theorem add_layers {a b c : ℕ} {n : ℕ} (hn : n ∈ Sizes3 a b c) (A : Finset (Fin a × Fin b))
    (hA : rects A = ∅) (d : ℕ) : n + d * A.card ∈ Sizes3 a b (c + d) := by
  obtain ⟨S, hS, hScard⟩ := hn
  refine ⟨addLay S A d, addLay_noBox S hS A hA d, ?_⟩
  rw [card_addLay, ← hScard]

/-- Six cells of a 3 × 3 grid with no full rectangle. -/
def base33 : Finset (Fin 3 × Fin 3) := {(0,0),(0,1),(1,1),(1,2),(2,0),(2,2)}

/-- Nine cells of a 4 × 4 grid with no full rectangle. -/
def base44 : Finset (Fin 4 × Fin 4) := {(0,0),(0,1),(0,2),(1,0),(1,3),(2,1),(2,3),(3,2),(3,3)}

theorem base33_ok : rects base33 = ∅ ∧ base33.card = 6 := by constructor <;> decide

set_option maxRecDepth 100000 in
theorem base44_ok : rects base44 = ∅ ∧ base44.card = 9 := by constructor <;> decide

/-- 6f -/
theorem sizes3_3_3 (c : ℕ) (hc : 3 ≤ c) : IsGreatest (Sizes3 3 3 c) (6 * c + 4) := by
  constructor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    have hmem : (22 + d * base33.card) ∈ Sizes3 3 3 (3 + d) :=
      add_layers ⟨wit33, wit33_ok.1, wit33_ok.2⟩ base33 base33_ok.1 d
    rw [base33_ok.2] at hmem
    convert hmem using 1
    omega
  · rintro n ⟨S, hS, rfl⟩
    have h := two_mul_card_le_of_not_hasBox3 S hS
    have hc2 : Nat.choose 3 2 = 3 := by decide
    rw [hc2] at h
    omega

/-- 6g -/
theorem sizes3_4_4 (c : ℕ) (hc : 8 ≤ c) : IsGreatest (Sizes3 4 4 c) (9 * c + 18) := by
  constructor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    have hmem : (90 + d * base44.card) ∈ Sizes3 4 4 (8 + d) :=
      add_layers ⟨wit44, wit44_ok.1, wit44_ok.2⟩ base44 base44_ok.1 d
    rw [base44_ok.2] at hmem
    convert hmem using 1; omega
  · rintro n ⟨S, hS, rfl⟩
    have h := two_mul_card_le_of_not_hasBox3 S hS
    have hc2 : Nat.choose 4 2 = 6 := by decide
    rw [hc2] at h
    omega

end TallBox.Small
