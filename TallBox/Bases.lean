import TallBox.Small

open Finset TallBox.Small

namespace TallBox.Bases

/-- Are the four corners of the rectangle `x₁, x₂` by `y₁, y₂` filled in layer `m`? -/
def corners (b x₁ x₂ y₁ y₂ m : ℕ) : Bool :=
  m.testBit (b * x₁ + y₁) && m.testBit (b * x₁ + y₂) && m.testBit (b * x₂ + y₁) &&
    m.testBit (b * x₂ + y₂)

/-- At most one member of the list satisfies `p`. -/
def atMostOne (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | m :: t => if p m then t.all (fun m' => !p m') else atMostOne p t

/-- No rectangle is full in two layers of the list. -/
def goodList (a b : ℕ) (L : List ℕ) : Bool :=
  (List.range a).all fun x₂ => (List.range x₂).all fun x₁ =>
    (List.range b).all fun y₂ => (List.range y₂).all fun y₁ => atMostOne (corners b x₁ x₂ y₁ y₂) L

/-- The number of cells of one layer. -/
def cells (a b m : ℕ) : ℕ := (List.range (a * b)).countP (fun i => m.testBit i)

/-- The block whose layers are the numbers in `L`. -/
def ofList (a b : ℕ) (L : List ℕ) : Finset (Fin a × Fin b × Fin L.length) :=
  univ.filter (fun p => (L.get p.2.2).testBit (b * p.1.val + p.2.1.val) = true)

/-- The cells of one layer given as a number. -/
def layerSet (a b m : ℕ) : Finset (Fin a × Fin b) :=
  univ.filter (fun p => m.testBit (b * p.1.val + p.2.val) = true)

/-- Number fact: `3 * k ≤ C(k, 2) + 6` for every natural number. -/
theorem three_mul_le_choose_two_add_six (k : ℕ) :
    3 * k ≤ k.choose 2 + 6 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | (m + 3) =>
      rcases m with _ | j
      · decide
      have h1 : (j + 4).choose 2 = ((j + 4) - 1).choose 1 + ((j + 4) - 1).choose 2 :=
        Nat.choose_succ_right (j + 4) 1 (by omega)
      rw [h1]
      have h2 : (j + 4) - 1 = j + 3 := by omega
      rw [h2, Nat.choose_one_right]
      have hih : 3 * (j + 3) ≤ (j + 3).choose 2 + 6 := ih (j + 3) (by omega)
      omega

/-- 7a -/
theorem three_mul_card_le {a b : ℕ} (A : Finset (Fin a × Fin b)) :
    3 * A.card ≤ 6 * b + a.choose 2 + (rects A).card := by
  classical
    have h1 : ∑ y ∈ univ, 3 * (col A y).card = 3 * A.card := by
      rw [← Finset.mul_sum]
      rw [← card_eq_sum_col A]
    have h2 : ∑ y ∈ univ, 3 * (col A y).card ≤
        ∑ y ∈ univ, ((col A y).card.choose 2 + 6) :=
      Finset.sum_le_sum fun y _ => three_mul_le_choose_two_add_six (col A y).card
    have h3 : ∑ y ∈ univ, ((col A y).card.choose 2 + 6) =
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card + b * 6 := by
      have hsplit : ∑ y ∈ univ, ((col A y).card.choose 2 + 6) =
          (∑ y ∈ univ, (col A y).card.choose 2) +
            ∑ _y ∈ (univ : Finset (Fin b)), (6 : ℕ) := by
        rw [show (fun y => (col A y).card.choose 2 + 6)
              = (fun y => (col A y).card.choose 2) + fun _ => (6 : ℕ) from by ext; simp]
        exact Finset.sum_add_distrib
      rw [hsplit, sum_both_card_eq_sum_choose_col]
      have hconst : ∑ _y ∈ (univ : Finset (Fin b)), (6 : ℕ) = b * 6 := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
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
                rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
              rw [hsplit, hconst]
        _ = (rects A).card + (powersetCard 2 (univ : Finset (Fin a))).card := by
              rw [card_rects_eq_sum_choose_both]
        _ ≤ a.choose 2 + (rects A).card := by
            have hpow : (powersetCard 2 (univ : Finset (Fin a))).card = a.choose 2 := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            omega
    calc 3 * A.card = ∑ y ∈ univ, 3 * (col A y).card := h1.symm
      _ ≤ ∑ y ∈ univ, ((col A y).card.choose 2 + 6) := h2
      _ = ∑ P ∈ powersetCard 2 (univ : Finset (Fin a)), (both A P).card + b * 6 := h3
      _ ≤ (a.choose 2 + (rects A).card) + b * 6 := by omega
      _ = 6 * b + a.choose 2 + (rects A).card := by ring

/-- 7b -/
theorem three_mul_card_le_of_not_hasBox3 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c))
    (hS : ¬ HasBox3 S) :
    3 * S.card ≤ c * (6 * b + a.choose 2) + a.choose 2 * b.choose 2 := by
  classical
    have h1 : 3 * S.card = ∑ k ∈ (Finset.univ : Finset (Fin c)), 3 * (lay S k).card := by
      rw [← Finset.mul_sum, ← card_eq_sum_lay S]
    calc 3 * S.card
        = ∑ k ∈ (Finset.univ : Finset (Fin c)), 3 * (lay S k).card := h1
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin c)),
            ((6 * b + a.choose 2) + (rects (lay S k)).card) := by
          apply Finset.sum_le_sum
          intro k _
          exact three_mul_card_le (lay S k)
      _ = (∑ _k ∈ (Finset.univ : Finset (Fin c)), (6 * b + a.choose 2)) +
            ∑ k ∈ (Finset.univ : Finset (Fin c)), (rects (lay S k)).card := by
          rw [show (fun k => (6 * b + a.choose 2) + (rects (lay S k)).card)
                = (fun _ => (6 * b + a.choose 2))
                  + fun k => (rects (lay S k)).card from by ext; simp]
          exact Finset.sum_add_distrib
      _ = c * (6 * b + a.choose 2) + ∑ k ∈ (Finset.univ : Finset (Fin c)),
            (rects (lay S k)).card := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ ≤ c * (6 * b + a.choose 2) + a.choose 2 * b.choose 2 :=
          Nat.add_le_add_left (sum_rects_le S hS) _

/-- Helper for 7c: `atMostOne` forbids two true positions, by induction on the list. -/
theorem atMostOne_spec_aux (p : ℕ → Bool) : ∀ (t : List ℕ), atMostOne p t = true →
    ∀ (i j : Fin t.length), i < j → p (t.get i) = true → p (t.get j) = true → False := by
  intro t
  induction t with
  | nil => intro _ i j hij hi hj; exact Fin.elim0 i
  | cons m t ih =>
    intro h i j hij hi hj
    unfold atMostOne at h
    split at h
    case isTrue hpm =>
      -- `p m = true`: every tail element must fail.
      have hall : ∀ x ∈ t, (!p x) = true := by
        rw [List.all_eq_true] at h
        exact h
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · -- i is the head; j must be in the tail.
        rcases Fin.eq_zero_or_eq_succ j with hl | ⟨j', rfl⟩
        · subst hl
          exact Nat.lt_irrefl _ (Fin.lt_def.mp hij)
        · have hgoal : p (t.get j') = true := by simpa using hj
          have hnx := hall (t.get j') (List.get_mem _ _)
          rw [Bool.not, hgoal] at hnx
          exact Bool.noConfusion hnx
      · -- any successor index contradicts `hall` directly.
        have hi' : p (t.get i') = true := by simpa using hi
        have hnx := hall (t.get i') (List.get_mem _ _)
        rw [Bool.not, hi'] at hnx
        exact Bool.noConfusion hnx
    case isFalse hpm =>
      -- `p m = false`: i cannot be 0.
      have him : p m = false := Bool.not_eq_true _ |>.mp hpm
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have hi0 : p m = true := by simpa using hi
        exact Bool.noConfusion (him ▸ hi0)
      · rcases Fin.eq_zero_or_eq_succ j with hl | ⟨j', rfl⟩
        · subst hl
          exact Nat.not_lt_zero _ (Fin.lt_def.mp hij)
        · have hi' : p (t.get i') = true := by simpa using hi
          have hj' : p (t.get j') = true := by simpa using hj
          exact ih h i' j' (Fin.succ_lt_succ_iff.mp hij) hi' hj'

/-- 7c -/
theorem atMostOne_spec (p : ℕ → Bool) (L : List ℕ) (h : atMostOne p L = true)
    (i j : Fin L.length) (hij : i < j) (hi : p (L.get i) = true) (hj : p (L.get j) = true) :
    False :=
  atMostOne_spec_aux p L h i j hij hi hj

/-- 7d -/
theorem ofList_noBox (a b : ℕ) (L : List ℕ) (h : goodList a b L = true) :
    ¬ HasBox3 (ofList a b L) := by
  rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hxlt, hylt, hzlt,
    h11, h12, h13, h14, h21, h22, h31, h32⟩
  have e11 : (L.get z₁).testBit (b * x₁.val + y₁.val) = true := (Finset.mem_filter.mp h11).2
  have e13 : (L.get z₁).testBit (b * x₁.val + y₂.val) = true := (Finset.mem_filter.mp h13).2
  have e21 : (L.get z₁).testBit (b * x₂.val + y₁.val) = true := (Finset.mem_filter.mp h21).2
  have e31 : (L.get z₁).testBit (b * x₂.val + y₂.val) = true := (Finset.mem_filter.mp h31).2
  have e12 : (L.get z₂).testBit (b * x₁.val + y₁.val) = true := (Finset.mem_filter.mp h12).2
  have e14 : (L.get z₂).testBit (b * x₁.val + y₂.val) = true := (Finset.mem_filter.mp h14).2
  have e22 : (L.get z₂).testBit (b * x₂.val + y₁.val) = true := (Finset.mem_filter.mp h22).2
  have e32 : (L.get z₂).testBit (b * x₂.val + y₂.val) = true := (Finset.mem_filter.mp h32).2
  have hg : atMostOne (corners b x₁ x₂ y₁ y₂) L = true := by
    simp only [goodList, List.all_eq_true] at h ⊢
    exact h x₂.val (List.mem_range.mpr x₂.isLt) x₁.val (List.mem_range.mpr hxlt)
      y₂.val (List.mem_range.mpr y₂.isLt) y₁.val (List.mem_range.mpr hylt)
  have hc1 : corners b x₁ x₂ y₁ y₂ (L.get z₁) = true := by
    simp only [corners, e11, e13, e21, e31]; decide
  have hc2 : corners b x₁ x₂ y₁ y₂ (L.get z₂) = true := by
    simp only [corners, e12, e14, e22, e32]; decide
  exact atMostOne_spec _ L hg z₁ z₂ hzlt hc1 hc2

/-- Helper for 7e: countP over range equals filter-card. -/
theorem range_countP_eq (q : ℕ → Bool) : ∀ n : ℕ,
    (List.range n).countP q = ((Finset.range n).filter (fun i => q i = true)).card := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    rw [h1, List.countP_append, List.countP_singleton, ih, Finset.range_add_one,
        Finset.filter_insert]
    by_cases hqn : q n = true
    · have e1 : (if q n = true then 1 else 0) = 1 := if_pos hqn
      rw [e1]
      have e2 : (if q n = true then insert n ((range n).filter fun i => q i = true)
          else (range n).filter fun i => q i = true)
        = insert n ((range n).filter fun i => q i = true) := if_pos hqn
      have hnin : n ∉ (Finset.range n).filter fun i => q i = true := by
        intro hh
        exact absurd (Finset.mem_range.mp ((Finset.mem_filter.mp hh).1))
          (Nat.not_lt.mpr (Nat.le_refl n))
      rw [e2, Finset.card_insert_of_notMem hnin, Nat.add_zero]
    · have e1 : (if q n = true then 1 else 0) = 0 := if_neg hqn
      rw [e1]
      have e2 : (if q n = true then insert n ((range n).filter fun i => q i = true)
          else (range n).filter fun i => q i = true)
        = (range n).filter fun i => q i = true := if_neg hqn
      rw [e2, Nat.add_zero]

/-- 7e -/
theorem card_layerSet (a b m : ℕ) : (layerSet a b m).card = cells a b m := by
  have hcells : cells a b m = ((Finset.range (a * b)).filter fun i => m.testBit i = true).card := by
    show (List.range (a * b)).countP (fun i => m.testBit i) = _
    exact range_countP_eq (fun i => m.testBit i) (a * b)
  rw [hcells]
  have key : ∀ p : Fin a × Fin b,
      m.testBit ((finProdFinEquiv p).val) = true ↔
      m.testBit (b * p.1.val + p.2.val) = true := by
    intro p
    have hv : (finProdFinEquiv p).val = p.2.val + b * p.1.val := rfl
    rw [hv, Nat.add_comm]
  refine Finset.card_bij' (fun (p : Fin a × Fin b) _ => (finProdFinEquiv p).val)
    (fun (i : ℕ) hi => finProdFinEquiv.symm ⟨i, Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hpm : m.testBit ((finProdFinEquiv p).val) = true :=
      (key p).mpr ((Finset.mem_filter.mp hp).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (finProdFinEquiv p).isLt, hpm⟩
  · intro i hi
    have him : m.testBit i = true := (Finset.mem_filter.mp hi).2
    show finProdFinEquiv.symm ⟨i, Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)⟩ ∈ layerSet a b m
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlt : i < a * b := Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)
    have him' : m.testBit ((finProdFinEquiv (finProdFinEquiv.symm ⟨i, hlt⟩)).val) = true := by
      rw [Equiv.apply_symm_apply finProdFinEquiv]
      exact him
    exact (key (finProdFinEquiv.symm ⟨i, hlt⟩)).mp him'
  · intro p hp
    show finProdFinEquiv.symm ⟨(finProdFinEquiv p).val, _⟩ = p
    exact Equiv.symm_apply_apply finProdFinEquiv p
  · intro i hi
    have hlt : i < a * b := Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)
    show (finProdFinEquiv (finProdFinEquiv.symm ⟨i, hlt⟩)).val = i
    rw [Equiv.apply_symm_apply]

/-- 7f -/
theorem card_ofList (a b : ℕ) (L : List ℕ) :
    (ofList a b L).card = (L.map (cells a b)).sum := by
  calc (ofList a b L).card
      = ∑ k : Fin L.length, (lay (ofList a b L) k).card := card_eq_sum_lay _
    _ = ∑ k : Fin L.length, cells a b (L.get k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hl : lay (ofList a b L) k = layerSet a b (L.get k) := by
          ext ⟨x, y⟩
          simp only [lay, ofList, layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hl, card_layerSet a b (L.get k)]
    _ = (L.map (cells a b)).sum := by
        have hget : ∑ k : Fin L.length, cells a b (L.get k)
            = ∑ i : Fin L.length, (fun j => cells a b j) L[i.1] := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact congrArg (cells a b) List.get_eq_getElem
        rw [hget]
        exact Fin.sum_univ_fun_getElem L (fun j => cells a b j)

/-- 7g: a layer without a full rectangle; the check uses two copies of the layer. -/
theorem rects_layerSet (a b m : ℕ) (h : goodList a b [m, m] = true) :
    rects (layerSet a b m) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro R hR
  have hl0 : lay (ofList a b [m, m]) ((⟨0, Nat.zero_lt_two⟩ : Fin 2)) = layerSet a b m := by
    ext ⟨x, y⟩
    simp only [lay, ofList, layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hl1 : lay (ofList a b [m, m]) ((⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ : Fin 2))
      = layerSet a b m := by
    ext ⟨x, y⟩
    simp only [lay, ofList, layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hklt : (⟨0, Nat.zero_lt_two⟩ : Fin 2) < ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by decide
  have hb : HasBox3 (ofList a b [m, m]) :=
    hasBox3_of_common _ hklt R (hl0 ▸ hR) (hl1 ▸ hR)
  exact ofList_noBox a b [m, m] h hb

/-- 7h -/
theorem mem_sizes3_of_lists (a b : ℕ) (L : List ℕ) (m : ℕ) (hL : goodList a b L = true)
    (hm : goodList a b [m, m] = true) (d : ℕ) :
    (L.map (cells a b)).sum + d * cells a b m ∈ Sizes3 a b (L.length + d) := by
  have hn : (L.map (cells a b)).sum ∈ Sizes3 a b L.length :=
    ⟨ofList a b L, ofList_noBox a b L hL, card_ofList a b L⟩
  have hA : rects (layerSet a b m) = ∅ := rects_layerSet a b m hm
  have h := add_layers hn (layerSet a b m) hA d
  rw [card_layerSet] at h
  exact h

/-- 40 layers of a 4 × 6 base; bit `6 * x + y` of a number is cell `(x, y)`. -/
def layers46 : List ℕ :=
  [6976636, 5693689, 3129779, 6001447, 3618350, 10809111, 13225551, 9805022, 11090397,
    13663131, 13414844, 10314553, 12113459, 15836263, 15028462, 5728858, 3071125, 6007115,
    3627670, 6995213, 11237129, 13825618, 11003077, 13357514, 9941908, 2006708, 3878249,
    7494386, 6729125, 5196650, 2042716, 3825305, 7515475, 6769351, 5152142, 7214446, 6169340,
    4081081, 8029043, 7800487]

/-- One 4 × 6 layer with 12 cells and no full rectangle. -/
def free46 : ℕ := 13805127

/-- 70 layers of a 5 × 6 base; bit `6 * x + y` of a number is cell `(x, y)`. -/
def layers56 : List ℕ :=
  [643207900, 197748332, 624246294, 438244202, 244165909, 175192493, 421449364, 249778771,
    833429980, 907339363, 244221621, 650205916, 556754540, 380976674, 975116557, 624519833,
    473384170, 446987545, 842699989, 482898661, 881670797, 639583913, 245718188, 841899548,
    380311141, 345704173, 746946185, 574575800, 514612324, 908737053, 383043178, 727792909,
    287217334, 248077123, 623878556, 684775331, 694802864, 359581810, 400697675, 831694223,
    900866459, 949011947, 677445041, 293263600, 501901379, 825539000, 442158179, 232929685,
    832226010, 752969059, 482796115, 603005401, 957670630, 175143731, 423332308, 222776995,
    61299098, 850314566, 920695589, 827951789, 372184876, 378379789, 642717325, 126703276,
    640507406, 741312855, 382116856, 600960077, 695613094, 463035186]

/-- One 5 × 6 layer with 14 cells and no full rectangle. -/
def free56 : ℕ := 710611779

/-- 69 layers of a 6 × 7 base; bit `7 * x + y` of a number is cell `(x, y)`. -/
def layers67 : List ℕ :=
  [952495618119, 3889744716685, 1799009454552, 503123355321, 1505531239122, 3041705783861,
    980835503527, 2331197147096, 3069438195757, 3414197455564, 1024513861814, 3508353764171,
    679303801656, 2633701612555, 1496766092822, 2468058911472, 3175472100402, 1431252574878,
    3529445005993, 3896771267910, 1313227318009, 1693856103764, 452752765816, 1297658117150,
    2452987080296, 1517884828714, 1290423504490, 2861997426489, 398572477809, 2803855471907,
    1226779007829, 3990860034520, 1311528695835, 1587942042676, 1873473705164, 1358943123485,
    1964820378200, 1576735663388, 2866547427041, 510138043602, 3069067440718, 902988720812,
    4133260517814, 762781456114, 3335941153590, 2386961242578, 3439777340777, 2621565704915,
    1740613547587, 731103833446, 3399513200197, 3046582556302, 3662859802790, 666939995278,
    2599632340634, 402823418594, 248137819350, 2568686725944, 2823356467000, 3166282428741,
    1950748937041, 2316833541324, 672825762544, 2893022399457, 2637497144725, 1209789679281,
    1209814584009, 2381903045918, 3338556087622]

/-- One 6 × 7 layer with 18 cells and no full rectangle. -/
def free67 : ℕ := 973494964883

/-- 21 layers of a 7 × 7 base; bit `7 * x + y` of a number is cell `(x, y)`. -/
def layers77 : List ℕ :=
  [103759402135086, 333354544600855, 448135202311115, 503360600270309, 253862144570098,
    406207159957817, 203120759839964, 103133902100338, 253290540153111, 333041794583481,
    408103200087243, 445813896406492, 206233444478565, 502183035876014, 463142942730042,
    172551560207721, 131551523157159, 513046314898333, 367733710114548, 345068760693331,
    258705001884110]

/-- One 7 × 7 layer with 21 cells and no full rectangle. -/
def free77 : ℕ := 231331860073607

set_option maxRecDepth 1000000 in
theorem check46 : layers46.length = 40 ∧ goodList 4 6 layers46 = true ∧
    (layers46.map (cells 4 6)).sum = 525 ∧ goodList 4 6 [free46, free46] = true ∧
    cells 4 6 free46 = 12 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem check56 : layers56.length = 70 ∧ goodList 5 6 layers56 = true ∧
    (layers56.map (cells 5 6)).sum = 1055 ∧ goodList 5 6 [free56, free56] = true ∧
    cells 5 6 free56 = 14 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem check67 : layers67.length = 69 ∧ goodList 6 7 layers67 = true ∧
    (layers67.map (cells 6 7)).sum = 1399 ∧ goodList 6 7 [free67, free67] = true ∧
    cells 6 7 free67 = 18 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem check77 : layers77.length = 21 ∧ goodList 7 7 layers77 = true ∧
    (layers77.map (cells 7 7)).sum = 588 ∧ goodList 7 7 [free77, free77] = true ∧
    cells 7 7 free77 = 21 := by decide +kernel

theorem sizes3_4_6 (c : ℕ) (hc : 40 ≤ c) : IsGreatest (Sizes3 4 6 c) (12 * c + 45) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := check46
  have h := mem_sizes3_of_lists 4 6 layers46 free46 h2 h4 d
  rw [h1, h3, h5] at h
  refine ⟨by convert h using 1; omega, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have := two_mul_card_le_of_not_hasBox3 S hS
  have e1 : Nat.choose 4 2 = 6 := by decide
  have e2 : Nat.choose 6 2 = 15 := by decide
  rw [e1, e2] at this
  omega

theorem sizes3_5_6 (c : ℕ) (hc : 70 ≤ c) : IsGreatest (Sizes3 5 6 c) (14 * c + 75) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := check56
  have h := mem_sizes3_of_lists 5 6 layers56 free56 h2 h4 d
  rw [h1, h3, h5] at h
  refine ⟨by convert h using 1; omega, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have := two_mul_card_le_of_not_hasBox3 S hS
  have e1 : Nat.choose 5 2 = 10 := by decide
  have e2 : Nat.choose 6 2 = 15 := by decide
  rw [e1, e2] at this
  omega

theorem sizes3_6_7 (c : ℕ) (hc : 69 ≤ c) : IsGreatest (Sizes3 6 7 c) (18 * c + 157) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := check67
  have h := mem_sizes3_of_lists 6 7 layers67 free67 h2 h4 d
  rw [h1, h3, h5] at h
  refine ⟨by convert h using 1; omega, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have := two_mul_card_le_of_not_hasBox3 S hS
  have e1 : Nat.choose 6 2 = 15 := by decide
  have e2 : Nat.choose 7 2 = 21 := by decide
  rw [e1, e2] at this
  omega

theorem sizes3_7_7 (c : ℕ) (hc : 21 ≤ c) : IsGreatest (Sizes3 7 7 c) (21 * c + 147) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := check77
  have h := mem_sizes3_of_lists 7 7 layers77 free77 h2 h4 d
  rw [h1, h3, h5] at h
  refine ⟨by convert h using 1; omega, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have := three_mul_card_le_of_not_hasBox3 S hS
  have e1 : Nat.choose 7 2 = 21 := by decide
  rw [e1] at this
  omega

end TallBox.Bases
