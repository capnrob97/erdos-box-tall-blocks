import TallBox.Bases

open Finset TallBox.Small TallBox.Bases

namespace TallBox.Six

theorem two_lt_choose_two_add_three_of_ge {n : ℕ} (h7 : 7 ≤ n) :
    2 * n < n.choose 2 + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | 5 => omega
    | 6 => omega
    | 7 => decide
    | (m + 8) =>
      have h1 : (m + 8).choose 2 = ((m + 8) - 1).choose 1 + ((m + 8) - 1).choose 2 :=
        Nat.choose_succ_right (m + 8) 1 (by omega)
      rw [h1, show (m + 8) - 1 = m + 7 from by omega] at *
      have h2 : (m + 7).choose 1 = m + 7 := Nat.choose_one_right _
      rw [h2]
      have hih := ih (m + 7) (by omega)
      omega

theorem lt_choose_two_add_one_of_ge {d : ℕ} (h3 : 3 ≤ d) : d < d.choose 2 + 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => decide
    | (m + 4) =>
      have h1 : (m + 4).choose 2 = ((m + 4) - 1).choose 1 + ((m + 4) - 1).choose 2 :=
        Nat.choose_succ_right (m + 4) 1 (by omega)
      rw [h1, show (m + 4) - 1 = m + 3 from by omega] at *
      have h2 : (m + 3).choose 1 = m + 3 := Nat.choose_one_right _
      rw [h2]
      have hih := ih (m + 3) (by omega)
      omega

theorem eq_two_mul_choose_add_three_imp {k : ℕ} (h : 2 * k = k.choose 2 + 3) :
    k = 2 ∨ k = 3 := by
  have hk6 : k ≤ 6 := by
    rcases Nat.lt_or_ge k 7 with hlt | hge
    · omega
    · exfalso
      exact Nat.not_le_of_lt (two_lt_choose_two_add_three_of_ge hge) (by omega)
  interval_cases k <;> simp [Nat.choose] at h ⊢

theorem eq_d_choose_add_one_imp {d : ℕ} (h : d = d.choose 2 + 1) : d = 1 ∨ d = 2 := by
  have hd2 : d ≤ 2 := by
    rcases Nat.lt_or_ge d 3 with hlt | hge
    · omega
    · exfalso
      exact Nat.not_le_of_lt (lt_choose_two_add_one_of_ge hge) (by omega)
  interval_cases d <;> simp [Nat.choose] at h ⊢

theorem exists_sum_one {α : Type*} {s : Finset α} {f : α → ℕ} (h : ∑ i ∈ s, f i = 1) :
    ∃ i₀ ∈ s, f i₀ = 1 ∧ ∀ i ∈ s, i ≠ i₀ → f i = 0 := by
  classical
  obtain ⟨i₀, hi₀, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := f)
    (show ∑ i ∈ s, f i ≠ 0 from by omega)
  have h1 : f i₀ + ∑ i ∈ s.erase i₀, f i = 1 := by
    rw [Finset.add_sum_erase _ _ hi₀]; exact h
  have hrw : ∀ x ∈ s.erase i₀, f x = 0 := by
    rw [← Finset.sum_eq_zero_iff]
    omega
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · omega
  · intro i hi hin
    exact hrw i (Finset.mem_erase.mpr ⟨hin, hi⟩)

/-- T = ∑ y, C(col A y) 2 equals 16 when |A| = 17 and one rectangle. -/
theorem tight_T_eq_sixteen {A : Finset (Fin 6 × Fin 6)} (h17 : A.card = 17)
    (h1 : (rects A).card = 1) :
    ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card.choose 2 = 16 := by
  have hsum : ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card = 17 := by
    rw [← card_eq_sum_col]; exact h17
  have hpairs : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)),
      ((both A P).card.choose 2) = 1 := by
    rw [← card_rects_eq_sum_choose_both]; exact h1
  have hge : 34 ≤ ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card.choose 2 + 18 := by
    calc 34 = 2 * ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card := by omega
      _ = ∑ y ∈ (univ : Finset (Fin 6)), 2 * (col A y).card := by rw [← Finset.mul_sum]
      _ ≤ ∑ y ∈ (univ : Finset (Fin 6)), ((col A y).card.choose 2 + 3) :=
          Finset.sum_le_sum fun y _ => two_mul_le_choose_two_add_three _
      _ = ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card.choose 2 + 18 := by
            rw [show (fun y => (col A y).card.choose 2 + 3)
                  = (fun y => (col A y).card.choose 2) + fun _ => 3 from by ext; simp]
            exact Finset.sum_add_distrib
  have hle : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card ≤ 16 := by
    calc ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card
        ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), ((both A P).card.choose 2 + 1) :=
            Finset.sum_le_sum fun P _ => le_choose_two_add_one _
      _ = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card.choose 2 + 15 := by
            rw [show (fun P => (both A P).card.choose 2 + 1)
                  = (fun P => (both A P).card.choose 2) + fun _ => 1 from by ext; simp]
            exact Finset.sum_add_distrib
      _ = 16 := by omega
  have hT : ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card.choose 2 ≤ 16 := by
    rw [← sum_both_card_eq_sum_choose_col]
    exact hle
  omega

/-- 8a: in a 6 × 6 grid with 17 cells and exactly one full rectangle, every column has 2 or 3
cells, and every two rows share 1 or 2 columns. -/
theorem tight (A : Finset (Fin 6 × Fin 6)) (h17 : A.card = 17) (h1 : (rects A).card = 1) :
    (∀ y, (col A y).card = 2 ∨ (col A y).card = 3) ∧
    (∀ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card = 1 ∨ (both A P).card = 2) := by
  constructor
  · -- column part: pointwise 2 * k_y = C(k_y, 2) + 3 for every y
    have hsum2 : ∑ y ∈ (univ : Finset (Fin 6)), 2 * (col A y).card = 34 := by
      calc ∑ y ∈ (univ : Finset (Fin 6)), 2 * (col A y).card
          = 2 * ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card := by rw [← Finset.mul_sum]
        _ = 2 * A.card := by rw [card_eq_sum_col]
        _ = 34 := by rw [h17]
    have hsumg : ∑ y ∈ (univ : Finset (Fin 6)), ((col A y).card.choose 2 + 3) = 34 := by
      calc ∑ y ∈ (univ : Finset (Fin 6)), ((col A y).card.choose 2 + 3)
          = ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card.choose 2 + 18 := by
            rw [show (fun y => (col A y).card.choose 2 + 3)
                  = (fun y => (col A y).card.choose 2) + fun _ => 3 from by ext; simp]
            exact Finset.sum_add_distrib
        _ = 16 + 18 := by rw [tight_T_eq_sixteen h17 h1]
        _ = 34 := by decide
    have hkey : ∀ y ∈ (univ : Finset (Fin 6)), ¬(2 * (col A y).card < (col A y).card.choose 2 + 3) := by
      intro y hy hy_lt
      exact absurd
        (Finset.sum_lt_sum (f := fun z => 2 * (col A z).card)
          (g := fun z => (col A z).card.choose 2 + 3)
          (fun _ _ => two_mul_le_choose_two_add_three _) ⟨y, hy, hy_lt⟩)
        (by rw [hsum2, hsumg]; omega)
    intro y
    have heq : 2 * (col A y).card = (col A y).card.choose 2 + 3 := by
      rcases Nat.lt_or_ge (2 * (col A y).card) ((col A y).card.choose 2 + 3)
        with hlt | hge
      · exact absurd hlt (hkey y (Finset.mem_univ y))
      · exact le_antisymm (two_mul_le_choose_two_add_three _) hge
    rcases eq_two_mul_choose_add_three_imp heq with h2 | h3
    · exact Or.inl h2
    · exact Or.inr h3
  · -- pair part: pointwise d_P = C(d_P, 2) + 1 for every P in the powerset
    have hpairs : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)),
        ((both A P).card.choose 2) = 1 := by
      rw [← card_rects_eq_sum_choose_both]; exact h1
    intro P₀ hP₀
    have hpow : ¬(∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card <
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), ((both A P).card.choose 2 + 1)) := by
      have hrw : (∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)),
            ((both A P).card.choose 2 + 1))
          = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)),
            ((both A P).card.choose 2) + 15 := by
        rw [show (fun P => (both A P).card.choose 2 + 1)
              = (fun P => (both A P).card.choose 2) + fun _ => 1 from by ext; simp]
        exact Finset.sum_add_distrib
      have hsumd : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)), (both A P).card = 16 := by
        rw [sum_both_card_eq_sum_choose_col, tight_T_eq_sixteen h17 h1]
      rw [hsumd, hrw, hpairs]
      omega
    have hkey' : ∀ Q ∈ powersetCard 2 (univ : Finset (Fin 6)),
        ¬((both A Q).card < (both A Q).card.choose 2 + 1) := by
      intro Q hQ hlt
      exact hpow (Finset.sum_lt_sum
        (f := fun R => (both A R).card)
        (g := fun R => (both A R).card.choose 2 + 1)
        (fun _ _ => le_choose_two_add_one _) ⟨Q, hQ, hlt⟩)
    have heq : (both A P₀).card = (both A P₀).card.choose 2 + 1 := by
      rcases Nat.lt_or_ge ((both A P₀).card) (((both A P₀).card.choose 2 + 1))
        with hlt | hge
      · exact absurd hlt (hkey' P₀ hP₀)
      · exact le_antisymm (le_choose_two_add_one _) hge
    rcases eq_d_choose_add_one_imp heq with h1' | h2'
    · exact Or.inl h1'
    · exact Or.inr h2'


/-- 8b: exactly one column has 2 cells, the others have 3. -/
theorem one_short_col (A : Finset (Fin 6 × Fin 6)) (h17 : A.card = 17)
    (h1 : (rects A).card = 1) :
    ∃ y₀, (col A y₀).card = 2 ∧ ∀ y, y ≠ y₀ → (col A y).card = 3 := by
  obtain ⟨hcols, _⟩ := tight A h17 h1
  have hsum : ∑ y ∈ (univ : Finset (Fin 6)), (col A y).card = 17 := by
    rw [← card_eq_sum_col]; exact h17
  rw [Fin.sum_univ_six] at hsum
  rcases hcols 0 with c0 | c0 <;> rcases hcols 1 with c1 | c1
    <;> rcases hcols 2 with c2 | c2 <;> rcases hcols 3 with c3 | c3
    <;> rcases hcols 4 with c4 | c4 <;> rcases hcols 5 with c5 | c5
    <;> simp only [c0, c1, c2, c3, c4, c5] at hsum
    <;> first | omega | skip
  · exact ⟨⟨0, by decide⟩, c0, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩
  · exact ⟨⟨1, by decide⟩, c1, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩
  · exact ⟨⟨2, by decide⟩, c2, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩
  · exact ⟨⟨3, by decide⟩, c3, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩
  · exact ⟨⟨4, by decide⟩, c4, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩
  · exact ⟨⟨5, by decide⟩, c5, fun y hy => by
      fin_cases y <;> first | exact absurd rfl hy | assumption⟩

/-- Helper: a sum of natural numbers equal to zero has every term zero. -/
lemma eq_zero_of_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; exact absurd hi (notMem_empty i)
  | insert a t hat ih =>
    intro i hi
    rw [Finset.sum_insert hat] at h
    have ha : f a = 0 := by omega
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ha
    · exact ih (by omega) i hit

/-- 8c: all pairs of rows but one share exactly 1 column. -/
theorem one_double_pair (A : Finset (Fin 6 × Fin 6)) (h17 : A.card = 17)
    (h1 : (rects A).card = 1) :
    ∃ P₀ ∈ powersetCard 2 (univ : Finset (Fin 6)),
      ∀ P ∈ powersetCard 2 (univ : Finset (Fin 6)), P ≠ P₀ → (both A P).card = 1 := by
  obtain ⟨_, hpairs⟩ := tight A h17 h1
  have hsum : ∑ P ∈ powersetCard 2 (univ : Finset (Fin 6)),
      (both A P).card.choose 2 = 1 := by
    rw [← card_rects_eq_sum_choose_both]; exact h1
  obtain ⟨P₀, hP₀, hP₁, hrest⟩ := exists_sum_one hsum
  refine ⟨P₀, hP₀, fun P hP hne => ?_⟩
  have hz : (both A P).card.choose 2 = 0 := hrest P hP hne
  rcases hpairs P hP with c | c
  · exact c
  · exfalso; rw [c] at hz; simp only [Nat.choose_self] at hz; omega

/-- Helper: the cardinality of a filtered finset as an ite-sum over the original set. -/
lemma card_filter_sum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih, Finset.filter_insert]
      split
      · rename_i _hpa
        rw [Finset.card_insert_of_notMem]
        · omega
        · intro hc; exact ha ((Finset.mem_filter.mp hc).1)
      · omega

/-- 8d: count the other cells in the columns through row `x`, in two ways. -/
theorem sum_col_sub_one {a b : ℕ} (A : Finset (Fin a × Fin b)) (x : Fin a) :
    ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), ((col A y).card - 1) =
      ∑ x' ∈ univ.erase x, (both A {x, x'}).card := by
  have key8d : ∀ (y : Fin b), (x, y) ∈ A →
      (col A y).card - 1 = ∑ z ∈ univ.erase x, if (z, y) ∈ A then 1 else 0 := by
    intro y hxy
    have hcol : x ∈ col A y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    rw [← Finset.card_erase_of_mem hcol]
    have heq : (col A y).erase x = (univ.erase x).filter (fun z => (z, y) ∈ A) := by
      ext z; simp only [Finset.mem_erase, col, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
    rw [heq, card_filter_sum]
  have hb : ∀ x' : Fin a, (both A {x, x'}).card =
      ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), if (x', y) ∈ A then 1 else 0 := by
    intro x'
    have hdouble : both A {x, x'} =
        (univ.filter (fun y => (x, y) ∈ A)).filter (fun y => (x', y) ∈ A) := by
      ext y; simp only [both, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hall⟩
        exact ⟨⟨hu, hall x (Finset.mem_insert.mpr (Or.inl rfl))⟩,
          hall x' (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))⟩
      · rintro ⟨⟨_, hyx⟩, hx'y⟩; exact ⟨Finset.mem_univ _, fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hrest
          · exact hyx
          · have : w = x' := Finset.mem_singleton.mp hrest; subst this; exact hx'y⟩
    rw [hdouble, card_filter_sum]
  calc ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), ((col A y).card - 1)
      = ∑ y ∈ univ.filter (fun y => (x, y) ∈ A),
          ∑ z ∈ univ.erase x, if (z, y) ∈ A then 1 else 0 := by
        refine Finset.sum_congr rfl fun y hy => key8d y ((Finset.mem_filter.mp hy).2)
    _ = ∑ z ∈ univ.erase x, ∑ y ∈ univ.filter (fun y => (x, y) ∈ A),
          if (z, y) ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ x' ∈ univ.erase x, (both A {x, x'}).card := by
        refine Finset.sum_congr rfl fun z hz => ?_
        exact (hb z).symm

/-- 8e: no 6 × 6 grid has 17 cells and exactly one full rectangle. -/
theorem no_seventeen (A : Finset (Fin 6 × Fin 6)) (h17 : A.card = 17)
    (h1 : (rects A).card = 1) : False := by
  obtain ⟨y₀, hy₀2, hy₀3⟩ := one_short_col A h17 h1
  obtain ⟨P₀, hP₀, hP₁⟩ := one_double_pair A h17 h1
  obtain ⟨hcols, _⟩ := tight A h17 h1
  have hcardP₀ : P₀.card = 2 := by
    rcases Finset.mem_powersetCard.mp hP₀ with ⟨_, hc⟩; exact hc
  -- every row outside `P₀` has a cell in the short column
  have hmem : ∀ x : Fin 6, x ∉ P₀ → (x, y₀) ∈ A := by
    intro x hxP₀
    have heq : ∀ x' ∈ univ.erase x, (both A {x, x'}).card = 1 := by
      intro x' hx'
      apply hP₁
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,
            Finset.card_pair (fun h => (Finset.mem_erase.mp hx').1 h.symm)⟩
      · intro h; exact hxP₀
          (h ▸ Finset.mem_insert.mpr (Or.inl rfl))
    have hRHS : ∑ x' ∈ univ.erase x, (both A {x, x'}).card = 5 := by
      calc ∑ x' ∈ univ.erase x, (both A {x, x'}).card
          = ∑ _x' ∈ univ.erase x, 1 := Finset.sum_congr rfl heq
        _ = (univ.erase x).card := by simp only [Finset.sum_const, Nat.nsmul_eq_mul,
            mul_one]
        _ = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
              Fintype.card_fin]
    have hLHS : ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), ((col A y).card - 1) = 5 := by
      rw [sum_col_sub_one A x, hRHS]
    -- parity: every term is 2 unless some column through `(x, y)` has only 2 cells,
    -- which would force that column to be the short one `y₀`, contradicting `hxy₀`
    by_contra hxy₀
    have heven : ∃ m,
        ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), ((col A y).card - 1) = 2 * m := by
      refine ⟨(univ.filter (fun y => (x, y) ∈ A)).card, ?_⟩
      have ht : ∀ y ∈ univ.filter (fun y => (x, y) ∈ A),
          (col A y).card - 1 = 2 := by
        intro y hy
        rcases hcols y with c | c
        · exfalso
          have hymem : (x, y) ∈ A := by simpa using hy
          have hyn : y ≠ y₀ := by
            intro hy0
            apply hxy₀
            rw [← hy0]
            exact hymem
          exact absurd (hy₀3 y hyn) (by omega)
        · rw [c]
      calc ∑ y ∈ univ.filter (fun y => (x, y) ∈ A), ((col A y).card - 1)
          = ∑ _y ∈ univ.filter (fun y => (x, y) ∈ A), (2 : ℕ) :=
            Finset.sum_congr rfl ht
        _ = 2 * (univ.filter (fun y => (x, y) ∈ A)).card := by
            rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    -- the sum is even but equals 5: contradiction. (The filter avoids `y₀`, since
    -- `(x, y₀) ∉ A`, so every column through `x` in the filter has three cells.)
    obtain ⟨m, hm⟩ := heven
    omega
  -- then all four rows outside `P₀` lie in column `y₀`, which has only two cells
  have hsub : (univ \ P₀ : Finset (Fin 6)) ⊆ col A y₀ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨_, hx'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem x hx'⟩
  have hle : (univ \ P₀ : Finset (Fin 6)).card ≤ (col A y₀).card :=
    Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_univ, hcardP₀, Finset.card_univ,
    Fintype.card_fin, hy₀2] at hle
  omega

/-- 8f -/
theorem three_mul_card_le_66 (A : Finset (Fin 6 × Fin 6)) :
    3 * A.card ≤ 48 + 2 * (rects A).card := by
  have h3 := three_mul_card_le A
  have h2 := two_mul_card_le A
  have hc : Nat.choose 6 2 = 15 := by decide
  rw [hc] at h3 h2
  set r := (rects A).card with hr_def
  by_contra hg
  push_neg at hg
  -- negation plus `h3` force `r ≤ 2`
  have hr : r ≤ 2 := by omega
  interval_cases r
  · -- r = 0: `h2` gives at most 16 cells, the negation at least 17
    omega
  · -- r = 1: the negation forces `A.card = 17`, contradicting 8e
    have hn : (rects A).card = 1 := by omega
    exact no_seventeen A (by omega) hn
  · -- r = 2: `h2` gives at most 17 cells, the negation at least 18
    omega

/-- 8g -/
theorem three_mul_card_le_66_of_not_hasBox3 {c : ℕ} (S : Finset (Fin 6 × Fin 6 × Fin c))
    (hS : ¬ HasBox3 S) : 3 * S.card ≤ c * 48 + 450 := by
  classical
    have h1 : 3 * S.card = ∑ k ∈ (Finset.univ : Finset (Fin c)), 3 * (lay S k).card := by
      rw [← Finset.mul_sum, ← card_eq_sum_lay S]
    calc 3 * S.card
        = ∑ k ∈ (Finset.univ : Finset (Fin c)), 3 * (lay S k).card := h1
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin c)),
            ((48 : ℕ) + 2 * (rects (lay S k)).card) := by
          apply Finset.sum_le_sum
          intro k _
          exact three_mul_card_le_66 (lay S k)
      _ = (∑ _k ∈ (Finset.univ : Finset (Fin c)), (48 : ℕ)) +
            ∑ k ∈ (Finset.univ : Finset (Fin c)), 2 * (rects (lay S k)).card := by
          rw [show (fun k => (48 : ℕ) + 2 * (rects (lay S k)).card)
                = (fun _ => (48 : ℕ))
                  + fun k => 2 * (rects (lay S k)).card from by ext; simp]
          exact Finset.sum_add_distrib
      _ = c * 48 + ∑ k ∈ (Finset.univ : Finset (Fin c)), 2 * (rects (lay S k)).card := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = c * 48 + 2 * ∑ k ∈ (Finset.univ : Finset (Fin c)),
            (rects (lay S k)).card := by rw [← Finset.mul_sum]
      _ ≤ c * 48 + 2 * (Nat.choose 6 2 * Nat.choose 6 2) := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_left 2 (sum_rects_le S hS)
      _ = c * 48 + 450 := by rw [show Nat.choose 6 2 = 15 from by decide]

/-- 75 layers of a 6 × 6 base; bit `6 * x + y` of a number is cell `(x, y)`. -/
def layers66 : List ℕ :=
  [44869674213, 54167753619, 30765824334, 54315291114, 40211490375, 30913362585, 56545850277,
    45530371278, 27727030611, 45974583081, 56164520412, 21119486535, 56526141042, 44272132569,
    15915654279, 44497054035, 54384772302, 30908781477, 54163561095, 40578433497, 30687569514,
    56259160398, 45979374483, 27552072933, 45417974364, 56550045447, 21281022441, 56071462041,
    44908996167, 15727018482, 44506436814, 54382375845, 30914439507, 54166725081, 40574678634,
    30698740359, 56265167763, 45976184037, 27561900366, 45429724935, 56544313833, 21284551260,
    56080410183, 44899602930, 15733914777, 44872054542, 54161893989, 30756461715, 54318888729,
    40200150186, 30910359879, 56548976211, 45520338213, 27721095822, 45980435655, 56160713385,
    21107744028, 56535651207, 44264881458, 15906843225, 44657394579, 54013368654, 30310606053,
    54401549895, 39853435545, 30497460714, 56466445518, 45338806611, 27176117157, 45798732252,
    56309492295, 20529760041, 56684241369, 44446731399, 15163627122]

/-- One 6 × 6 layer with 16 cells and no full rectangle. -/
def free66 : ℕ := 30771026259

set_option maxRecDepth 1000000 in
theorem check66 : layers66.length = 75 ∧ goodList 6 6 layers66 = true ∧
    (layers66.map (cells 6 6)).sum = 1350 ∧ goodList 6 6 [free66, free66] = true ∧
    cells 6 6 free66 = 16 := by decide +kernel

/-- 8h -/
theorem sizes3_6_6 (c : ℕ) (hc : 75 ≤ c) : IsGreatest (Sizes3 6 6 c) (16 * c + 150) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := check66
  have h := mem_sizes3_of_lists 6 6 layers66 free66 h2 h4 d
  rw [h1, h3, h5] at h
  refine ⟨by convert h using 1; omega, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have := three_mul_card_le_66_of_not_hasBox3 S hS
  omega

end TallBox.Six
