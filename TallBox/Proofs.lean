import TallBox.Defs
import TallBox.Layers
import TallBox.Split
import TallBox.Formula
import TallBox.Three
import TallBox.Tall

/-! # Proofs of the main theorems -/

namespace TallBox

theorem card_le_formula {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i) (S : Finset (Cell m))
    (hS : BoxFree s S) : S.card ≤ formula m s := by
  induction r with
  | zero =>
    -- Over `Fin 0` every family is a box, and its cells are all of the one-point `Cell m`;
    -- so any cell of `S` would fill a box. Hence `S = ∅`.
    have hse : S = ∅ := by
      ext y; refine ⟨fun hy => ?_, fun h => absurd h (by simp)⟩
      exfalso
      refine hS (fun _ => ∅) (fun i => Fin.elim0 i) <| fun z _ => ?_
      have hzy : z = y := Subsingleton.elim z y
      rw [hzy]; exact hy
    rw [hse, Finset.card_empty]
    exact Nat.zero_le _
  | succ r ih =>
    have hle : S.card ≤ m (Fin.last r) * formula (Split.base m) (Split.base s)
        + need m s (Fin.last r) := by
      refine Formula.card_le_of_bound m s hs (formula (Split.base m) (Split.base s)) ?_ S hS
      intro A hAboxfree
      exact ih (Split.base m) (Split.base s) (fun i => hs i.castSucc) A hAboxfree
    rw [Split.formula_succ]
    exact hle

theorem isGreatest_formula {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k : Fin r, k.val + 1 < r → need m s k < m k)
    (hlast : ∀ k : Fin r, k.val + 1 = r → need m s k ≤ m k) :
    IsGreatest (Sizes m s) (formula m s) := by
  constructor
  · -- Membership: exhibit a box-free set with exactly `formula m s` cells.
    cases r with
    | zero =>
      refine ⟨∅, ?_, ?_⟩
      · intro T _ hsub
        exfalso
        -- Over `Fin 0`, every cell lies in the piFinset of any family.
        have hx : (fun i => Fin.elim0 i) ∈ Fintype.piFinset T := by
          rw [Fintype.mem_piFinset]
          intro i; exact absurd i.isLt (Nat.not_lt_zero _)
        simpa using hsub hx
      · have hformula : formula m s = 0 := by
          rw [formula, Finset.sum_eq_zero]
          intro k _; exact absurd k.isLt (Nat.not_lt_zero _)
        rw [Finset.card_empty, hformula]
    | succ r =>
      -- The strict condition for the base data.
      have hm_base : ∀ k : Fin r,
          need (Split.base m) (Split.base s) k < Split.base m k := by
        intro k
        have h1 : need m s k.castSucc =
            need (Split.base m) (Split.base s) k := Formula.need_castSucc m s k
        have h2 : need m s k.castSucc < m k.castSucc := hm k.castSucc (by simp)
        rw [h1] at h2
        exact h2
      -- One-box sets for the base boxes, and a free base set of the right size.
      obtain ⟨A₀, hA₀free, hA₀card⟩ :=
        Formula.exists_free (Split.base m) (Split.base s) (fun i => hs i.castSucc) hm_base
      have hone : ∀ B ∈ Split.boxes (Split.base m) (Split.base s),
          ∃ A : Finset (Cell (Split.base m)),
            A.card = formula (Split.base m) (Split.base s) + 1 ∧
            ∀ B' ∈ Split.boxes (Split.base m) (Split.base s), B' ⊆ A ↔ B' = B := by
        intro B hB
        obtain ⟨A, hAcard, hAx⟩ :=
          Formula.exists_oneBox (Split.base m) (Split.base s)
            (fun i => hs i.castSucc) hm_base B hB
        exact ⟨A, hAcard, hAx⟩
      -- The last `need` equals `(u - 1) * 𝓑.card`.
      have hneed : need m s (Fin.last r)
          = (s (Fin.last r) - 1) * (Split.boxes (Split.base m) (Split.base s)).card := by
        rw [Split.need_last,
          ← Split.card_boxes (Split.base m) (Split.base s) (fun i => hs i.castSucc)]
      -- The counting condition `(u - 1) * 𝓑.card ≤ c` for the layers.
      have hc : (s (Fin.last r) - 1) * (Split.boxes (Split.base m) (Split.base s)).card
          ≤ m (Fin.last r) := by rw [← hneed]; exact hlast _ rfl
      -- Layers, stacked.
      obtain ⟨L, hLle, hLsum⟩ :=
        Layers.exists_layers (Split.boxes (Split.base m) (Split.base s))
          (formula (Split.base m) (Split.base s))
          (s (Fin.last r)) (m (Fin.last r)) hone ⟨A₀, hA₀free, hA₀card⟩ hc
      refine ⟨Split.stack L, ?_, ?_⟩
      · -- Box-free.
        rw [Split.boxFree_iff_layer _ _]
        · intro B hB
          convert hLle B hB with k
          exact Split.layer_stack L k
        · exact hs
      · -- Size equals the formula.
        have hAcard : (Split.stack L).card =
            m (Fin.last r) * formula (Split.base m) (Split.base s)
              + (s (Fin.last r) - 1) * (Split.boxes (Split.base m) (Split.base s)).card := by
          rw [Split.card_eq_sum_layer]
          simp_rw [Split.layer_stack]
          exact hLsum
        rw [hAcard, Split.formula_succ, hneed]
  · -- Upper bound: any box-free set is at most `formula m s`.
    rintro n ⟨S, hS, rfl⟩
    exact card_le_formula m s hs S hS

theorem card_le_layers {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (S : Finset (Cell m)) (hS : BoxFree s S) :
    S.card ≤ m (Fin.last r) * z + need m s (Fin.last r) := by
  classical
  -- Any base-free set is bounded by z: it is box-free, so its size lies in Sizes.
  have hz' : ∀ A : Finset (Cell (Split.base m)),
      Layers.Free (Split.boxes (Split.base m) (Split.base s)) A → A.card ≤ z := by
    intro A hAfree
    have hboxfree : BoxFree (Split.base s) A :=
      (Split.boxFree_iff_free A).mpr hAfree
    exact hz.2 ⟨A, hboxfree, rfl⟩
  calc S.card = ∑ k : Fin (m (Fin.last r)), (Split.layer S k).card :=
        Split.card_eq_sum_layer S
    _ ≤ m (Fin.last r) * z + (s (Fin.last r) - 1)
          * (Split.boxes (Split.base m) (Split.base s)).card := by
        refine Layers.sum_card_le (Split.boxes (Split.base m) (Split.base s))
          z (s (Fin.last r)) (m (Fin.last r)) ?_ hz' (fun k => Split.layer S k) ?_
        · exact Split.boxes_nonempty (fun i : Fin r => hs i.castSucc)
        · intro B hB
          exact (Split.boxFree_iff_layer hs S).mp hS B hB
    _ = m (Fin.last r) * z + need m s (Fin.last r) := by
        rw [Split.need_last,
          Split.card_boxes (Split.base m) (Split.base s) (fun i : Fin r => hs i.castSucc)]

theorem isGreatest_layers_iff {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hlast : 2 ≤ s (Fin.last r)) (hsm : ∀ i : Fin r, s i.castSucc ≤ m i.castSucc) (z : ℕ)
    (hz : IsGreatest (Sizes (fun i : Fin r => m i.castSucc) (fun i => s i.castSucc)) z)
    (htall : need m s (Fin.last r) ≤ m (Fin.last r)) :
    IsGreatest (Sizes m s) (m (Fin.last r) * z + need m s (Fin.last r)) ↔
      ∃ B : Finset (Cell (fun i : Fin r => m i.castSucc)),
        B.card = z + 1 ∧ OneBox (fun i => s i.castSucc) B := by
  classical
  -- Base data and the last coordinate.
  set 𝓑 := Split.boxes (Split.base m) (Split.base s) with h𝓑def
  have hsbase : ∀ i : Fin r, 1 ≤ Split.base s i := fun i => hs i.castSucc
  -- The `need` at the last index is `(u - 1) * 𝓑.card`.
  have hneed : need m s (Fin.last r) = (s (Fin.last r) - 1) * 𝓑.card := by
    rw [Split.need_last, ← Split.card_boxes _ _ hsbase]
  -- `𝓑.card` is a product of positive binomial coefficients; also `2 ≤ u`.
  have hpos : 0 < (s (Fin.last r) - 1) * 𝓑.card := by
    rw [Split.card_boxes _ _ hsbase]
    refine Nat.mul_pos ?_ (Finset.prod_pos fun i _ => Nat.choose_pos (hsm i))
    omega
  -- Any base-free set is bounded by `z`: its size lies in the base `Sizes`.
  have hz' : ∀ A : Finset (Cell (Split.base m)), Layers.Free 𝓑 A → A.card ≤ z := by
    intro A hAfree
    exact hz.2 ⟨A, (Split.boxFree_iff_free A).mpr hAfree, rfl⟩
  constructor
  · -- Left to right: take a box-free set `S` that attains the bound.
    intro hG
    obtain ⟨S, hS, hScard⟩ := hG.1
    have hone : ∀ B ∈ 𝓑, (Finset.univ.filter (fun k => B ⊆ Split.layer S k)).card
        ≤ s (Fin.last r) - 1 :=
      fun B hB => (Split.boxFree_iff_layer hs S).mp hS B hB
    have heq : ∑ k : Fin (m (Fin.last r)), (Split.layer S k).card =
        m (Fin.last r) * z + (s (Fin.last r) - 1) * 𝓑.card := by
      rw [← Split.card_eq_sum_layer, hScard, hneed]
    obtain ⟨A, hAcards, hcnt⟩ := Layers.exists_one_of_eq 𝓑 z (s (Fin.last r))
      (m (Fin.last r)) (fun B hB => Split.boxes_nonempty hsbase B hB) hz'
      (Split.layer S) hone heq hpos
    exact ⟨A, hAcards, (Tall.oneBox_iff_cnt hsbase A).mpr hcnt⟩
  · -- Right to left: a set with `z + 1` cells and exactly one filled box.
    rintro ⟨B, hBcard, hBone⟩
    have hone : ∀ B' ∈ 𝓑, ∃ A' : Finset (Cell (Split.base m)), A'.card = z + 1 ∧
        ∀ B'' ∈ 𝓑, B'' ⊆ A' ↔ B'' = B' := by
      intro B' hB'
      obtain ⟨A', hAc, hspec⟩ := Tall.oneBox_everywhere hsbase hBone B' hB'
      exact ⟨A', hAc.trans hBcard, hspec⟩
    obtain ⟨A₀, hA₀boxfree, hA₀card⟩ := hz.1
    have hfree : Layers.Free 𝓑 A₀ := (Split.boxFree_iff_free A₀).mp hA₀boxfree
    have hc : (s (Fin.last r) - 1) * 𝓑.card ≤ m (Fin.last r) := by rw [← hneed]; exact htall
    obtain ⟨L, hLle, hLsum⟩ := Layers.exists_layers 𝓑 z (s (Fin.last r)) (m (Fin.last r))
      hone ⟨A₀, hfree, hA₀card⟩ hc
    -- The stacked set `stack L` is box-free and has exactly the bound many cells.
    have hboxfree : BoxFree s (Split.stack L) := by
      rw [Split.boxFree_iff_layer hs]
      intro B' hB'
      convert hLle B' hB' with k
      exact Split.layer_stack L k
    have hcard : (Split.stack L).card = m (Fin.last r) * z + need m s (Fin.last r) := by
      rw [Split.card_eq_sum_layer]
      simp_rw [Split.layer_stack]
      rw [hLsum, hneed]
    refine ⟨?_, ?_⟩
    · exact ⟨Split.stack L, hboxfree, hcard⟩
    · intro n hn
      obtain ⟨S, hS, rfl⟩ := hn
      exact card_le_layers m s hs z hz S hS


theorem isGreatest_sizes3 (a b c : ℕ) (ha : 2 ≤ a) (hb : a.choose 2 < b)
    (hc : a.choose 2 * b.choose 2 ≤ c) :
    IsGreatest (Sizes3 a b c) (c * (b + a.choose 2) + a.choose 2 * b.choose 2) := by
  have hnm := Three.need3 a b c
  rw [Three.sizes3_eq, ← Three.formula3]
  refine isGreatest_formula ![a, b, c] ![2, 2, 2] ?_ ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro k hk
    have hd : k.val = 0 ∨ k.val = 1 := by omega
    rcases hd with h | h
    · have hz : (![a, b, c] (0 : Fin 3)) = a := by simp
      rw [show k = (0 : Fin 3) from Fin.ext h, hnm.1, hz]
      omega
    · rw [show k = (1 : Fin 3) from Fin.ext h, hnm.2.1]
      show (a.choose 2 : ℕ) < ![a, b, c] (1 : Fin 3)
      simpa using hb
  · intro k hk
    have hv : k.val = 2 := by omega
    rw [show k = (2 : Fin 3) from Fin.ext hv, hnm.2.2]
    show (a.choose 2 * b.choose 2 : ℕ) ≤ ![a, b, c] (2 : Fin 3)
    simpa using hc

theorem sizes3_3_4_18 : IsGreatest (Sizes3 3 4 18) 144 := by
  have h34 : Nat.choose 3 2 = 3 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have hg := isGreatest_sizes3 3 4 18 (by decide) (by rw [h34]; omega) (by rw [h34, h42])
  have heq : (18 * (4 + Nat.choose 3 2) + Nat.choose 3 2 * Nat.choose 4 2) = 144 := by
    rw [h34, h42]
  rw [heq] at hg
  exact hg

end TallBox
