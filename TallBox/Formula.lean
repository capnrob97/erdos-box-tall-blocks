import TallBox.Defs
import TallBox.Layers
import TallBox.Split

open Finset

namespace TallBox.Formula

open TallBox.Split

/-- Helper copied from Split.lean (private there): castSucc-filtered choose product. -/
private theorem hA_aux {r : ℕ} (m s : Fin (r + 1) → ℕ) :
    ∀ j : Fin r, ∏ i ∈ univ.filter ((· < Fin.castSucc j)), (m i).choose (s i)
      = ∏ l ∈ univ.filter (· < j), (m (Fin.castSucc l)).choose (s (Fin.castSucc l)) := by
  intro j
  have hfeq : (univ.filter ((· < Fin.castSucc j)) : Finset (Fin (r+1)))
      = (univ.filter (· < j)).image Fin.castSucc := by
    ext i; constructor
    · intro hi; rw [mem_filter] at hi; obtain ⟨_, hi⟩ := hi
      have hne : i ≠ Fin.last r := fun h => lt_irrefl _ (lt_trans (h ▸ hi) (Fin.castSucc_lt_last j))
      obtain ⟨l, hl⟩ := Fin.eq_castSucc_of_ne_last hne
      rw [mem_image]
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mp (hl ▸ hi)⟩, hl⟩
    · intro hi; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hl).2⟩
  rw [hfeq]
  exact Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)

/-- 3a -/
theorem need_castSucc {r : ℕ} (m s : Fin (r + 1) → ℕ) (j : Fin r) :
    need m s j.castSucc = need (base m) (base s) j := by
  have hj := hA_aux m s j
  simp only [need]
  rw [hj]

/-- 3b -/
theorem piFinset_subset_iff {r : ℕ} {m : Fin (r + 1) → ℕ} (T : (i : Fin (r + 1)) → Finset (Fin (m i)))
    (S : Finset (Cell m)) :
    Fintype.piFinset T ⊆ S ↔
      ∀ k ∈ T (Fin.last r), Fintype.piFinset (fun i : Fin r => T i.castSucc) ⊆ layer S k := by
  classical
  constructor
  · -- Forward: a cell of the whole box lies in `S`, so every height's base slice does.
    intro hsub k hk x hx
    have hx' : ∀ i, x i ∈ T i.castSucc := Fintype.mem_piFinset.mp hx
    have hmem : Split.ext x k ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hl
      · have hcst : Split.ext x k i.castSucc = x i := ext_castSucc ..
        rw [hcst]; exact hx' i
      · have hlast : ext x k (Fin.last r) = k := ext_last ..
        rw [hl, hlast]; exact hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hmem⟩
  · -- Backward: every cell of the box is `ext` of its base part at its height.
    intro h y hy
    have hy' : ∀ j, y j ∈ T j := Fintype.mem_piFinset.mp hy
    have hk : y (Fin.last r) ∈ T (Fin.last r) := hy' (Fin.last r)
    have hx : (fun i : Fin r => y i.castSucc) ∈
        Fintype.piFinset (fun i : Fin r => T i.castSucc) :=
      Fintype.mem_piFinset.mpr fun i => hy' i.castSucc
    have hmemL : (fun i : Fin r => y i.castSucc) ∈ layer S (y (Fin.last r)) :=
      h _ hk hx
    rw [layer, mem_filter] at hmemL
    have heq : y = Split.ext (fun i => y i.castSucc) (y (Fin.last r)) := ext_eta y
    rw [heq]
    exact hmemL.2

/-- 3c -/
theorem card_le_of_bound {r : ℕ} (m s : Fin (r + 1) → ℕ) (hs : ∀ i, 1 ≤ s i) (z : ℕ)
    (hz : ∀ A : Finset (Cell (base m)), BoxFree (base s) A → A.card ≤ z)
    (S : Finset (Cell m)) (hS : BoxFree s S) :
    S.card ≤ m (Fin.last r) * z + need m s (Fin.last r) := by
  have hz' : ∀ A : Finset (Cell (base m)),
      Layers.Free (Split.boxes (base m) (base s)) A → A.card ≤ z := by
    intro A hAfree
    exact hz A ((Split.boxFree_iff_free A).mpr hAfree)
  calc S.card = ∑ k : Fin (m (Fin.last r)), (layer S k).card :=
        Split.card_eq_sum_layer S
    _ ≤ m (Fin.last r) * z + (s (Fin.last r) - 1)
          * (Split.boxes (base m) (base s)).card := by
        refine Layers.sum_card_le (Split.boxes (base m) (base s))
          z (s (Fin.last r)) (m (Fin.last r)) ?_ hz' (fun k => layer S k) ?_
        · exact Split.boxes_nonempty (fun i : Fin r => hs i.castSucc)
        · intro B hB
          exact (Split.boxFree_iff_layer hs S).mp hS B hB
    _ = m (Fin.last r) * z + need m s (Fin.last r) := by
        rw [Split.need_last,
          Split.card_boxes (base m) (base s) (fun i : Fin r => hs i.castSucc)]

/-- 3d -/
theorem le_of_need_lt {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k, need m s k < m k) : ∀ k, s k ≤ m k := by
  have key : ∀ n : ℕ, ∀ j : Fin r, (j : ℕ) < n → s j ≤ m j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      -- All factors below `j` are at least 1: the IH gives `s i ≤ m i`, and `Nat.choose_pos`.
      have hprod : (1 : ℕ) ≤ ∏ i ∈ Finset.univ.filter (· < j), (m i).choose (s i) := by
        apply Finset.one_le_prod
        intro i hi
        rw [Finset.mem_filter] at hi
        exact Nat.succ_le_of_lt (Nat.choose_pos (ih _ hj i hi.2))
      have hk := hm j
      simp only [need] at hk
      by_contra hcontra
      rw [not_le] at hcontra
      -- `s j - 1 ≥ m j`, so the product is at least `m j`, contradicting `hm j`.
      have hsub : m j ≤ s j - 1 := by omega
      have hle2 : (s j - 1) * ∏ i ∈ Finset.univ.filter (· < j), (m i).choose (s i)
          ≥ m j * 1 :=
        Nat.mul_le_mul hsub hprod
      simp only [Nat.mul_one] at hle2
      omega
  intro k
  exact key (k.val + 1) k (by omega)

/-- Shared erase step for 3e and 3f: if `B₀ ⊆ A` with `A.card = z + 1`, then erasing one
point of the nonempty box `B₀` gives a set of size `z` that contains no box `B' ∈ 𝓑`. -/
theorem exists_erase_card_free {α : Type*} [DecidableEq α]
    {𝓑 : Finset (Finset α)} {A B₀ : Finset α} (z : ℕ)
    (hsub : ∀ B' ∈ 𝓑, B' ⊆ A ↔ B' = B₀)
    (hB₀mem : B₀ ∈ 𝓑) (hne : B₀.Nonempty) (hAcard : A.card = z + 1) :
    ∃ x ∈ B₀, (A.erase x).card = z ∧ ∀ B' ∈ 𝓑, ¬ B' ⊆ A.erase x := by
  obtain ⟨x, hx⟩ := hne
  have hB₀A : B₀ ⊆ A := (hsub B₀ hB₀mem).mpr rfl
  refine ⟨x, hx, ?_, fun B' hB' hsub' => ?_⟩
  · rw [Finset.card_erase_of_mem (hB₀A hx), hAcard]
    omega
  · have heq : B' = B₀ := (hsub B' hB').mp (Finset.Subset.trans hsub' (Finset.erase_subset x A))
    rw [heq] at hsub'
    exact absurd (hsub' hx) (fun h => (Finset.mem_erase.mp h).1 rfl)

/-- 3e helper: the one-box set of a full box, built from base data by stacking layers. -/
theorem exists_oneBox_succ {r : ℕ} (m s : Fin (r + 1) → ℕ)
    (hs : ∀ i, 1 ≤ s i) (hm : ∀ k, need m s k < m k)
    (ih : ∀ B ∈ boxes (base m) (base s), ∃ A : Finset (Cell (base m)),
      A.card = formula (base m) (base s) + 1 ∧
      ∀ B' ∈ boxes (base m) (base s), B' ⊆ A ↔ B' = B)
    {B : Finset (Cell m)} (hB : B ∈ boxes m s) :
    ∃ A : Finset (Cell m), A.card = formula m s + 1 ∧
      ∀ B' ∈ boxes m s, B' ⊆ A ↔ B' = B := by
  classical
  obtain ⟨T, hT, rfl⟩ := Split.mem_boxes.mp hB
  -- Base data.
  let 𝓑 : Finset (Finset (Cell (Split.base m))) := Split.boxes (Split.base m) (Split.base s)
  let z := formula (Split.base m) (Split.base s)
  let u := s (Fin.last r)
  let c := m (Fin.last r)
  have hu : 1 ≤ u := hs _
  -- The base part of the given box is a member of `𝓑`.
  have hB₀mem : Fintype.piFinset (fun i : Fin r => T i.castSucc) ∈ 𝓑 :=
    Split.mem_boxes.mpr ⟨fun i => T i.castSucc, fun i => hT i.castSucc, rfl⟩
  -- One-box property for the base data at that box.
  obtain ⟨A₀, hA₀card, hA₀⟩ := ih _ hB₀mem
  -- Erase one point of the base box: a free set of size `z` (shared erase lemma).
  have hne : (Fintype.piFinset fun i : Fin r => T i.castSucc).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun i =>
      Finset.card_pos.mp ((hT i.castSucc).symm ▸ hs i.castSucc)
  obtain ⟨x, _, hA₀excard, hfree⟩ :=
    exists_erase_card_free z (fun B' hB' => (hA₀ B' hB')) hB₀mem hne hA₀card
  -- The height count bound for the base data.
  have hc : (u - 1) * 𝓑.card < c := by
    have h1 : need m s (Fin.last r) = (u - 1) * 𝓑.card := by
      rw [Split.need_last]
      congr 1
      exact (Split.card_boxes (Split.base m) (Split.base s) (fun i => hs i.castSucc)).symm
    rw [← h1]; exact hm _
  -- Apply the layer existence theorem with `U := T (Fin.last r)`.
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := Layers.exists_layers_one 𝓑 z u c hu
    (fun B hB => ih B hB) ⟨_, hfree, hA₀excard⟩ hc _ hB₀mem (T (Fin.last r))
      ((hT (Fin.last r)).symm ▸ rfl : (T (Fin.last r)).card = u)
  -- `U = T last` has `u` elements, so every height of the base box lies in exactly those layers.
  refine ⟨Split.stack L, ?_, ?_⟩
  · -- Size: the stacked set has one more cell than the formula.
    have hAcard : (Split.stack L).card = c * z + (u - 1) * 𝓑.card + 1 := by
      rw [Split.card_eq_sum_layer]
      simp_rw [Split.layer_stack]
      exact hL₃
    rw [hAcard, Split.formula_succ]
    have hn : need m s (Fin.last r) = (u - 1) * 𝓑.card := by
      rw [Split.need_last]
      congr 1
      exact (Split.card_boxes (Split.base m) (Split.base s) (fun i => hs i.castSucc)).symm
    rw [hn]
  · -- Only-box property.
    intro B' hB'
    constructor
    · -- Forward: a box inside the stack must be the given one.
      intro hsub
      obtain ⟨T', hT', rfl⟩ := Split.mem_boxes.mp hB'
      have hbase : ∀ k ∈ T' (Fin.last r),
          Fintype.piFinset (fun i : Fin r => T' i.castSucc) ⊆ L k := by
        intro k hk
        have hpi : Fintype.piFinset T' ⊆ Split.stack L := hsub
        rw [piFinset_subset_iff] at hpi
        have hlayer : Fintype.piFinset (fun i : Fin r => T' i.castSucc)
            ⊆ Split.layer (Split.stack L) k := hpi k hk
        rwa [Split.layer_stack] at hlayer
      -- The base part of `B'` is a base box, hence one of the boxes counted by `hL₂`.
      have hb₀'mem : Fintype.piFinset (fun i : Fin r => T' i.castSucc) ∈ 𝓑 :=
        Split.mem_boxes.mpr ⟨fun i => T' i.castSucc, fun i => hT' i.castSucc, rfl⟩
      by_cases hb₀ : Fintype.piFinset (fun i : Fin r => T' i.castSucc) =
          Fintype.piFinset (fun i : Fin r => T i.castSucc)
      · -- Same base box: heights must agree by cardinality.
        have hUsub : T' (Fin.last r) ⊆ T (Fin.last r) := by
          intro k hk
          exact (hL₁ k).mp ((hb₀ ▸ hbase k hk : Fintype.piFinset (fun i : Fin r => T i.castSucc)
            ⊆ L k))
        have hUeq : T' (Fin.last r) = T (Fin.last r) := by
          refine Finset.eq_of_subset_of_card_le hUsub ?_
          rw [hT', hT]
        -- Base parts agree as boxes, hence as families.
        have hb₀symm : Fintype.piFinset (fun i : Fin r => T i.castSucc)
            = Fintype.piFinset (fun i : Fin r => T' i.castSucc) := hb₀.symm
        have hTT : (fun (i : Fin r) => T i.castSucc)
            = (fun (i : Fin r) => T' i.castSucc) :=
          Split.box_ext (hs := fun (i : Fin r) => hs i.castSucc)
            (hT := fun (i : Fin r) => hT i.castSucc)
            (hT' := fun (i : Fin r) => hT' i.castSucc) hb₀symm
        have hTT' : T' = T := by
          funext x
          rcases Fin.eq_castSucc_or_eq_last x with ⟨l, rfl⟩ | hl
          · exact (congrFun hTT l).symm
          · rw [hl]; exact hUeq
        rw [hTT']
      · -- Different base box: it lies in at most `u - 1` layers, contradiction.
        have hle := hL₂ _ hb₀'mem hb₀
        have hge : u ≤ (univ.filter (fun k => Fintype.piFinset (fun i : Fin r => T' i.castSucc)
            ⊆ L k)).card := by
          have hcard : u = (T' (Fin.last r)).card := (hT' (Fin.last r)).symm
          calc u = (T' (Fin.last r)).card := hcard
            _ ≤ (univ.filter (fun k => Fintype.piFinset (fun i : Fin r => T' i.castSucc) ⊆ L k)).card :=
              Finset.card_le_card fun k hk => by
                simp only [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hbase k (Finset.mem_coe.mp hk)⟩
        omega
    · -- Backward: the given box lies in the stack.
      intro hb'
      rw [hb', piFinset_subset_iff]
      intro k hk
      have hLk : Fintype.piFinset (fun i : Fin r => T i.castSucc) ⊆ L k :=
        (hL₁ k).mpr hk
      rw [Split.layer_stack]
      exact hLk

/-- 3e -/
theorem exists_oneBox {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k, need m s k < m k) :
    ∀ B ∈ boxes m s, ∃ A : Finset (Cell m), A.card = formula m s + 1 ∧
      ∀ B' ∈ boxes m s, B' ⊆ A ↔ B' = B := by
  -- Induct on the dimension with all data quantified.
  suffices aux : ∀ n : ℕ, ∀ (m' s' : Fin n → ℕ), (∀ i, 1 ≤ s' i) →
      (∀ k, need m' s' k < m' k) →
      ∀ B ∈ Split.boxes m' s', ∃ A : Finset (Cell m'), A.card = formula m' s' + 1 ∧
        ∀ B' ∈ Split.boxes m' s', B' ⊆ A ↔ B' = B from
    aux r m s hs hm
  intro n
  induction n with
  | zero =>
    intro m' s' hs hm
    -- `Cell m'` is a singleton type: every box has exactly one cell, and the formula is 0.
    have hformula : ∀ (s'' : Fin 0 → ℕ), formula m' s'' = 0 := by
      intro s''
      rw [formula, Finset.sum_eq_zero]
      intro k _
      exact absurd k.isLt (by simp)
    -- Over `Fin 0` every piFinset is all of the one-point type `Cell m'`, hence equal.
    have heq : ∀ (T T' : (i : Fin 0) → Finset (Fin (m' i))),
        Fintype.piFinset T = Fintype.piFinset T' := by
      intro T T'
      ext x
      simp only [Fintype.mem_piFinset]
      exact ⟨fun _ i => absurd i.isLt (by simp), fun _ i => absurd i.isLt (by simp)⟩
    intro B hB
    obtain ⟨T, _, rfl⟩ := Split.mem_boxes.mp hB
    refine ⟨Fintype.piFinset T, ?_, fun B' hB' => ?_⟩
    · rw [hformula, Fintype.card_piFinset]
      have hprod : ∏ i : Fin 0, (T i).card = 1 :=
        Finset.prod_eq_one fun i _ => absurd i.isLt (by simp)
      exact hprod.trans (by simp)
    · constructor
      · intro hsub
        obtain ⟨T', _, rfl⟩ := Split.mem_boxes.mp hB'
        exact heq T' T
      · intro hb'; rw [hb']
  | succ r ih =>
    intro m' s' hs hm
    -- The strict condition for the base data follows from `hm` at each cast index.
    have hm_base : ∀ k : Fin r, need (Split.base m') (Split.base s') k < Split.base m' k := by
      intro k
      have h1 : need m' s' k.castSucc = need (Split.base m') (Split.base s') k :=
        Formula.need_castSucc m' s' k
      have h2 : need m' s' k.castSucc < m' k.castSucc := hm k.castSucc
      rw [h1] at h2
      exact h2
    intro B hB
    exact exists_oneBox_succ m' s' hs hm
      (ih (Split.base m') (Split.base s') (fun i => hs i.castSucc) hm_base)
      hB

/-- 3f -/
theorem exists_free {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hm : ∀ k, need m s k < m k) :
    ∃ A : Finset (Cell m), Layers.Free (boxes m s) A ∧ A.card = formula m s := by
  classical
  -- By 3d each coordinate has enough room: `s i ≤ m i`.
  have hle : ∀ i : Fin r, s i ≤ Fintype.card (Fin (m i)) := fun i =>
    (Fintype.card_fin (m i)).symm ▸ le_of_need_lt m s hs hm i
  -- Pick a subset of size `s i` in each coordinate: a full box exists.
  choose T hTsub hTcard using fun i => Finset.exists_subset_card_eq (hns := hle i)
  have hIsBox : IsBox s T := fun i => hTcard i
  have hB₀mem : Fintype.piFinset T ∈ Split.boxes m s :=
    Split.mem_boxes.mpr ⟨T, hIsBox, rfl⟩
  -- Its one-box set has `formula + 1` cells.
  obtain ⟨A₀, hA₀card, hA₀⟩ := exists_oneBox m s hs hm (Fintype.piFinset T) hB₀mem
  have hne : (Fintype.piFinset T).Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro i
    have hpos : 0 < #(T i) := by rw [hTcard]; exact hs i
    exact Finset.card_pos.mp hpos
  -- Erase one point of the box: free, of size `formula m s`.
  obtain ⟨x, _, hexcard, hfree⟩ :=
    exists_erase_card_free (formula m s) (fun B' hB' => (hA₀ B' hB'))
      hB₀mem hne hA₀card
  refine ⟨A₀.erase x, ?_, ?_⟩
  · intro B hB
    exact hfree B hB
  · exact hexcard

end TallBox.Formula
