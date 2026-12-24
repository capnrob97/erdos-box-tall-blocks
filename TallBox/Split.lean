import TallBox.Defs
import TallBox.Layers

open Finset

namespace TallBox.Split

/-- Forget the last entry of a list of side lengths. -/
abbrev base {r : ℕ} (f : Fin (r + 1) → ℕ) : Fin r → ℕ := fun i => f i.castSucc

/-- A base cell together with a height `k`. -/
def ext {r : ℕ} {m : Fin (r + 1) → ℕ} (x : Cell (base m)) (k : Fin (m (Fin.last r))) : Cell m :=
  Fin.snoc (α := fun i => Fin (m i)) x k

/-- The layer of `S` at height `k`. -/
def layer {r : ℕ} {m : Fin (r + 1) → ℕ} (S : Finset (Cell m)) (k : Fin (m (Fin.last r))) :
    Finset (Cell (base m)) :=
  univ.filter (fun x => ext x k ∈ S)

/-- Put given layers on top of each other. -/
def stack {r : ℕ} {m : Fin (r + 1) → ℕ} (L : Fin (m (Fin.last r)) → Finset (Cell (base m))) :
    Finset (Cell m) :=
  univ.filter (fun y => (fun i : Fin r => y i.castSucc) ∈ L (y (Fin.last r)))

/-- All boxes, as sets of cells. -/
def boxes {r : ℕ} (m s : Fin r → ℕ) : Finset (Finset (Cell m)) :=
  (Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin (m i)))).image Fintype.piFinset

/-- 2a -/
theorem card_eq_sum_layer {r : ℕ} {m : Fin (r + 1) → ℕ} (S : Finset (Cell m)) :
    S.card = ∑ k, (layer S k).card := by
  have fibe : ∀ k : Fin (m (Fin.last r)), #{y ∈ S | y (Fin.last r) = k} = (layer S k).card := by
    intro k
    -- the image of `layer S k` under `x ↦ ext x k` is exactly the fibre over `k`
    have himage : (layer S k).image (fun x => ext x k) = {y ∈ S | y (Fin.last r) = k} := by
      ext y
      simp only [mem_image, mem_filter, layer, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, Fin.snoc_last ..⟩
      · intro hy
        rcases hy with ⟨hyS, hyk⟩
        -- `y` is `ext (fun i => y i.castSucc) k`
        have e : ext (fun i => y i.castSucc) k = y := by
          funext j
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hl
          · exact Fin.snoc_castSucc ..
          · rw [hl]
            exact (Fin.snoc_last ..).trans hyk.symm
        refine ⟨fun i => y i.castSucc, ?_, e⟩
        rw [e]
        exact hyS
    -- `x ↦ ext x k` is injective, so the image has the same cardinality as the layer
    have hinj : Set.InjOn (fun x => ext x k) (↑(layer S k)) := by
      intro x _ y _ hxy
      funext i
      have h := congrFun hxy i.castSucc
      simpa [ext] using h
    rw [← himage, Finset.card_image_of_injOn hinj]
  -- sum the fibre cardinalities over all heights
  have hf := sum_card_fiberwise_eq_card_filter (s := S) (t := univ)
    (g := fun y => y (Fin.last r))
  -- hf : ∑ j ∈ univ, #{y ∈ S | y last = j} = #{y ∈ S | y last ∈ univ}
  have h2 : #{y ∈ S | y (Fin.last r) ∈ (univ : Finset _)} = S.card := by simp
  rw [h2] at hf
  have h3 : ∑ b ∈ univ, #{y ∈ S | y (Fin.last r) = b} = ∑ k, (layer S k).card :=
    sum_congr rfl fun b _ => fibe b
  rw [h3] at hf
  exact hf.symm

/-- 2b helpers -/
theorem ext_last {r : ℕ} {m : Fin (r + 1) → ℕ} (x : Cell (base m))
    (k : Fin (m (Fin.last r))) : ext x k (Fin.last r) = k := Fin.snoc_last _ _

theorem ext_castSucc {r : ℕ} {m : Fin (r + 1) → ℕ} (x : Cell (base m))
    (k : Fin (m (Fin.last r))) (i : Fin r) : ext x k i.castSucc = x i := Fin.snoc_castSucc _ _ _

theorem ext_eta {r : ℕ} {m : Fin (r + 1) → ℕ} (y : Cell m) :
    y = ext (fun i => y i.castSucc) (y (Fin.last r)) := by
  unfold ext
  funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hl
  · simp
  · rw [hl]; simp

/-- 2b -/
theorem layer_stack {r : ℕ} {m : Fin (r + 1) → ℕ}
    (L : Fin (m (Fin.last r)) → Finset (Cell (base m))) (k : Fin (m (Fin.last r))) :
    layer (stack L) k = L k := by
  ext x
  simp only [layer, stack, mem_filter]
  constructor
  · rintro ⟨_, hx⟩
    simpa [ext_castSucc, ext_last] using hx
  · intro hx
    exact ⟨mem_univ _, by simpa [ext_castSucc, ext_last] using hx⟩

/-- 2c -/
theorem mem_boxes {r : ℕ} {m s : Fin r → ℕ} {B : Finset (Cell m)} :
    B ∈ boxes m s ↔ ∃ T, IsBox s T ∧ Fintype.piFinset T = B := by
  simp only [boxes, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [Fintype.mem_piFinset] at hT
    exact ⟨T, fun i => (Finset.mem_powersetCard.mp (hT i)).2, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT i⟩

/-- 2d -/
theorem box_ext {r : ℕ} {m s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {T T' : (i : Fin r) → Finset (Fin (m i))} (hT : IsBox s T) (hT' : IsBox s T')
    (h : Fintype.piFinset T = Fintype.piFinset T') : T = T' := by
  have hneT : ∀ i : Fin r, ∀ j : Fin r, i ≠ j → (T j).Nonempty := by
    intro i j hij
    exact Finset.card_pos.mp ((hT j).symm ▸ hs j)
  have hneT' : ∀ i : Fin r, ∀ j : Fin r, i ≠ j → (T' j).Nonempty := by
    intro i j hij
    exact Finset.card_pos.mp ((hT' j).symm ▸ hs j)
  funext i
  calc T i = ((Fintype.piFinset T).image (fun x => x i)) := by
        exact (Fintype.eval_image_piFinset T i (hneT i)).symm
    _ = ((Fintype.piFinset T').image (fun x => x i)) := by rw [h]
    _ = T' i := Fintype.eval_image_piFinset T' i (hneT' i)

/-- 2e -/
theorem card_boxes {r : ℕ} (m s : Fin r → ℕ) (hs : ∀ i, 1 ≤ s i) :
    (boxes m s).card = ∏ i, (m i).choose (s i) := by
  have hinj : Set.InjOn Fintype.piFinset
      (↑(Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin (m i)))) :
        Set ((i : Fin r) → Finset (Fin (m i)))) := by
    intro T1 hT1 T2 hT2 hEq
    have hT1' : IsBox s T1 := by
      rw [Finset.mem_coe] at hT1
      rw [Fintype.mem_piFinset] at hT1; intro i
      exact (Finset.mem_powersetCard.mp (hT1 i)).2
    have hT2' : IsBox s T2 := by
      rw [Finset.mem_coe] at hT2
      rw [Fintype.mem_piFinset] at hT2; intro i
      exact (Finset.mem_powersetCard.mp (hT2 i)).2
    exact box_ext hs hT1' hT2' hEq
  calc (boxes m s).card
      = ((Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin (m i)))).image
          Fintype.piFinset).card := rfl
    _ = (Fintype.piFinset fun i => powersetCard (s i) (univ : Finset (Fin (m i)))).card :=
        Finset.card_image_of_injOn hinj
    _ = ∏ i, (powersetCard (s i) (univ : Finset (Fin (m i)))).card := Fintype.card_piFinset _
    _ = ∏ i, ((univ : Finset (Fin (m i))).card).choose (s i) := by
        congr; ext i; exact Finset.card_powersetCard _ _
    _ = ∏ i, (m i).choose (s i) := by congr; ext i; simp

/-- 2f -/
theorem boxes_nonempty {r : ℕ} {m s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) :
    ∀ B ∈ boxes m s, B.Nonempty := by
  intro B hB
  obtain ⟨T, hT, rfl⟩ := mem_boxes.mp hB
  have hne : ∀ i, (T i).Nonempty := fun i =>
    Finset.card_pos.mp ((hT i).symm ▸ hs i)
  choose f hf using hne
  exact ⟨f, by rw [Fintype.mem_piFinset]; intro i; exact hf i⟩

/-- 2g -/
theorem boxFree_iff_free {r : ℕ} {m s : Fin r → ℕ} (S : Finset (Cell m)) :
    BoxFree s S ↔ Layers.Free (boxes m s) S := by
  constructor
  · intro hB T hTmem
    obtain ⟨T', hT', rfl⟩ := mem_boxes.mp hTmem
    exact fun hsub => hB T' hT' hsub
  · intro hF T hT
    exact fun hsub => hF (Fintype.piFinset T) (mem_boxes.mpr ⟨T, hT, rfl⟩) hsub

/-- 2h -/
theorem boxFree_iff_layer {r : ℕ} {m s : Fin (r + 1) → ℕ} (hs : ∀ i, 1 ≤ s i)
    (S : Finset (Cell m)) :
    BoxFree s S ↔ ∀ B ∈ boxes (base m) (base s),
      (univ.filter (fun k => B ⊆ layer S k)).card ≤ s (Fin.last r) - 1 := by
  classical
  -- Helper: snoc'ing a base box with a set of heights is covered iff every height's layer covers it
  have key : ∀ (T₀ : (i : Fin r) → Finset (Fin (base m i))) (K : Finset (Fin (m (Fin.last r)))),
      Fintype.piFinset (Fin.snoc T₀ K) ⊆ S ↔
        ∀ k ∈ K, Fintype.piFinset T₀ ⊆ layer S k := by
    intro T₀ K
    constructor
    · intro hsub k hk x hx
      have hx' : ∀ i, x i ∈ T₀ i := Fintype.mem_piFinset.mp hx
      have hmem : ext x k ∈ Fintype.piFinset (Fin.snoc T₀ K) := by
        rw [Fintype.mem_piFinset]
        intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hl
        · simpa [ext] using hx' i
        · have hlast : ext x k (Fin.last r) = k := ext_last ..
          have hsnoc :
              Fin.snoc (α := fun j => Finset (Fin (m j))) T₀ K (Fin.last r) = K :=
            Fin.snoc_last _ _
          rw [hl, hlast, hsnoc]; exact hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub hmem⟩
    · intro h y hy
      have hy' : ∀ a, y a ∈ Fin.snoc (α := fun j => Finset (Fin (m j))) T₀ K a :=
        Fintype.mem_piFinset.mp hy
      have hK : y (Fin.last r) ∈ K := by simpa using hy' (Fin.last r)
      have hx : (fun i : Fin r => y i.castSucc) ∈ Fintype.piFinset T₀ :=
        Fintype.mem_piFinset.mpr fun i => by simpa using hy' i.castSucc
      have hmemL : (fun i : Fin r => y i.castSucc) ∈ layer S (y (Fin.last r)) := h _ hK hx
      rw [layer, mem_filter] at hmemL
      have heq : y = ext (fun i => y i.castSucc) (y (Fin.last r)) := ext_eta y
      rw [heq]
      exact hmemL.2
  constructor
  · -- forward: BoxFree implies every base box lies in at most s(last)-1 layers
    intro hBF B hB
    by_contra hnot
    obtain ⟨T₀, hT₀, hB0⟩ := mem_boxes.mp hB
    have h1 : 1 ≤ s (Fin.last r) := hs _
    have hge : s (Fin.last r) ≤ (univ.filter (fun k => B ⊆ layer S k)).card := by omega
    obtain ⟨K, hKsub, hKcard⟩ := exists_subset_card_eq hge
    have hIsBox : IsBox s (Fin.snoc (α := fun j => Finset (Fin (m j))) T₀ K) := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | hl
      · simpa using hT₀ j
      · have hsnoc :
            Fin.snoc (α := fun j => Finset (Fin (m j))) T₀ K (Fin.last r) = K :=
          Fin.snoc_last _ _
        rw [hl, hsnoc]; exact hKcard
    have hfill : Fintype.piFinset (Fin.snoc (α := fun j => Finset (Fin (m j))) T₀ K)
        ⊆ S := by
      rw [key]
      intro k hk
      have hk' : B ⊆ layer S k := (mem_filter.mp (hKsub hk)).2
      rw [hB0]
      exact hk'
    exact hBF _ hIsBox hfill
  · -- backward: if no base box lies in s(last) layers, then BoxFree
    intro h T hT hsub
    have hb : Fintype.piFinset (fun j : Fin r => T j.castSucc) ∈ boxes (base m) (base s) := by
      refine mem_boxes.mpr ⟨(fun j : Fin r => T j.castSucc), ?_, rfl⟩
      intro i
      simpa using hT i.castSucc
    have hle := h _ hb
    have hcore : ∀ k ∈ T (Fin.last r),
        Fintype.piFinset (fun j : Fin r => T j.castSucc) ⊆ layer S k := by
      intro k hk x hx
      have hx' : ∀ i, x i ∈ T i.castSucc := Fintype.mem_piFinset.mp hx
      have hmem : ext x k ∈ Fintype.piFinset T := by
        rw [Fintype.mem_piFinset]
        intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hl
        · rw [ext_castSucc]; exact hx' i
        · subst hl
          have hlast : ext x k (Fin.last r) = k := ext_last ..
          rw [hlast]; exact hk
      simp only [layer, mem_filter]
      exact ⟨mem_univ _, hsub hmem⟩
    have hsubF : T (Fin.last r) ⊆
        univ.filter
          (fun k => Fintype.piFinset (fun j : Fin r => T j.castSucc) ⊆ layer S k) := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, hcore k hk⟩
    have hcard : s (Fin.last r) ≤
        (univ.filter
            (fun k => Fintype.piFinset (fun j : Fin r => T j.castSucc) ⊆ layer S k)).card := by
      calc s (Fin.last r) = (T (Fin.last r)).card := (hT _).symm
        _ ≤ (univ.filter
              (fun k => Fintype.piFinset (fun j : Fin r => T j.castSucc) ⊆ layer S k)).card :=
          Finset.card_le_card hsubF
    have h1 : 1 ≤ s (Fin.last r) := hs _
    omega

/-- 2i -/
theorem need_last {r : ℕ} (m s : Fin (r + 1) → ℕ) :
    need m s (Fin.last r) = (s (Fin.last r) - 1) * ∏ i, (base m i).choose (base s i) := by
  have key : ∏ i ∈ univ.filter (· < Fin.last r), (m i).choose (s i)
      = ∏ i : Fin r, (m i.castSucc).choose (s i.castSucc) := by
    rw [Finset.prod_filter]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_last, ite_true]
    rw [ite_eq_right (lt_irrefl _), mul_one]
  show (s (Fin.last r) - 1) * ∏ i ∈ univ.filter (· < Fin.last r), (m i).choose (s i)
      = (s (Fin.last r) - 1) * ∏ i : Fin r, ((base m) i).choose ((base s) i)
  rw [key]

/-- 2j helpers -/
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

private theorem hB_aux {r : ℕ} (m : Fin (r + 1) → ℕ) :
    ∀ j : Fin r, ∏ i ∈ univ.filter ((Fin.castSucc j < ·)), m i
      = m (Fin.last r) * ∏ l ∈ univ.filter (j < ·), m (Fin.castSucc l) := by
  intro j
  have hfeq : (univ.filter (fun i => Fin.castSucc j < i) : Finset (Fin (r+1)))
      = ((univ.filter (fun l => j < l)).image Fin.castSucc) ∪ {Fin.last r} := by
    ext i; constructor
    · intro hi; rw [mem_filter] at hi; obtain ⟨_, hi⟩ := hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
      · refine Finset.mem_union.mpr (Or.inl ?_)
        exact mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mp hi⟩, rfl⟩
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    · intro hi; rw [mem_union] at hi
      cases hi with
      | inl h =>
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
          exact mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hx).2⟩
      | inr h =>
          rw [Finset.mem_singleton] at h; subst h
          exact mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_last j⟩
  have hd : Disjoint ((univ.filter (fun l => j < l)).image Fin.castSucc) ({Fin.last r} : Finset _) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx1
    rw [mem_singleton] at hx2; exact Fin.castSucc_ne_last _ hx2
  calc ∏ i ∈ univ.filter (fun i => Fin.castSucc j < i), m i
      = ∏ i ∈ ((univ.filter (fun l => j < l)).image Fin.castSucc) ∪ {Fin.last r}, m i := by rw [hfeq]
    _ = (∏ i ∈ (univ.filter (fun l => j < l)).image Fin.castSucc, m i)
        * ∏ i ∈ ({Fin.last r} : Finset (Fin (r+1))), m i := Finset.prod_union hd
    _ = (∏ i ∈ (univ.filter (fun l => j < l)).image Fin.castSucc, m i) * m (Fin.last r) := by
        rw [Finset.prod_singleton]
    _ = (∏ l ∈ univ.filter (j < ·), m (Fin.castSucc l)) * m (Fin.last r) := by
        rw [show (∏ i ∈ (univ.filter (fun l => j < l)).image Fin.castSucc, m i)
            = ∏ l ∈ univ.filter (j < ·), m (Fin.castSucc l) from
          Finset.prod_image (f := m) (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
    _ = m (Fin.last r) * ∏ l ∈ univ.filter (j < ·), m (Fin.castSucc l) := by rw [Nat.mul_comm]

/-- 2j -/
theorem formula_succ {r : ℕ} (m s : Fin (r + 1) → ℕ) :
    formula m s = m (Fin.last r) * formula (base m) (base s) + need m s (Fin.last r) := by
  have hlast : ∏ i ∈ univ.filter ((Fin.last r) < ·), m i = 1 := by
    apply prod_eq_one; intro i hi
    rw [mem_filter] at hi
    exfalso
    have h1 : r < (i : ℕ) := by simpa [Fin.lt_def, Fin.val_last] using hi.2
    have h2 : (i : ℕ) < r + 1 := i.isLt
    omega
  have hneed : ∀ j : Fin r, need m s (Fin.castSucc j) = need (base m) (base s) j := by
    intro j
    have hj := hA_aux m s j
    simp only [need]
    rw [hj]
  have hsplit : ∑ k : Fin (r+1), need m s k * ∏ i ∈ univ.filter ((k) < ·), m i
      = ∑ j : Fin r, need m s (Fin.castSucc j) * ∏ i ∈ univ.filter ((Fin.castSucc j < ·)), m i
        + need m s (Fin.last r) * ∏ i ∈ univ.filter ((Fin.last r) < ·), m i := by
    simpa only [need] using
      Fin.sum_univ_castSucc (f := fun k => need m s k * ∏ i ∈ univ.filter ((k) < ·), m i)
  simp only [formula]
  rw [hsplit, hlast]
  have hsum : ∑ j : Fin r, need m s (Fin.castSucc j) * ∏ i ∈ univ.filter ((Fin.castSucc j < ·)), m i
      = m (Fin.last r) * ∑ k : Fin r,
          need (base m) (base s) k * ∏ l ∈ univ.filter ((k) < ·), m (Fin.castSucc l) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro j _
    rw [hneed j, hB_aux m j]; ring
  rw [hsum]; ring

end TallBox.Split
