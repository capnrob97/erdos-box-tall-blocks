import TallBox.Defs

open Finset

namespace TallBox.Layers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- How many of the listed boxes are filled in `A`. -/
def cnt (𝓑 : Finset (Finset α)) (A : Finset α) : ℕ := (𝓑.filter (· ⊆ A)).card

/-- None of the listed boxes is filled in `A`. -/
def Free (𝓑 : Finset (Finset α)) (A : Finset α) : Prop := ∀ B ∈ 𝓑, ¬ B ⊆ A

/-- 1a -/
theorem card_le_add_cnt (𝓑 : Finset (Finset α)) (z : ℕ) (hne : ∀ B ∈ 𝓑, B.Nonempty)
    (hz : ∀ A, Free 𝓑 A → A.card ≤ z) (A : Finset α) : A.card ≤ z + cnt 𝓑 A := by
  classical
  -- One chosen point inside each box that lies in `A`.
  have hne' : ∀ B ∈ 𝓑.filter (· ⊆ A), B.Nonempty :=
    fun B hB => hne B ((Finset.mem_filter.mp hB).1)
  choose f hf using hne'
  -- The chosen points, as a finset of cells.
  let s0 : Finset (Finset α) := 𝓑.filter (· ⊆ A)
  let g : (b : ↥s0) → α := fun b => f b.1 b.2
  let P : Finset α := s0.attach.image g
  have hPsub : P ⊆ A := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact (Finset.mem_filter.mp b.2).2 (hf _ b.2)
  -- Removing the chosen points makes every box in `A` un-filled.
  have hfree : Free 𝓑 (A \ P) := by
    intro B hB hsub
    have hB0 : B ∈ s0 :=
      Finset.mem_filter.mpr ⟨hB, fun x hx => (Finset.mem_sdiff.mp (hsub hx)).1⟩
    have hmem : f B hB0 ∈ P := Finset.mem_image.mpr ⟨⟨B, hB0⟩, Finset.mem_attach _ _, rfl⟩
    -- (chosen point for `B` lies in `P`, but `A \ P` excludes it)
    exact (Finset.mem_sdiff.mp (hsub (hf B hB0))).2 hmem
  have hPcard : P.card ≤ cnt 𝓑 A := by
    have h1 : P.card ≤ s0.attach.card := Finset.card_image_le
    have h2 : s0.attach.card = s0.card := Finset.card_attach
    rw [h2] at h1
    simpa [s0, cnt] using h1
  have key : A.card ≤ (A \ P).card + P.card := by
    have hsub' : A ⊆ (A \ P) ∪ P := by
      intro x hx
      by_cases hP : x ∈ P
      · exact Finset.mem_union.mpr (Or.inr hP)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hP⟩))
    calc A.card ≤ ((A \ P) ∪ P).card := Finset.card_le_card hsub'
      _ ≤ (A \ P).card + P.card := Finset.card_union_le _ _
  calc A.card ≤ (A \ P).card + P.card := key
    _ ≤ z + P.card := Nat.add_le_add_right (hz _ hfree) _
    _ ≤ z + cnt 𝓑 A := Nat.add_le_add_left hPcard _

/-- 1b -/
theorem sum_card_le (𝓑 : Finset (Finset α)) (z u c : ℕ) (hne : ∀ B ∈ 𝓑, B.Nonempty)
    (hz : ∀ A, Free 𝓑 A → A.card ≤ z) (L : Fin c → Finset α)
    (hL : ∀ B ∈ 𝓑, (univ.filter (fun k => B ⊆ L k)).card ≤ u - 1) :
    ∑ k, (L k).card ≤ c * z + (u - 1) * 𝓑.card := by
  classical
  have hkey : ∀ k : Fin c, (L k).card ≤ z + cnt 𝓑 (L k) :=
    fun k => card_le_add_cnt 𝓑 z hne hz (L k)
  have h1 : ∑ k, (L k).card ≤ ∑ k : Fin c, (z + cnt 𝓑 (L k)) := Finset.sum_le_sum (fun k _ => hkey k)
  have h2 : ∑ k : Fin c, (z + cnt 𝓑 (L k))
      = c * z + ∑ B ∈ 𝓑, ∑ k : Fin c, (if B ⊆ L k then 1 else 0) := by
    calc ∑ k : Fin c, (z + cnt 𝓑 (L k))
        = ∑ k : Fin c, z + ∑ k : Fin c, cnt 𝓑 (L k) := by rw [Finset.sum_add_distrib]
      _ = c * z + ∑ k : Fin c, cnt 𝓑 (L k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_id]
      _ = c * z + ∑ k : Fin c, ∑ B ∈ 𝓑, (if B ⊆ L k then 1 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [cnt, Finset.card_filter]
      _ = c * z + ∑ B ∈ 𝓑, ∑ k : Fin c, (if B ⊆ L k then 1 else 0) := by
          congr 1
          exact Finset.sum_comm
  have h3 : ∑ B ∈ 𝓑, ∑ k : Fin c, (if B ⊆ L k then 1 else 0) ≤ (u - 1) * 𝓑.card := by
    calc ∑ B ∈ 𝓑, ∑ k : Fin c, (if B ⊆ L k then 1 else 0)
        = ∑ B ∈ 𝓑, (univ.filter (fun k => B ⊆ L k)).card := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.card_filter]
      _ ≤ ∑ B ∈ 𝓑, (u - 1) := Finset.sum_le_sum hL
      _ = (u - 1) * 𝓑.card := by simp [mul_comm]
  exact Nat.le_trans h1 (by rw [h2]; exact Nat.add_le_add_left h3 _)

/-- Enumerate the boxes of `𝓑` as a function `Fin 𝓑.card → Finset α`. -/
noncomputable def enumBoxes (𝓑 : Finset (Finset α)) : Fin 𝓑.card ≃ { B // B ∈ 𝓑 } :=
  (Fintype.equivOfCardEq (by simp)).symm

theorem boxOf_injective (𝓑 : Finset (Finset α)) :
    Function.Injective (fun i => (enumBoxes 𝓑 i).val) := by
  intro i j h
  exact (enumBoxes 𝓑).injective (Subtype.ext h)

theorem exists_boxOf_eq (𝓑 : Finset (Finset α)) {B : Finset α} (hB : B ∈ 𝓑) :
    ∃ i, (enumBoxes 𝓑 i).val = B := by
  obtain ⟨i, hi⟩ := (enumBoxes 𝓑).surjective ⟨B, hB⟩
  exact ⟨i, congrArg Subtype.val hi⟩


private theorem mul_add_sub_mul {m c z : ℕ} (h : m ≤ c) :
    m * (z + 1) + ((c - m) * z) = c * z + m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  subst hd
  rw [Nat.add_sub_cancel_left]
  ring

/-- 1c -/
theorem exists_layers (𝓑 : Finset (Finset α)) (z u c : ℕ)
    (hone : ∀ B ∈ 𝓑, ∃ A : Finset α, A.card = z + 1 ∧ ∀ B' ∈ 𝓑, B' ⊆ A ↔ B' = B)
    (hfree : ∃ A : Finset α, Free 𝓑 A ∧ A.card = z) (hc : (u - 1) * 𝓑.card ≤ c) :
    ∃ L : Fin c → Finset α, (∀ B ∈ 𝓑, (univ.filter (fun k => B ⊆ L k)).card ≤ u - 1) ∧
      ∑ k, (L k).card = c * z + (u - 1) * 𝓑.card := by
  classical
  obtain ⟨F0, hF0, hF0c⟩ := hfree
  -- One-box set for each box.
  choose A hA using hone
  have hAc : ∀ i : Fin 𝓑.card, (A ((enumBoxes 𝓑 i).val) ((enumBoxes 𝓑 i).prop)).card = z + 1 :=
    fun i => (hA _ _).1
  -- `B ⊆ A i` iff box `i` is exactly `B`.
  have hAx : ∀ B, B ∈ 𝓑 → ∀ i : Fin 𝓑.card,
      B ⊆ A ((enumBoxes 𝓑 i).val) ((enumBoxes 𝓑 i).prop) ↔ B = (enumBoxes 𝓑 i).val := by
    intro B hB i; exact (hA _ _).2 B hB
  -- Slots: pairs `(i, j)` of a box index and a slot below `u - 1`, injected into `Fin c`.
  have hle : 𝓑.card * (u - 1) ≤ c := by rw [Nat.mul_comm]; exact hc
  let φ : Fin 𝓑.card × Fin (u - 1) → Fin c := fun p => Fin.castLE hle (finProdFinEquiv p)
  have hinj : Function.Injective φ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hv : (finProdFinEquiv (i₁, j₁)).val = (finProdFinEquiv (i₂, j₂)).val := by
      simpa [φ] using congrArg Fin.val h
    have heq := finProdFinEquiv.injective (Fin.eq_of_val_eq hv)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 heq.2
  set S : Finset (Fin c) := Finset.image φ Finset.univ with hSdef
  have hScard : S.card = 𝓑.card * (u - 1) := by
    rw [hSdef, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  -- Each occupied slot remembers which box it serves.
  have hex : ∀ k ∈ S, ∃ p : Fin 𝓑.card × Fin (u - 1), φ p = k := by
    intro k hk
    rw [hSdef, Finset.mem_image] at hk
    obtain ⟨p, _, h⟩ := hk
    exact ⟨p, h⟩
  choose slot hslot using hex
  -- The layer function: occupied slots get their box's one-box set; the rest get `F0`.
  -- A real definition (not a `let`) so that it unfolds by `simp only`/`show`.
  let g : Fin c → Finset α := fun k =>
    if h : k ∈ S then A ((enumBoxes 𝓑 (slot k h).1).val) ((enumBoxes 𝓑 (slot k h).1).prop)
      else F0
  have hg_def : ∀ k, g k =
      if h : k ∈ S then A ((enumBoxes 𝓑 (slot k h).1).val) ((enumBoxes 𝓑 (slot k h).1).prop)
        else F0 := fun _ => rfl
  have hg_card : ∀ k, (g k).card = if k ∈ S then z + 1 else z := by
    intro k
    by_cases hkS : k ∈ S
    · simp [hg_def, hkS, hAc]
    · simp [hg_def, hkS, hF0c]
  refine ⟨g, ?_, ?_⟩
  · -- Bound on how many layers fill a given box `B`.
    intro B hB
    obtain ⟨iB, hiB⟩ := exists_boxOf_eq 𝓑 hB
    have key : ∀ k : Fin c, (B ⊆ g k) ↔ ∃ j : Fin (u - 1), φ ((iB, j)) = k := by
      intro k
      constructor
      · intro hsub
        have hkS : k ∈ S := by
          by_contra hnS
          have hneg : g k = F0 := by simp [hg_def, hnS]
          rw [hneg] at hsub
          exact hF0 B hB hsub
        set p : Fin 𝓑.card × Fin (u - 1) := slot k hkS with hpdef
        have hp : φ p = k := hslot k hkS
        have hgk : g k = A ((enumBoxes 𝓑 p.1).val) ((enumBoxes 𝓑 p.1).prop) := by
          rw [hg_def, dif_pos hkS]
        have e1 : B = (enumBoxes 𝓑 p.1).val :=
          (hAx B hB p.1).mp (by rw [← hgk]; exact hsub)
        have hidx : iB = p.1 :=
          boxOf_injective 𝓑 (hiB.trans e1)
        exact ⟨p.2, by subst hidx; simpa using hp⟩
      · intro h
        obtain ⟨j, hj⟩ := h
        have hkS : φ ((iB, j)) ∈ S := Finset.mem_image.mpr ⟨(iB, j), Finset.mem_univ _, rfl⟩
        have e : slot (φ ((iB, j))) hkS = (iB, j) := hinj (hslot _ _)
        have hgk : g (φ ((iB, j))) = A ((enumBoxes 𝓑 iB).val) ((enumBoxes 𝓑 iB).prop) := by
          simp [hg_def, hkS, e]
        rw [← hj, hgk]
        exact (hAx B hB iB).mpr hiB.symm
    have h1 : (univ.filter fun k => B ⊆ g k) =
        Finset.image (fun j : Fin (u - 1) => φ ((iB, j))) Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact key k
    have h2 : Function.Injective (fun j : Fin (u - 1) => φ ((iB, j))) := by
      intro a b hab
      have hv : (finProdFinEquiv ((iB, a))).val = (finProdFinEquiv ((iB, b))).val := by
        simpa [φ] using congrArg Fin.val hab
      have heq := finProdFinEquiv.injective (Fin.eq_of_val_eq hv)
      simp only [Prod.mk.injEq] at heq
      exact heq.2
    rw [h1, Finset.card_image_of_injective _ h2, Finset.card_univ, Fintype.card_fin]
  · -- Sum of the layer sizes.
    have hsplit : ∑ k : Fin c, (g k).card = S.card * (z + 1) + (univ \ S).card * z := by
      have hsd := Finset.sum_sdiff (Finset.subset_univ S)
        (f := fun k => if k ∈ S then z + 1 else z)
      -- hsd : ∑ univ\S f + ∑ S f = ∑ univ f
      have h2 : ∑ k ∈ univ \ S, (if k ∈ S then z + 1 else z) = (univ \ S).card * z := by
        rw [Finset.sum_congr rfl (fun k hk =>
            if_neg ((Finset.mem_sdiff.mp hk).2)), Finset.sum_const,
            Nat.nsmul_eq_mul]
      have h3 : ∑ k ∈ S, (if k ∈ S then z + 1 else z) = S.card * (z + 1) := by
        rw [Finset.sum_congr rfl (fun k hk => if_pos hk), Finset.sum_const,
          Nat.nsmul_eq_mul]
      have h1 : ∑ k : Fin c, (g k).card =
          ∑ k ∈ univ, (if k ∈ S then z + 1 else z) := by
        apply Finset.sum_congr rfl; intro k _; exact hg_card k
      rw [h2, h3] at hsd
      have : ∑ k ∈ univ, (if k ∈ S then z + 1 else z)
          = S.card * (z + 1) + (univ \ S).card * z := by omega
      omega
    have hscard' : (univ \ S).card = c - 𝓑.card * (u - 1) := by
      have hcs := Finset.card_sdiff (s := S) (t := Finset.univ)
      -- hcs : (univ \ S).card = univ.card - (S ∩ univ).card
      rw [Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin] at hcs
      omega
    calc _ = S.card * (z + 1) + (univ \ S).card * z := hsplit
      _ = 𝓑.card * (u - 1) * (z + 1) + (c - 𝓑.card * (u - 1)) * z := by rw [hScard, hscard']
      _ = c * z + 𝓑.card * (u - 1) := mul_add_sub_mul hle
      _ = c * z + (u - 1) * 𝓑.card := by
          rw [show 𝓑.card * (u - 1) = (u - 1) * 𝓑.card from Nat.mul_comm _ _]
/-- 1e -/
theorem exists_one_of_eq (𝓑 : Finset (Finset α)) (z u c : ℕ) (hne : ∀ B ∈ 𝓑, B.Nonempty)
    (hz : ∀ A, Free 𝓑 A → A.card ≤ z) (L : Fin c → Finset α)
    (hL : ∀ B ∈ 𝓑, (univ.filter (fun k => B ⊆ L k)).card ≤ u - 1)
    (heq : ∑ k, (L k).card = c * z + (u - 1) * 𝓑.card) (hpos : 0 < (u - 1) * 𝓑.card) :
    ∃ A : Finset α, A.card = z + 1 ∧ cnt 𝓑 A = 1 := by
  classical
  -- Step 1: the chain of inequalities behind `sum_card_le` is tight at every step.
  have hptwise : ∀ k : Fin c, (L k).card = z + cnt 𝓑 (L k) := by
    intro k
    refine Nat.le_antisymm (card_le_add_cnt 𝓑 z hne hz (L k)) ?_
    by_contra hnk
    push_neg at hnk
    have hlt : ∑ i : Fin c, (L i).card < ∑ i : Fin c, (z + cnt 𝓑 (L i)) :=
      Finset.sum_lt_sum (fun i _ => card_le_add_cnt 𝓑 z hne hz (L i))
        ⟨k, Finset.mem_univ k, hnk⟩
    have e1 : ∑ i : Fin c, (z + cnt 𝓑 (L i))
        = c * z + ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0) := by
      calc ∑ i : Fin c, (z + cnt 𝓑 (L i))
          = ∑ i : Fin c, z + ∑ i : Fin c, cnt 𝓑 (L i) := by rw [Finset.sum_add_distrib]
        _ = c * z + ∑ i : Fin c, cnt 𝓑 (L i) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_id]
        _ = c * z + ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0) := by
            congr 1
            calc ∑ i : Fin c, cnt 𝓑 (L i)
                = ∑ i : Fin c, ((𝓑.filter (· ⊆ L i)).card) := rfl
              _ = ∑ i : Fin c, ∑ B ∈ 𝓑, (if B ⊆ L i then 1 else 0) := by
                  simp only [cnt, Finset.card_filter]
              _ = ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0) := Finset.sum_comm
    have e2 : ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0)
        ≤ (u - 1) * 𝓑.card := by
      calc ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0)
          = ∑ B ∈ 𝓑, ((univ.filter fun k => B ⊆ L k).card) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.card_filter]
        _ ≤ ∑ B ∈ 𝓑, (u - 1) :=
            Finset.sum_le_sum fun B hB => hL B hB
        _ = (u - 1) * 𝓑.card := by simp [mul_comm]
    have hchain : ∑ i : Fin c, (z + cnt 𝓑 (L i)) ≤ ∑ i : Fin c, (L i).card := by
      rw [e1]
      have e3 : c * z + ∑ B ∈ 𝓑, ∑ i : Fin c, (if B ⊆ L i then 1 else 0)
          ≤ c * z + (u - 1) * 𝓑.card := Nat.add_le_add_left e2 _
      rw [heq]
      exact e3
    omega
  -- Step 2: total count of filled boxes across layers is exactly `(u - 1) * 𝓑.card`.
  have hsumcnt : ∑ k : Fin c, cnt 𝓑 (L k) = (u - 1) * 𝓑.card := by
    have h1 : ∑ k : Fin c, (L k).card = ∑ k : Fin c, (z + cnt 𝓑 (L k)) :=
      Finset.sum_congr rfl fun k _ => hptwise k
    rw [h1] at heq
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at heq
    omega
  -- Step 3: some layer has a positive number of filled boxes.
  obtain ⟨k0, hk0⟩ : ∃ k : Fin c, 0 < cnt 𝓑 (L k) := by
    by_contra h
    push_neg at h
    have hzero : ∑ k : Fin c, cnt 𝓑 (L k) = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
    omega
  set A0 : Finset α := L k0 with hA0def
  have hA0card : A0.card = z + cnt 𝓑 A0 := by rw [hA0def]; exact hptwise k0
  -- Step 4: remove one cell from every filled box but a fixed one.
  have hBne : 𝓑.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h => ?_
    rw [h] at hpos
    have hlt := hpos
    simp only [Finset.card_empty, mul_zero] at hlt
    exact Nat.lt_irrefl 0 hlt
  set F : Finset (Finset α) := 𝓑.filter (· ⊆ A0) with hFdef
  have hFeq : cnt 𝓑 A0 = F.card := by rw [hFdef]; rfl
  -- since `cnt 𝓑 A0 > 0`, some box lies inside A0; pick one as B₀
  have hcardF : 0 < F.card := by rwa [← hFeq]
  have hFn : F.Nonempty := Finset.card_pos.mp hcardF
  obtain ⟨B₀, hB₀F⟩ := hFn
  have hB₀mem : B₀ ∈ 𝓑 := (Finset.mem_filter.mp hB₀F).1
  have hB₀sub : B₀ ⊆ A0 := (Finset.mem_filter.mp hB₀F).2
  choose p hp using fun (B : Finset α) (hB : B ∈ 𝓑) => hne B hB
  -- helper: members of `F.erase B₀` are members of 𝓑 and subsets of A0
  have hBof : ∀ b ∈ F.erase B₀, (b : Finset α) ∈ 𝓑 := by
    intro b hb
    rw [hFdef] at hb
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1
  have hAof : ∀ b ∈ F.erase B₀, (b : Finset α) ⊆ A0 := by
    intro b hb
    rw [hFdef] at hb
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
  let P : Finset α :=
    (F.erase B₀).attach.image (fun b => p b.1 (hBof b.1 b.2))
  have hPdef : P = (F.erase B₀).attach.image (fun b => p b.1 (hBof b.1 b.2)) := rfl
  have hPsub : P ⊆ A0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact hAof b.1 (by simpa using hb) (hp b.1 _)
  set S : Finset α := A0 \ P with hSdef
  have hkey : ∀ (P Q : Finset α), P ⊆ Q → (Q \ P).card = Q.card - P.card := by
    intro P Q hPQ
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPQ]
  have hScard_ge : z + 1 ≤ S.card := by
    have h1 : A0.card ≤ S.card + P.card := by
      calc A0.card ≤ (S ∪ P).card := Finset.card_le_card (by
          intro x hx
          by_cases hP : x ∈ P
          · exact Finset.mem_union.mpr (Or.inr hP)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hP⟩)))
        _ ≤ S.card + P.card := Finset.card_union_le _ _
    have h2 : P.card ≤ F.card - 1 := by
      calc P.card ≤ (F.erase B₀).attach.card := Finset.card_image_le
        _ = (F.erase B₀).card := Finset.card_attach
        _ = F.card - 1 := Finset.card_erase_of_mem hB₀F
    omega
  -- Step 5: exactly one box survives in `S`.
  have hone : ∀ B ∈ 𝓑, B ⊆ S → B = B₀ := by
    intro B hB hBS
    by_contra hneq
    have hBF : B ∈ F := by
      rw [hFdef]
      exact Finset.mem_filter.mpr ⟨hB, Finset.Subset.trans hBS Finset.sdiff_subset⟩
    set eB : B ∈ F.erase B₀ := Finset.mem_erase.mpr ⟨hneq, hBF⟩
    have hmem : p B (hBof B eB) ∈ P := by
      rw [hPdef]
      refine Finset.mem_image.mpr
        ⟨⟨B, eB⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hBS (hp B (hBof B eB)))).2 hmem
  have hcntle : cnt 𝓑 S ≤ 1 := by
    have hsub : 𝓑.filter (fun B => B ⊆ S) ⊆ ({B₀} : Finset (Finset α)) := by
      intro B hB
      obtain ⟨hBmem, hBS⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_singleton.mpr (hone B hBmem hBS)
    calc cnt 𝓑 S = ((𝓑.filter fun B => B ⊆ S)).card := rfl
      _ ≤ ({B₀} : Finset (Finset α)).card := Finset.card_le_card hsub
      _ = 1 := by simp
  -- Step 6: `S` is not free, so its count is exactly one.
  have hnotfree : ¬ Free 𝓑 S := by
    intro hfr
    have := hz S hfr
    omega
  have hcntpos : 0 < cnt 𝓑 S := by
    have hex : ∃ B ∈ 𝓑, B ⊆ S := by
      have hnf := hnotfree
      rw [Free] at hnf
      push_neg at hnf
      exact hnf
    rw [show cnt 𝓑 S = (𝓑.filter fun B => B ⊆ S).card from rfl,
        Finset.card_pos, Finset.filter_nonempty_iff]
    exact hex
  -- Step 7 prep: since `S` is not free, some box lies inside it; by `hone` that box is `B₀`.
  have hB0S : B₀ ⊆ S := by
    obtain ⟨B, hBmem, hBS⟩ : ∃ B ∈ 𝓑, B ⊆ S := by
      have hnf := hnotfree
      rw [Free] at hnf
      push_neg at hnf
      exact hnf
    rwa [← hone B hBmem hBS]
  -- Step 7: exactly `z + 1` cells remain.
  have hScard : S.card = z + 1 := by
    refine Nat.le_antisymm ?_ hScard_ge
    by_contra hgt
    push_neg at hgt  -- hgt : z + 1 < S.card
    obtain ⟨y, hyB0⟩ := hne B₀ hB₀mem
    have hyS : y ∈ S := hB0S hyB0
    set T : Finset α := S \ {y} with hTdef
    -- `T` still has at least `z + 1` cells...
    have hTcard : T.card = S.card - 1 := by
      rw [hTdef]
      have := hkey {y} S (Finset.singleton_subset_iff.mpr hyS)
      rw [Finset.card_singleton] at this
      exact this
    -- ...but `T` is free: any box inside it lies in `S`, so it equals `B₀` by `hone`,
    -- and then `y ∈ B₀ ⊆ T`, contradicting `y ∉ T`.
    have hTfree : Free 𝓑 T := by
      intro B hBmem hBT
      have hBeq : B = B₀ := hone B hBmem (Finset.Subset.trans hBT Finset.sdiff_subset)
      subst hBeq
      have hyT : y ∈ T := hBT hyB0
      rw [hTdef, Finset.mem_sdiff] at hyT
      exact hyT.2 (Finset.mem_singleton_self y)
    -- `hz` then bounds `T.card ≤ z`, contradicting `z + 1 < S.card`.
    have := hz T hTfree
    omega
  -- Step 8: `S` contains exactly the box `B₀`, so its count is 1.
  have hB0S : B₀ ⊆ S := by
    obtain ⟨B, hBmem, hBS⟩ : ∃ B ∈ 𝓑, B ⊆ S := by
      rw [Free] at hnotfree
      push_neg at hnotfree
      exact hnotfree
    rwa [← hone B hBmem hBS]
  have hcnt1 : cnt 𝓑 S = 1 := by
    have hf : 𝓑.filter (fun B => B ⊆ S) = {B₀} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hBmem, hBS⟩
        exact hone B hBmem hBS
      · intro hBeq
        rw [hBeq]
        exact ⟨hB₀mem, hB0S⟩
    rw [show cnt 𝓑 S = (𝓑.filter fun B => B ⊆ S).card from rfl, hf]
    exact Finset.card_singleton B₀
  exact ⟨S, hScard, hcnt1⟩

open Finset Classical

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Helper 1 (Nat arithmetic): from `v * (n + 1) < c` derive `n * v ≤ c - (v + 1)`. -/
theorem nat_ineq_step (n v c : ℕ) (hc : v * (n + 1) < c) : n * v ≤ c - (v + 1) := by
  have h2 : n * v + (v + 1) ≤ c := by
    have h1 : n * v + (v + 1) = v * (n + 1) + 1 := by ring
    rw [h1]
    exact Nat.succ_le_of_lt hc
  omega

/-- Helper 2 (Nat arithmetic): the final sum identity. -/
theorem nat_sum_step (u n : ℕ) (hu : 1 ≤ u) : u + n * (u - 1) = (u - 1) * (n + 1) + 1 := by
  rcases Nat.exists_eq_add_of_le hu with ⟨v, rfl⟩
  have h : 1 + v - 1 = v := by simp
  rw [h]
  ring

/-- Equivalence between the complement subtype and the filter finset coercion. -/
def complEquiv (c u : ℕ) (U : Finset (Fin c)) :
    {k : Fin c // k ∉ U} ≃ ↥(univ.filter fun k => k ∉ U) :=
  { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
    invFun := fun y => ⟨y.val, (Finset.mem_filter.mp y.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Helper 3: the subtype `{k : Fin c // k ∉ U}` has cardinality `c - u`. -/
theorem card_compl_fin (c u : ℕ) (U : Finset (Fin c)) (hU : U.card = u) :
    Fintype.card {k : Fin c // k ∉ U} = c - u := by
  have h1 : Fintype.card {k : Fin c // k ∉ U} = (univ.filter fun k => k ∉ U).card := by
    rw [Fintype.card_congr (complEquiv c u U), Fintype.card_coe]
  have h2 : (univ.filter (fun k => k ∉ U) : Finset (Fin c)).card = c - u := by
    rw [show univ.filter (fun k => k ∉ U) = univ \ U from by ext x; simp, card_sdiff]
    have : (U ∩ univ : Finset (Fin c)) = U := by ext x; simp
    rw [this, card_univ, Fintype.card_fin, hU]
  exact h1.trans h2

end


/-- 1d -/
theorem exists_layers_one (𝓑 : Finset (Finset α)) (z u c : ℕ) (hu : 1 ≤ u)
    (hone : ∀ B ∈ 𝓑, ∃ A : Finset α, A.card = z + 1 ∧ ∀ B' ∈ 𝓑, B' ⊆ A ↔ B' = B)
    (hfree : ∃ A : Finset α, Free 𝓑 A ∧ A.card = z) (hc : (u - 1) * 𝓑.card < c)
    (B₀ : Finset α) (hB₀ : B₀ ∈ 𝓑) (U : Finset (Fin c)) (hU : U.card = u) :
    ∃ L : Fin c → Finset α, (∀ k, B₀ ⊆ L k ↔ k ∈ U) ∧
      (∀ B ∈ 𝓑, B ≠ B₀ → (univ.filter (fun k => B ⊆ L k)).card ≤ u - 1) ∧
      ∑ k, (L k).card = c * z + (u - 1) * 𝓑.card + 1 := by
  classical
  -- Step 0: one-box sets and a free set.
  choose A hA using hone
  obtain ⟨F0, hF0free, hF0c⟩ := hfree
  have hb₀ : ∀ B ∈ 𝓑, (B ⊆ A B₀ hB₀ ↔ B = B₀) := (hA B₀ hB₀).2
  -- Step 1: slots `N × Fin (u - 1)` with `N = 𝓑.erase B₀`.
  let N : Finset (Finset α) := 𝓑.erase B₀
  have hNcard : N.card = 𝓑.card - 1 := Finset.card_erase_of_mem hB₀
  have hNmem : ∀ {B : Finset α}, B ∈ N ↔ B ∈ 𝓑 ∧ B ≠ B₀ := by
    intro B; rw [Finset.mem_erase]; exact and_comm
  -- Step 2: arithmetic, then the injection of slots into layers outside `U`.
  have hcardB0 : 1 ≤ 𝓑.card := Finset.one_le_card.mpr ⟨B₀, hB₀⟩
  obtain ⟨n, hn⟩ : ∃ n, 𝓑.card = n + 1 := by
    rcases Nat.exists_eq_add_of_le hcardB0 with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have efin : u + N.card * (u - 1) = (u - 1) * 𝓑.card + 1 := by
    rw [hNcard, hn]
    exact nat_sum_step u n hu
  obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := by
    rcases Nat.exists_eq_add_of_le hu with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hc' : v * (n + 1) < c := by rw [hn] at hc; rwa [hv] at hc
  have hineq : n * v ≤ c - u := by
    rw [hv]; exact nat_ineq_step n v c hc'
  have hcardSub : Fintype.card {B // B ∈ N} = N.card := Fintype.card_coe N
  have hle : Fintype.card ({B // B ∈ N} × Fin (u - 1)) ≤
      Fintype.card {k : Fin c // k ∉ U} := by
    rw [Fintype.card_prod, hcardSub, hNcard]
    simp only [Fintype.card_fin]
    have hgoal : (𝓑.card - 1) * (u - 1) = n * v := by
      rw [hn, hv, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hgoal, card_compl_fin c u U hU]
    exact hineq
  obtain ⟨φ⟩ : Nonempty ({B // B ∈ N} × Fin (u - 1) ↪ {k : Fin c // k ∉ U}) :=
    Function.Embedding.nonempty_of_card_le hle
  let ψ : {B // B ∈ N} × Fin (u - 1) → Fin c := fun p => Subtype.val (φ p)
  have hinjψ : Function.Injective ψ := by
    intro p q hpq
    exact φ.injective (Subtype.ext hpq)
  have hnotU : ∀ p, ψ p ∉ U := fun p => (φ p).2
  -- Step 3: the layer assignment `L`. Use bindered dite for clean unfolding.
  let L : Fin c → Finset α := fun k =>
    if h₁ : k ∈ U then A B₀ hB₀ else
      if h₂ : ∃ p : {B // B ∈ N} × Fin (u - 1), ψ p = k then
        A h₂.choose.1.val ((hNmem.mp h₂.choose.1.2).1) else F0
  have hg_U : ∀ k, k ∈ U → L k = A B₀ hB₀ := by
    intro k hk
    show (if _h₁ : k ∈ U then A B₀ hB₀ else _) = A B₀ hB₀
    rw [dite_eq_left hk]
  have hg_phi : ∀ p, L (ψ p) = A p.1.val ((hNmem.mp p.1.2).1) := by
    intro p
    show (if _h₁ : ψ p ∈ U then A B₀ hB₀ else _) =
      A p.1.val ((hNmem.mp p.1.2).1)
    rw [dite_eq_right (hnotU p)]
    have hex' : ∃ q : {B // B ∈ N} × Fin (u - 1), ψ q = ψ p := ⟨p, rfl⟩
    rw [dite_eq_left hex']
    have hcp : hex'.choose = p := hinjψ (Classical.choose_spec hex')
    rw [hcp]
  have hg_rest : ∀ k, k ∉ U → (∀ p, ψ p ≠ k) → L k = F0 := by
    intro k hkU hk
    show (if _h₁ : k ∈ U then A B₀ hB₀ else _) = F0
    rw [dite_eq_right hkU]
    have hnex : ¬(∃ q : {B // B ∈ N} × Fin (u - 1), ψ q = k) :=
      fun hex => match hex with | ⟨q, hq⟩ => hk q hq
    rw [dite_eq_right hnex]
  -- Step 4: first property.
  have prop1 : ∀ k, B₀ ⊆ L k ↔ k ∈ U := by
    intro k
    constructor
    · intro hsub
      by_contra hkU
      have hnotF0free : ¬(B₀ ⊆ F0) := hF0free B₀ hB₀
      by_cases hex : ∃ p : {B // B ∈ N} × Fin (u - 1), ψ p = k
      · obtain ⟨p, hp⟩ := hex
        have hgk : L k = A p.1.val ((hNmem.mp p.1.2).1) := by rw [← hp]; exact hg_phi p
        rw [hgk] at hsub
        have hBeq : B₀ = p.1.val := ((hA p.1.val (hNmem.mp p.1.2).1).2 B₀ hB₀).mp hsub
        exact (hNmem.mp p.1.2).2 hBeq.symm
      · have hgk : L k = F0 := hg_rest k hkU (fun q hq => hex ⟨q, hq⟩)
        rw [hgk] at hsub
        exact absurd hsub hnotF0free
    · intro hkU
      rw [hg_U k hkU]
      exact (hb₀ B₀ hB₀).mpr rfl
  -- Step 5: second property.
  have prop2 : ∀ B ∈ 𝓑, B ≠ B₀ → (univ.filter (fun k => B ⊆ L k)).card ≤ u - 1 := by
    intro B hB hBne
    have hNB : B ∈ N := hNmem.mpr ⟨hB, hBne⟩
    -- `F0` contains no box of `𝓑`.
    have hnoF : ∀ C ∈ 𝓑, ¬(C ⊆ F0) := fun C hC => hF0free C hC
    -- containment in the image of `j ↦ ψ ⟨B, _⟩ j`
    have hsub : univ.filter (fun k => B ⊆ L k) ⊆
        Finset.image (fun j : Fin (u - 1) => ψ ⟨⟨B, hNB⟩, j⟩) Finset.univ := by
      intro k hk
      simp only [mem_filter] at hk
      obtain ⟨hku, hsub'⟩ := hk
      have hnotUk : k ∉ U := by
        by_contra hkU
        rw [hg_U k hkU] at hsub'
        exact hBne ((hb₀ B hB).mp hsub')
      by_cases hex : ∃ p : {B // B ∈ N} × Fin (u - 1), ψ p = k
      · obtain ⟨p, hp⟩ := hex
        have hgk : L k = A p.1.val ((hNmem.mp p.1.2).1) := by rw [← hp]; exact hg_phi p
        rw [hgk] at hsub'
        have hBeq : B = p.1.val := ((hA p.1.val (hNmem.mp p.1.2).1).2 B hB).mp hsub'
        have hpair : (⟨⟨B, hNB⟩, p.2⟩ : {B // B ∈ N} × Fin (u - 1)) = p :=
          Prod.ext (Subtype.ext hBeq) rfl
        have himg : ψ ⟨⟨B, hNB⟩, p.2⟩ = k := by rw [hpair]; exact hp
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p.2)
      · have hgk : L k = F0 := hg_rest k hnotUk (fun q hq => hex ⟨q, hq⟩)
        rw [hgk] at hsub'
        exact absurd hsub' (hnoF B hB)
    calc (univ.filter fun k => B ⊆ L k).card
        ≤ (Finset.image (fun j : Fin (u - 1) => ψ ⟨⟨B, hNB⟩, j⟩) Finset.univ).card :=
          Finset.card_le_card hsub
      _ ≤ Fintype.card (Fin (u - 1)) := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_le_univ _
          · intro j₁ j₂ hj
            have hp : (⟨⟨B, hNB⟩, j₁⟩ : {B // B ∈ N} × Fin (u - 1)) = ⟨⟨B, hNB⟩, j₂⟩ :=
              φ.injective (Subtype.ext hj)
            exact congrArg Prod.snd hp
      _ = u - 1 := Fintype.card_fin (u - 1)
  -- Step 6: the sum.
  have notMemImg : ∀ {k : Fin c}, k ∈ U → k ∉ univ.image ψ := by
    intro k hkU hkm
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hkm
    have hpkU : ψ p ∈ U := by rw [hp]; exact hkU
    exact hnotU p hpkU
  let T : Finset (Fin c) := U ∪ univ.image ψ
  have hdisj : Disjoint U (univ.image ψ) := by
    rw [Finset.disjoint_left]
    intro k hkU
    exact fun h => notMemImg hkU h
  have hTU : T.card = u + N.card * (u - 1) := by
    simp only [T]
    rw [Finset.card_union_of_disjoint hdisj, hU,
      Finset.card_image_of_injective _ hinjψ, Finset.card_univ, Fintype.card_prod,
      hcardSub, Fintype.card_fin]
  -- per-layer cardinality: `z + 1` on the tagged layers `T`, else `z`
  have hLcard : ∀ k, (L k).card = z + if k ∈ T then 1 else 0 := by
    intro k
    by_cases hkU : k ∈ U
    · have hkT : k ∈ T := Finset.mem_union.mpr (Or.inl hkU)
      rw [hg_U k hkU]
      have hite : (if k ∈ T then (1 : ℕ) else 0) = 1 := by simp [hkT]
      rw [hite]
      exact (hA B₀ hB₀).1
    · by_cases hex : ∃ p : {B // B ∈ N} × Fin (u - 1), ψ p = k
      · obtain ⟨p, hp⟩ := hex
        have hkT : k ∈ T :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩))
        have hite : (if k ∈ T then (1 : ℕ) else 0) = 1 := by simp [hkT]
        rw [hite]
        have hgk : L k = A p.1.val ((hNmem.mp p.1.2).1) := by rw [← hp]; exact hg_phi p
        rw [hgk]
        exact (hA _ _).1
      · have hkT : ¬(k ∈ T) := by
          simp only [T, Finset.mem_union]
          rintro (h | h)
          · exact hkU h
          · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
            exact hex ⟨p, hp⟩
        have hite : (if k ∈ T then (1 : ℕ) else 0) = 0 := by simp [hkT]
        rw [hite, Nat.add_zero]
        have hF0 : L k = F0 := hg_rest k hkU (fun q hq => hex ⟨q, hq⟩)
        rw [hF0, hF0c]
  have hsum : ∑ k : Fin c, (L k).card = c * z + T.card := by
    have h1 : ∑ k : Fin c, (L k).card = ∑ k : Fin c, (z + if k ∈ T then 1 else 0) :=
      Finset.sum_congr rfl fun k _ => hLcard k
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hu' : (Finset.univ : Finset (Fin c)).card = c := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hu']
    have hsum2 : ∑ k : Fin c, (if k ∈ T then 1 else 0) = T.card := by
      rw [Finset.sum_boole]
      simp
    rw [hsum2]
    simp
  refine ⟨L, prop1, prop2, ?_⟩
  rw [hsum, hTU, efin]
  omega

end TallBox.Layers
