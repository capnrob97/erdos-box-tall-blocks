import TallBox.Defs
import TallBox.Layers
import TallBox.Split
import TallBox.Formula

open Finset

namespace TallBox.Tall

open TallBox.Split

/-- Relabel the coordinates in every direction. -/
def move {r : ℕ} {m : Fin r → ℕ} (e : (i : Fin r) → Equiv.Perm (Fin (m i))) (A : Finset (Cell m)) :
    Finset (Cell m) :=
  A.image (fun x i => e i (x i))

/-- 5a -/
theorem oneBox_iff_cnt {r : ℕ} {m s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) (A : Finset (Cell m)) :
    OneBox s A ↔ Layers.cnt (boxes m s) A = 1 := by
  simp only [OneBox, Layers.cnt]
  constructor
  · rintro ⟨T, ⟨hT, hTA⟩, hu⟩
    rw [Finset.card_eq_one]
    refine ⟨Fintype.piFinset T, ?_⟩
    have key : ∀ B ∈ (boxes m s).filter (· ⊆ A), B = Fintype.piFinset T := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBmem, hBA⟩
      rcases mem_boxes.mp hBmem with ⟨T', hT', rfl⟩
      have : IsBox s T' ∧ Fintype.piFinset T' ⊆ A := ⟨hT', hBA⟩
      exact congrArg _ (hu T' this)
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hBin; exact key B hBin
    · intro hBeq
      have : Fintype.piFinset T ∈ (boxes m s).filter (· ⊆ A) :=
        Finset.mem_filter.mpr ⟨(mem_boxes.mpr ⟨T, hT, rfl⟩), hTA⟩
      exact hBeq ▸ this
  · intro hc
    rw [Finset.card_eq_one] at hc
    rcases hc with ⟨B, hB⟩
    have hBin : B ∈ (boxes m s).filter (· ⊆ A) := by rw [hB]; exact mem_singleton_self _
    rcases Finset.mem_filter.mp hBin with ⟨hBmem, hBA⟩
    rcases mem_boxes.mp hBmem with ⟨T, hT, hB'⟩  -- hB' : Fintype.piFinset T = B
    refine ⟨T, ⟨hT, ?_⟩, ?_⟩
    · rw [hB']; exact hBA
    · intro T' hT'
      have hkey : ∀ C ∈ (boxes m s).filter (· ⊆ A), C = Fintype.piFinset T := by
        intro C hC
        rw [hB, Finset.mem_singleton] at hC
        exact hC.trans hB'.symm
      have hCin : Fintype.piFinset T' ∈ (boxes m s).filter (· ⊆ A) :=
        Finset.mem_filter.mpr ⟨(mem_boxes.mpr ⟨T', hT'.1, rfl⟩), hT'.2⟩
      exact box_ext hs hT'.1 hT (hkey _ hCin)

/-- Helper: two finsets of `Fin n` with equal card are related by a permutation. -/
private theorem exists_perm_finset {n : ℕ} (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    ∃ e : Equiv.Perm (Fin n), P.image e = Q := by
  have e0 : {x // x ∈ P} ≃ {y // y ∈ Q} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨e0.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨x, hxP, rfl⟩
    exact Equiv.extendSubtype_mem e0 x hxP
  · rw [Finset.card_image_of_injective _ (e0.extendSubtype).injective]
    simp [h]

/-- 5b -/
theorem exists_perm {r : ℕ} {m s : Fin r → ℕ} {T T' : (i : Fin r) → Finset (Fin (m i))}
    (hT : IsBox s T) (hT' : IsBox s T') :
    ∃ e : (i : Fin r) → Equiv.Perm (Fin (m i)), ∀ i, (T i).image (e i) = T' i := by
  have hcard : ∀ i, (T i).card = (T' i).card := fun i => by rw [hT i, hT' i]
  choose e he using fun i => exists_perm_finset (T i) (T' i) (hcard i)
  exact ⟨e, he⟩

private theorem move_injective {r : ℕ} {m : Fin r → ℕ}
    (e : (i : Fin r) → Equiv.Perm (Fin (m i))) :
    Function.Injective (fun x : Cell m => fun i => e i (x i)) := by
  intro x y hxy
  have hi := congrFun hxy
  funext i
  exact (e i).injective (hi i)

private theorem mem_move_image {r : ℕ} {m : Fin r → ℕ}
    (e : (i : Fin r) → Equiv.Perm (Fin (m i))) (x : Cell m) (A : Finset (Cell m)) :
    (fun i => e i (x i)) ∈ move e A ↔ x ∈ A := by
  have hkey : ∀ y, ((fun i => e i (y i)) ∈ move e A ↔ y ∈ A) := by
    intro y
    simp only [move]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hxy⟩
      have hwy : w = y := funext (fun i => (e i).injective (congrFun hxy i))
      exact hwy ▸ hw
    · intro hy
      exact ⟨y, hy, rfl⟩
  exact hkey x

/-- 5c -/
theorem card_move {r : ℕ} {m : Fin r → ℕ} (e : (i : Fin r) → Equiv.Perm (Fin (m i)))
    (A : Finset (Cell m)) : (move e A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  have hi := congrFun hxy
  funext i
  exact (e i).injective (hi i)

/-- 5d -/
theorem piFinset_image_subset_move {r : ℕ} {m : Fin r → ℕ}
    (e : (i : Fin r) → Equiv.Perm (Fin (m i))) (T : (i : Fin r) → Finset (Fin (m i)))
    (A : Finset (Cell m)) :
    Fintype.piFinset (fun i => (T i).image (e i)) ⊆ move e A ↔ Fintype.piFinset T ⊆ A := by
  constructor
  · intro h x hx0
    have hxT := Fintype.mem_piFinset.mp hx0
    have hmem : (fun i => e i (x i)) ∈ move e A :=
      h (Fintype.mem_piFinset.mpr (by intro i; exact Finset.mem_image_of_mem (e i) (hxT i)))
    exact (mem_move_image e x A).mp hmem
  · intro h y hy
    let x : Cell m := fun i => (e i).symm (y i)
    have hxT : ∀ i, x i ∈ T i := by
      intro i
      have hi := Fintype.mem_piFinset.mp hy i
      rcases Finset.mem_image.mp hi with ⟨w, hw, hw'⟩
      have hxwi : x i = w := by
        show (e i).symm (y i) = w
        rw [← hw']
        exact Equiv.apply_symm_apply _ _
      rw [hxwi]
      exact hw
    have hxy : (fun i => e i (x i)) = y := by
      funext i
      show e i ((e i).symm (y i)) = y i
      exact Equiv.apply_symm_apply _ _
    rw [← hxy]
    exact (mem_move_image e x A).mpr (h (Fintype.mem_piFinset.mpr hxT))

/-- Helper: pulling a finset back along an equivalence and pushing it forward gives it back. -/
private theorem invImage_image_eq {r : ℕ} {m : Fin r → ℕ}
    (e : (i : Fin r) → Equiv.Perm (Fin (m i)))
    (T' : (i : Fin r) → Finset (Fin (m i))) :
    (fun i => ((T' i).image (e i).symm).image (e i)) = T' := by
  funext i
  rw [← Finset.image_comp]
  simp

/-- 5e -/
theorem oneBox_everywhere {r : ℕ} {m s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) {A : Finset (Cell m)}
    (hA : OneBox s A) :
    ∀ B ∈ boxes m s, ∃ A' : Finset (Cell m), A'.card = A.card ∧
      ∀ B' ∈ boxes m s, B' ⊆ A' ↔ B' = B := by
  rcases hA with ⟨T₀, ⟨hT₀, hTA⟩, hu⟩
  intro B hBmem
  rcases mem_boxes.mp hBmem with ⟨T₁, hT₁, rfl⟩
  rcases exists_perm hT₀ hT₁ with ⟨e, he⟩
  refine ⟨move e A, card_move e A, ?_⟩
  intro B' hB'mem
  constructor
  · intro hsubA'
    rcases mem_boxes.mp hB'mem with ⟨T', hT', hB''⟩
    -- a box whose forward image under `e` lies in `move e A` equals `T₀`
    have key : ∀ T, IsBox s T → Fintype.piFinset (fun i => ((T i).image (e i))) ⊆ move e A
        → T = T₀ := by
      intro T hT hsub
      -- 5d turns the subset of `move e A` into a subset of `A`; then uniqueness applies
      exact hu T ⟨hT, (piFinset_image_subset_move e T A).mp hsub⟩
    have hS : IsBox s (fun i => ((T' i).image (e i).symm)) := by
      intro i
      show ((T' i).image (e i).symm).card = s i
      rw [Finset.card_image_of_injective _ ((e i).symm.injective)]
      exact hT' i
    -- the box of `B'` lies inside `move e A`
    have hmove : Fintype.piFinset T' ⊆ move e A := by
      rw [hB'']
      exact hsubA'
    -- the pullback of `T'` forward-images back to `T'`, so it lies inside `move e A`
    have hsubA : Fintype.piFinset (fun i => (((T' i).image (e i).symm).image (e i))) ⊆ move e A := by
      rw [invImage_image_eq]
      exact hmove
    have hST0 : (fun i => ((T' i).image (e i).symm)) = T₀ :=
      key _ hS hsubA
    -- pushing the pullback back along `e` recovers `T'`, which is then exactly `T₁`
    have hpull : ∀ i, ((fun j => ((T' j).image (e j).symm)) i).image (e i) = T' i :=
      fun i => congrFun (invImage_image_eq e _) i
    have hST1 : T' = T₁ := funext (fun i => by
      calc T' i = ((T' i).image (e i).symm).image (e i) := (hpull i).symm
        _ = (T₀ i).image (e i) := congrArg (·.image (e i)) (congrFun hST0 i)
        _ = T₁ i := he i)
    rw [← hB'', hST1]
  · intro hBeq
    have : Fintype.piFinset T₁ ⊆ move e A := by
      have h1 : Fintype.piFinset (fun i => ((T₀ i).image (e i))) ⊆ move e A :=
        (piFinset_image_subset_move e T₀ A).mpr hTA
      rw [funext he] at h1
      exact h1
    rwa [hBeq]

end TallBox.Tall
