module

public import NearTriangulations.TwoCopyRelation
public import NearTriangulations.WordToOrientation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Linear

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Relation Word TwoCopyRelation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

private theorem exists_linear_order_of_acyclic {A : Type*} {r : A → A → Prop}
    (hr : ∀ a, ¬TransGen r a a) :
    ∃ order : LinearOrder A, letI := order; ∀ ⦃a b⦄, r a b → a < b := by
  classical
  letI : IsPartialOrder A (ReflTransGen r) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
      antisymm := fun a b hab hba => by
        rcases reflTransGen_iff_eq_or_transGen.1 hab with h | h
        · exact h.symm
        · exact (hr a (h.trans_left hba)).elim }
  obtain ⟨s, hs, he⟩ := extend_partialOrder (ReflTransGen r)
  letI : LinearOrder A :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel _ }
  refine ⟨inferInstance, ?_⟩
  intro a b hab
  exact lt_of_le_of_ne (he a b (.single hab)) (fun h => hr a (.single (h.symm ▸ hab)))

section Blocks

variable [DecidableEq V]

private def eraseCopy : Sum V V → V := Sum.elim id id

private theorem pairFilter_append (x y : V) (a b : List V) :
    pairFilter x y (a ++ b) = pairFilter x y a ++ pairFilter x y b := by
  simp [pairFilter]

private theorem alternates_comm (w : List V) (x y : V) :
    Alternates w x y ↔ Alternates w y x := by
  change (pairFilter x y w).IsChain _ ↔ (pairFilter y x w).IsChain _
  rw [pairFilter_comm]

private structure CopyBlock (O : Orientation G) where
  word : List V
  covers : ∀ x, x ∈ word
  edge_trace : ∀ ⦃x y⦄, O.arc x y → pairFilter x y word = [x, y, x, y]

variable [Fintype V]

private def sortedCopies [LinearOrder (Sum V V)] : List (Sum V V) :=
  Finset.univ.sort (· ≤ ·)

private def copyWord [LinearOrder (Sum V V)] : List V :=
  sortedCopies.map eraseCopy

omit [DecidableEq V] in
private theorem copyWord_covers [LinearOrder (Sum V V)] (x : V) : x ∈ copyWord := by
  apply List.mem_map.2
  exact ⟨.inl x, by simp [sortedCopies, Finset.mem_sort], rfl⟩

private theorem copyWord_trace [LinearOrder (Sum V V)] (x y : V) (copies : List (Sum V V))
    (hSorted : copies.SortedLT) (hMem : ∀ z, z ∈ copies ↔ eraseCopy z = x ∨ eraseCopy z = y) :
    pairFilter x y copyWord = copies.map eraseCopy := by
  unfold pairFilter copyWord
  rw [List.filter_map]
  congr 1
  have hSortedFilter : (sortedCopies.filter (fun z => decide (eraseCopy z = x ∨ eraseCopy z = y))).SortedLT :=
    List.sortedLT_iff_pairwise.2 ((Finset.univ.sortedLT_sort).pairwise.sublist List.filter_sublist)
  refine List.SortedLT.eq_of_mem_iff hSortedFilter hSorted ?_
  intro z
  simp [sortedCopies, Finset.mem_sort, hMem]

private theorem sorted_four {A : Type*} [LinearOrder A] {a b c d : A}
    (hab : a < b) (hbc : b < c) (hcd : c < d) : ([a, b, c, d] : List A).SortedLT := by
  exact List.sortedLT_iff_pairwise.2 (by
    simp [hab, hbc, hcd, hab.trans hbc, hbc.trans hcd, hab.trans (hbc.trans hcd)])

private def blockOfOrder [LinearOrder (Sum V V)]
    (hRel : ∀ ⦃a b⦄, relation O a b → a < b) : CopyBlock O where
  word := copyWord
  covers := copyWord_covers
  edge_trace := by
    intro x y h
    obtain ⟨h₁, h₂, h₃⟩ := edge_constraints h
    exact copyWord_trace x y [.inl x, .inl y, .inr x, .inr y]
      (sorted_four (hRel h₁) (hRel h₂) (hRel h₃)) (by
        intro z
        cases z <;> simp [eraseCopy])

private theorem exists_base_block (hO : O.IsSemiTransitive) : Nonempty (CopyBlock O) := by
  obtain ⟨order, hOrder⟩ := exists_linear_order_of_acyclic (layered_acyclic (C := cross O) hO.1 hO.1)
  letI := order
  exact ⟨blockOfOrder hOrder⟩

private theorem exists_block_of_comparable_nonedge (hO : O.IsSemiTransitive) {x y : V}
    (hxy : TransGen O.arc x y) (hNon : ¬G.Adj x y) :
    ∃ b : CopyBlock O, ¬Alternates b.word x y := by
  have hAcyclic := addArc_acyclic (layered_acyclic (C := cross O) hO.1 hO.1)
    (not_reaches_cross_of_nonadj hO hxy hNon)
  obtain ⟨order, hOrder⟩ := exists_linear_order_of_acyclic hAcyclic
  letI := order
  have hRel ⦃a b : Sum V V⦄ (h : relation O a b) : a < b := hOrder (Or.inl h)
  let b := blockOfOrder hRel
  refine ⟨b, ?_⟩
  have h₁ : (Sum.inl x : Sum V V) < Sum.inr x := hRel (show cross O x x from Or.inl rfl)
  have h₂ : (Sum.inr x : Sum V V) < Sum.inl y := hOrder (Or.inr ⟨rfl, rfl⟩)
  have h₃ : (Sum.inl y : Sum V V) < Sum.inr y := hRel (show cross O y y from Or.inl rfl)
  have heq : pairFilter x y b.word = [x, x, y, y] :=
    copyWord_trace x y [.inl x, .inr x, .inl y, .inr y] (sorted_four h₁ h₂ h₃) (by
      intro z
      cases z <;> simp [eraseCopy])
  change ¬(pairFilter x y b.word).IsChain _
  rw [heq]
  simp

private theorem exists_block_of_incomparable (hO : O.IsSemiTransitive) {x y : V}
    (hne : x ≠ y) (hxy : ¬TransGen O.arc x y) (hyx : ¬TransGen O.arc y x) :
    ∃ b : CopyBlock O, ¬Alternates b.word x y := by
  let L := addArc O.arc x y
  let R := addArc O.arc y x
  let S := layered L R (cross O)
  have hAcyclic : ∀ a, ¬TransGen S a a :=
    layered_acyclic
      (addArc_acyclic hO.1 (fun h => (reflTransGen_iff_eq_or_transGen.1 h).elim hne hyx))
      (addArc_acyclic hO.1 (fun h => (reflTransGen_iff_eq_or_transGen.1 h).elim hne.symm hxy))
  obtain ⟨order, hOrder⟩ := exists_linear_order_of_acyclic hAcyclic
  letI := order
  have hRel ⦃a b : Sum V V⦄ (h : relation O a b) : a < b := by
    apply hOrder
    cases a <;> cases b
    · exact Or.inl h
    · exact h
    · exact h
    · exact Or.inl h
  let b := blockOfOrder hRel
  refine ⟨b, ?_⟩
  have h₁ : (Sum.inl x : Sum V V) < Sum.inl y := hOrder (Or.inr ⟨rfl, rfl⟩)
  have h₂ : (Sum.inl y : Sum V V) < Sum.inr y := hRel (show cross O y y from Or.inl rfl)
  have h₃ : (Sum.inr y : Sum V V) < Sum.inr x := hOrder (Or.inr ⟨rfl, rfl⟩)
  have heq : pairFilter x y b.word = [x, y, y, x] :=
    copyWord_trace x y [.inl x, .inl y, .inr y, .inr x] (sorted_four h₁ h₂ h₃) (by
      intro z
      cases z <;> simp [eraseCopy, or_comm])
  change ¬(pairFilter x y b.word).IsChain _
  rw [heq]
  simp

private theorem exists_block_of_nonedge (hO : O.IsSemiTransitive) {x y : V}
    (hne : x ≠ y) (hNon : ¬G.Adj x y) :
    ∃ b : CopyBlock O, ¬Alternates b.word x y := by
  by_cases hxy : TransGen O.arc x y
  · exact exists_block_of_comparable_nonedge hO hxy hNon
  by_cases hyx : TransGen O.arc y x
  · obtain ⟨b, hb⟩ := exists_block_of_comparable_nonedge hO hyx (fun h => hNon h.symm)
    exact ⟨b, fun h => hb ((alternates_comm _ x y).1 h)⟩
  · exact exists_block_of_incomparable hO hne hxy hyx

end Blocks

section Concatenation

variable [DecidableEq V]

private def blockWord (blocks : List (CopyBlock O)) : List V :=
  (blocks.map CopyBlock.word).flatten

private theorem blockWord_edge {blocks : List (CopyBlock O)} {x y : V} (h : O.arc x y) :
    Alternates (blockWord blocks) x y := by
  have hne : x ≠ y := ((O.adj_iff x y).2 (Or.inl h)).ne
  have hs : (y :: pairFilter x y (blockWord blocks)).IsChain (· ≠ ·) := by
    induction blocks with
    | nil => simp [blockWord, pairFilter]
    | cons b blocks ih =>
      change (y :: pairFilter x y (b.word ++ blockWord blocks)).IsChain _
      rw [pairFilter_append, b.edge_trace h]
      simpa [List.isChain_cons_cons, hne, hne.symm] using ih
  exact hs.tail

private theorem blockWord_of_mem {blocks : List (CopyBlock O)} {b : CopyBlock O} (hb : b ∈ blocks)
    {x y : V} (h : Alternates (blockWord blocks) x y) : Alternates b.word x y := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hb
  change (pairFilter x y (blockWord (before ++ b :: after))).IsChain _ at h
  rw [show blockWord (before ++ b :: after) = blockWord before ++ b.word ++ blockWord after by
    simp [blockWord, List.append_assoc], pairFilter_append, pairFilter_append] at h
  exact h.left_of_append.right_of_append

/-- A semi-transitive orientation on a finite graph yields a representing word.
Each nonedge gets one two-copy block, and every block respects every arc. -/
theorem wordRepresentable_of_hasSemiTransitiveOrientation [Finite V]
    (h : HasSemiTransitiveOrientation G) : WordRepresentable G := by
  classical
  obtain ⟨O, hO⟩ := h
  letI : Fintype V := Fintype.ofFinite V
  let Nonedge := {p : V × V // p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2}
  letI : Fintype Nonedge := Fintype.ofFinite _
  let pick (p : Nonedge) : CopyBlock O :=
    Classical.choose (exists_block_of_nonedge hO p.property.1 p.property.2)
  obtain ⟨base⟩ := exists_base_block hO
  let blocks := base :: (Finset.univ : Finset Nonedge).toList.map pick
  refine ⟨blockWord blocks, fun x => List.mem_append_left _ (base.covers x), ?_⟩
  intro x y hne
  constructor
  · intro hAlt
    by_contra hNon
    let p : Nonedge := ⟨(x, y), hne, hNon⟩
    have hp : pick p ∈ blocks := List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, by simp, rfl⟩)
    exact (Classical.choose_spec (exists_block_of_nonedge hO hne hNon)) (blockWord_of_mem hp hAlt)
  · intro hAdj
    rcases (O.adj_iff x y).1 hAdj with hxy | hyx
    · exact blockWord_edge hxy
    · exact (alternates_comm _ y x).1 (blockWord_edge hyx)

end Concatenation
end NearTriangulations
