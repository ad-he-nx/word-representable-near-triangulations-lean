module

public import NearTriangulations.CoreWithFillings

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace CoreWithFillings

open Orientation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
variable (D : CoreWithFillings G n) {μ : DiagonalSystem G} {c : V → Fin 3}
variable (col : ∀ i, FillingColours μ c (D.boundary i) (D.piece i))
variable (hc : ProperColourOn G (D.core : Set V) c)

noncomputable def sixLevelOrientation : Orientation G :=
  ofLevels G (D.sixLevel col) (D.sixLevel_proper col hc)

private abbrev coreMiddle (a b : Fin 3) : Prop := a.val + 1 < b.val ∨ b.val + 1 < a.val

private theorem edge_unpaired_of_outside_neighbour {i : Fin n} {a b z : V}
    (ha : a ∈ D.boundary i) (hb : b ∈ D.boundary i) (hab : a ≠ b)
    (hz : z ∉ D.piece i) (hza : G.Adj z a) (hzb : G.Adj z b) :
    ¬ColourPaired (col i).partner (c a).castSucc (c b).castSucc := by
  intro hpair
  have hpair' : ColourPaired (col i).partner ((col i).colour a) ((col i).colour b) := by
    simpa only [(col i).agrees ha, (col i).agrees hb] using hpair
  exact (D.stacked i).no_outside_common_neighbour (col i).proper (col i).pairs
    (fun {_ _} hx hxB hz => D.separated i ((Finset.mem_union.1 hx).resolve_left hxB) hz)
    (fun {_} hz => D.noExternalComplete i hz) ha hb hab hpair' hz hza hzb

private theorem kind_of_filling_neighbour {i : Fin n} {a b z : V}
    (ha : a ∈ D.boundary i) (hb : b ∈ D.boundary i) (hz : z ∈ D.piece i)
    (hab : G.Adj a b) (haz : G.Adj a z) (hbz : G.Adj b z)
    (hunpaired : ¬ColourPaired (col i).partner (c a).castSucc (c b).castSucc) :
    (D.sixLevelOrientation col hc).Middle a b z ↔ coreMiddle (c a) (c b) := by
  have haC := D.boundary_subset i ha
  have hbC := D.boundary_subset i hb
  have hza := (col i).proper hz (D.mem_piece_of_boundary ha) haz.symm
  have hzb := (col i).proper hz (D.mem_piece_of_boundary hb) hbz.symm
  rw [(col i).agrees ha] at hza
  rw [(col i).agrees hb] at hzb
  rw [sixLevelOrientation, ofLevels.middle_iff haz hbz, D.level_on_core col haC,
    D.level_on_core col hbC, D.level_on_piece col hz]
  exact filling_kind_of_unpaired _ _ _ _ (hc haC hbC hab) hza hzb hunpaired

private theorem kind_of_outside_neighbour {i : Fin n} {a b z : V}
    (ha : a ∈ D.boundary i) (hb : b ∈ D.boundary i) (hz : z ∉ D.piece i)
    (hab : G.Adj a b) (haz : G.Adj a z) (hbz : G.Adj b z) :
    (D.sixLevelOrientation col hc).Middle a b z ↔ coreMiddle (c a) (c b) := by
  have haC := D.boundary_subset i ha
  have hbC := D.boundary_subset i hb
  rcases D.cover z with hzC | ⟨j, hzI⟩
  · rw [sixLevelOrientation, ofLevels.middle_iff haz hbz, D.level_on_core col haC,
      D.level_on_core col hbC, D.level_on_core col hzC]
    exact core_kind _ _ _ (hc haC hbC hab) (hc hzC haC haz.symm) (hc hzC hbC hbz.symm)
  · have hij : i ≠ j := by
      rintro rfl
      exact hz (D.mem_piece_of_interior hzI)
    have haJ : a ∈ D.boundary j := D.mem_boundary_of_core_and_piece haC
      (by_contra fun h => D.separated j hzI h haz.symm)
    have hbJ : b ∈ D.boundary j := D.mem_boundary_of_core_and_piece hbC
      (by_contra fun h => D.separated j hzI h hbz.symm)
    have hnotSub : ¬D.boundary i ⊆ D.boundary j := by
      intro hsub
      exact D.boundaries_distinct hij (Finset.eq_of_subset_of_card_le hsub
        (by rw [(D.stacked i).base_clique.card_eq, (D.stacked j).base_clique.card_eq]))
    obtain ⟨w, hwI, hwJ⟩ := Finset.not_subset.1 hnotSub
    have hwC := D.boundary_subset i hwI
    have hwOutside : w ∉ D.piece j := fun h => hwJ (D.mem_boundary_of_core_and_piece hwC h)
    have hclique := (D.stacked i).base_clique.isClique
    have hwa := hclique hwI ha (fun heq => hwJ (heq.symm ▸ haJ))
    have hwb := hclique hwI hb (fun heq => hwJ (heq.symm ▸ hbJ))
    have hunpaired := D.edge_unpaired_of_outside_neighbour col haJ hbJ hab.ne hwOutside hwa hwb
    exact D.kind_of_filling_neighbour col hc haJ hbJ (D.mem_piece_of_interior hzI)
      hab haz hbz hunpaired

/-- The core together with the interiors of the fillings already attached. -/
def verticesUsed (I : Finset (Fin n)) : Set V :=
  (D.core : Set V) ∪ {x | ∃ i ∈ I, x ∈ D.interior i}

private theorem boundary_of_used_and_piece {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I)
    {x : V} (hx : x ∈ D.verticesUsed I ∩ (D.piece i : Set V)) : x ∈ D.boundary i := by
  rcases Finset.mem_union.1 hx.2 with hb | hxI
  · exact hb
  · rcases hx.1 with hxC | ⟨j, hj, hxJ⟩
    · exact (D.not_core_of_interior hxI hxC).elim
    · have hij : i ≠ j := fun heq => hi (heq.symm ▸ hj)
      exact (Finset.disjoint_left.1 (D.interiors_disjoint hij) hxI hxJ).elim

private theorem verticesUsed_insert (I : Finset (Fin n)) (i : Fin n) :
    D.verticesUsed (insert i I) = D.verticesUsed I ∪ (D.piece i : Set V) := by
  ext x
  constructor
  · rintro (hxC | ⟨j, hj, hxj⟩)
    · exact Or.inl (Or.inl hxC)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inr (D.mem_piece_of_interior hxj)
      · exact Or.inl (Or.inr ⟨j, hj, hxj⟩)
  · rintro ((hxC | ⟨j, hj, hxj⟩) | hxP)
    · exact Or.inl hxC
    · exact Or.inr ⟨j, Finset.mem_insert.2 (Or.inr hj), hxj⟩
    · rcases Finset.mem_union.1 hxP with hxB | hxI
      · exact Or.inl (D.boundary_subset i hxB)
      · exact Or.inr ⟨i, Finset.mem_insert_self _ _, hxI⟩

private theorem separator_for_attachment {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) :
    CliqueSeparator G (D.verticesUsed I) (D.piece i : Set V) := by
  constructor
  · intro a ha b hb hab
    exact (D.stacked i).base_clique.isClique
      (D.boundary_of_used_and_piece hi ha) (D.boundary_of_used_and_piece hi hb) hab
  · intro x y _ hx hy hyOut hxy
    have hyI := (Finset.mem_union.1 hy).resolve_left (fun hyB =>
      hyOut (Or.inl (D.boundary_subset i hyB)))
    exact D.separated i hyI hx hxy.symm

private theorem compatible_for_attachment {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) :
    (D.sixLevelOrientation col hc).CompatibleAcross (D.verticesUsed I) (D.piece i : Set V) := by
  intro a b w z ha hb hab _ hw hz _ haw hbw haz hbz
  have haB := D.boundary_of_used_and_piece hi ha
  have hbB := D.boundary_of_used_and_piece hi hb
  have hunpaired := D.edge_unpaired_of_outside_neighbour col haB hbB hab.ne hw haw.symm hbw.symm
  exact (D.kind_of_outside_neighbour col hc haB hbB hw hab haw hbw).trans
    (D.kind_of_filling_neighbour col hc haB hbB hz hab haz hbz hunpaired).symm

private theorem shortcutClosedOn_used (I : Finset (Fin n)) :
    (D.sixLevelOrientation col hc).ShortcutClosedOn (D.verticesUsed I) := by
  have hacyc := ofLevels.acyclic (G := G) (D.sixLevel col) (D.sixLevel_proper col hc)
  induction I using Finset.induction_on with
  | empty =>
    have hempty : D.verticesUsed ∅ = (D.core : Set V) := by ext x; simp [verticesUsed]
    rw [hempty]
    apply shortcutClosedOn_of_threeRanks c
    intro x y hxy
    have hlt : D.sixLevel col x < D.sixLevel col y := hxy.2.2.2
    rw [D.level_on_core col hxy.1, D.level_on_core col hxy.2.1] at hlt
    exact (coreLevel_lt_iff _ _).1 hlt
  | @insert i I hi ih =>
    have hpiece : (D.sixLevelOrientation col hc).ShortcutClosedOn (D.piece i : Set V) :=
      (D.stacked i).shortcutClosedOn (col i).proper (col i).pairs
        (fun {_} hx => D.level_on_piece col hx)
    rw [D.verticesUsed_insert I i]
    exact hacyc.shortcutClosedOn_union (D.separator_for_attachment hi) ih hpiece
      (D.compatible_for_attachment col hc hi)

/-- The orientation of Theorem 5.1, given the decomposition and proper core colouring. -/
theorem sixLevelOrientation_isSemiTransitive : (D.sixLevelOrientation col hc).IsSemiTransitive := by
  have huniv : D.verticesUsed Finset.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases D.cover x with hx | ⟨i, hi⟩
    · exact Or.inl hx
    · exact Or.inr ⟨i, Finset.mem_univ _, hi⟩
  have hclosed := D.shortcutClosedOn_used col hc Finset.univ
  rw [huniv] at hclosed
  have hacyc := ofLevels.acyclic (G := G) (D.sixLevel col) (D.sixLevel_proper col hc)
  exact hacyc.isSemiTransitive_of_shortcutClosedOn_univ hclosed

include D hc in
/-- A diagonal system and the structural hypotheses yield a semi-transitive six-level orientation. -/
theorem exists_six_level_orientation (μ : DiagonalSystem G) :
    ∃ (level : V → Fin 6) (proper : ProperColourOn G Set.univ level),
      (ofLevels G level proper).IsSemiTransitive := by
  let col := D.colourFilling μ hc
  exact ⟨D.sixLevel col, D.sixLevel_proper col hc, D.sixLevelOrientation_isSemiTransitive col hc⟩

include D hc in
theorem hasSemiTransitiveOrientation (μ : DiagonalSystem G) : HasSemiTransitiveOrientation G := by
  obtain ⟨level, proper, h⟩ := D.exists_six_level_orientation hc μ
  exact ⟨ofLevels G level proper, h⟩

end CoreWithFillings
end NearTriangulations
