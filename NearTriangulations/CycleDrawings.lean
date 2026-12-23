module

public import NearTriangulations.FaceIncidence
public import NearTriangulations.WalkCycles

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set SimpleGraph Schoenflies

variable {V : Type*} {G : SimpleGraph V} (D : PlaneDrawing G)

noncomputable def unorderedEdgeImage : Sym2 V → Set PlanePoint := by
  classical
  refine Sym2.lift ⟨fun a b => if h : G.Adj a b then (D.edge a b h).image else ∅, ?_⟩
  intro a b
  by_cases h : G.Adj a b
  · simpa only [dif_pos h, dif_pos h.symm] using D.reverse_image a b h
  · have h' : ¬G.Adj b a := fun e => h e.symm
    simp [h, h']

@[simp] theorem unorderedEdgeImage_eq {a b : V} (h : G.Adj a b) :
    D.unorderedEdgeImage s(a, b) = (D.edge a b h).image := by
  classical
  change (if e : G.Adj a b then (D.edge a b e).image else ∅) = _
  rw [dif_pos h]

noncomputable def walkImage {a b : V} (p : G.Walk a b) : Set PlanePoint :=
  ⋃ e ∈ p.edges, D.unorderedEdgeImage e

theorem walkImage_mono_edges {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (h : p.edges ⊆ q.edges) : D.walkImage p ⊆ D.walkImage q := by
  intro z hz
  simp only [walkImage, mem_iUnion] at hz ⊢
  obtain ⟨e, he, hz⟩ := hz
  exact ⟨e, h he, hz⟩

@[simp] theorem walkImage_nil {a : V} : D.walkImage (Walk.nil : G.Walk a a) = ∅ := by
  simp [walkImage]

@[simp] theorem walkImage_cons {a b c : V} (h : G.Adj a b) (p : G.Walk b c) :
    D.walkImage (p.cons h) = (D.edge a b h).image ∪ D.walkImage p := by
  ext z
  simp only [walkImage, Walk.edges_cons, mem_iUnion, mem_union, List.mem_cons]
  constructor
  · rintro ⟨e, rfl | he, hz⟩
    · exact Or.inl (by simpa only [D.unorderedEdgeImage_eq h] using hz)
    · exact Or.inr ⟨e, he, hz⟩
  · rintro (hz | ⟨e, he, hz⟩)
    · exact ⟨s(a, b), Or.inl rfl, by simpa only [D.unorderedEdgeImage_eq h] using hz⟩
    · exact ⟨e, Or.inr he, hz⟩

theorem walkImage_subset_support {a b : V} (p : G.Walk a b) :
    D.walkImage p ⊆ D.support := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [D.walkImage_cons h]
    exact union_subset (fun _ hz => Or.inr ⟨_, _, h, hz⟩) ih

private theorem edge_and_walk_meet {a b u v : V} {p : G.Walk u v}
    (hab : G.Adj a b) (he : s(a, b) ∉ p.edges) {z : PlanePoint}
    (hzE : z ∈ (D.edge a b hab).image) (hzP : z ∈ D.walkImage p) :
    ∃ w ∈ p.support, (w = a ∨ w = b) ∧ z = D.vertex w := by
  simp only [walkImage, mem_iUnion] at hzP
  obtain ⟨e, hp, hz⟩ := hzP
  induction e using Sym2.inductionOn with
  | _ c d =>
    have hcd := p.adj_of_mem_edges hp
    rw [D.unorderedEdgeImage_eq hcd] at hz
    have hne : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact he hp
      · exact he (Sym2.eq_swap ▸ hp)
    obtain ⟨w, hw, hwd, hwz⟩ := D.edge_intersection a b c d hab hcd hne z hzE hz
    refine ⟨w, ?_, hw, hwz⟩
    rcases hwd with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges hp
    · exact p.snd_mem_support_of_mem_edges hp

theorem open_edge_disjoint_walkImage {a b u v : V} {p : G.Walk u v}
    (hab : G.Adj a b) (he : s(a, b) ∉ p.edges) :
    Disjoint (D.edge a b hab).openImage (D.walkImage p) := by
  refine Set.disjoint_left.2 fun z hzE hzP => ?_
  obtain ⟨w, _, (rfl | rfl), rfl⟩ := D.edge_and_walk_meet hab he hzE.1 hzP
  all_goals exact hzE.2 (by simp)

/-- A simple path with at least one edge draws a simple arc. -/
theorem image_walkImage_isArcBetween {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hn : ¬p.Nil) :
    IsArcBetween (planeCoordinates '' D.walkImage p) (planeCoordinates (D.vertex a))
      (planeCoordinates (D.vertex b)) := by
  induction p with
  | nil => exact (hn .nil).elim
  | @cons a c b hac p ih =>
    rw [D.walkImage_cons hac, image_union]
    by_cases hnil : p.Nil
    · cases hnil
      rw [D.walkImage_nil, image_empty, union_empty]
      exact (D.edge a c hac).image_coordinates_isArcBetween
    · apply (D.edge a c hac).image_coordinates_isArcBetween.concatenate (ih hp.of_cons hnil)
      intro z hz₁ hz₂
      obtain ⟨y, hy, rfl⟩ := hz₁
      have he : s(a, c) ∉ p.edges := fun he =>
        (Walk.cons_isPath_iff hac p).1 hp |>.2 (p.fst_mem_support_of_mem_edges he)
      obtain ⟨w, hw, hw', rfl⟩ := D.edge_and_walk_meet hac he hy
        (planeCoordinates.injective.mem_set_image.mp hz₂)
      rcases hw' with rfl | rfl
      · exact ((Walk.cons_isPath_iff hac p).1 hp |>.2 hw).elim
      · rfl

/-- The arcs of any simple cycle form a Jordan curve. -/
theorem image_walkImage_isJordanCurve {a : V} {p : G.Walk a a} (hp : p.IsCycle) :
    IsJordanCurve (planeCoordinates '' D.walkImage p) := by
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons a b _ hab p =>
    have ⟨hPath, hEdge⟩ := (Walk.cons_isCycle_iff p hab).1 hp
    have hNil := Walk.not_nil_of_ne hab.ne.symm (G := G) (p := p)
    rw [D.walkImage_cons hab, image_union]
    refine IsJordanCurve.of_two_arcs (D.edge a b hab).image_coordinates_isArcBetween
      (D.image_walkImage_isArcBetween hPath hNil) ?_
    intro z hz₁ hz₂
    obtain ⟨y, hy, rfl⟩ := hz₁
    obtain ⟨w, _, (rfl | rfl), rfl⟩ := D.edge_and_walk_meet hab hEdge hy
      (planeCoordinates.injective.mem_set_image.mp hz₂)
    · exact Or.inl rfl
    · exact Or.inr rfl

end PlaneDrawing
end NearTriangulations
