module

public import NearTriangulations.TriangleRestriction
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology

variable {V : Type*} {G : SimpleGraph V}

theorem EdgeArc.isCompact_image {p q : PlanePoint} (e : EdgeArc p q) : IsCompact e.image :=
  isCompact_range e.continuous

namespace PlaneDrawing

variable (D : PlaneDrawing G)

private abbrev ArcIndex (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}

private def arcImage (e : ArcIndex G) : Set PlanePoint :=
  (D.edge e.val.1 e.val.2 e.property).image

theorem isCompact_support [Finite V] : IsCompact D.support := by
  have heq : D.support = Set.range D.vertex ∪ ⋃ e : ArcIndex G, D.arcImage e := by
    ext p
    constructor
    · rintro (h | ⟨a, b, hab, hp⟩)
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨⟨(a, b), hab⟩, hp⟩)
    · rintro (h | hp)
      · exact Or.inl h
      · obtain ⟨⟨⟨a, b⟩, hab⟩, hp⟩ := mem_iUnion.1 hp
        exact Or.inr ⟨a, b, hab, hp⟩
  rw [heq]
  exact (Set.finite_range D.vertex).isCompact.union
    (isCompact_iUnion fun e => (D.edge e.val.1 e.val.2 e.property).isCompact_image)

theorem isOpen_faceAt [Finite V] (p : PlanePoint) : IsOpen (D.faceAt p) := by
  have h := (D.isCompact_support.isClosed.isOpen_compl : IsOpen D.supportᶜ)
  exact h.connectedComponentIn

theorem faceAt_subset_triangleInside (t : Triangle G) {p : PlanePoint}
    (hp : p ∉ D.support) (hi : p ∈ D.triangleInside t) : D.faceAt p ⊆ D.triangleInside t := by
  have hsub : D.faceAt p ⊆ (D.triangleBoundary t)ᶜ :=
    (connectedComponentIn_subset D.supportᶜ p).trans
      (Set.compl_subset_compl.2 (D.triangleBoundary_subset_support t))
  have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hp) hsub
  rwa [D.component_eq_triangleInside t hi] at hcomp

theorem face_eq_component_compl_frontier [Finite V] {p : PlanePoint} (hp : p ∉ D.support)
    {C : Set PlanePoint} (hC : frontier (D.faceAt p) = C) :
    connectedComponentIn Cᶜ p = D.faceAt p := by
  have ho := D.isOpen_faceAt p
  have hpF : p ∈ D.faceAt p := mem_connectedComponentIn hp
  have hsub : D.faceAt p ⊆ Cᶜ := by
    rw [← hC, ho.frontier_eq]
    exact fun _ hx hfront => hfront.2 hx
  refine Set.Subset.antisymm ?_
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hpF hsub)
  have hcl : closure (D.faceAt p) = D.faceAt p ∪ C := by
    rw [closure_eq_self_union_frontier, hC]
  have hcover : connectedComponentIn Cᶜ p ⊆ D.faceAt p ∪ (closure (D.faceAt p))ᶜ := by
    intro x hx
    by_cases hxCl : x ∈ closure (D.faceAt p)
    · rw [hcl] at hxCl
      exact Or.inl (hxCl.resolve_right (connectedComponentIn_subset Cᶜ p hx))
    · exact Or.inr hxCl
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun _ h₁ h₂ => h₂ (subset_closure h₁)) hcover
    ⟨p, mem_connectedComponentIn (hsub hpF), hpF⟩

theorem face_eq_triangleInside_of_frontier [Finite V] {p : PlanePoint}
    (hp : p ∉ D.support) (hb : IsBounded (D.faceAt p)) (t : Triangle G)
    (hfrontier : frontier (D.faceAt p) = D.triangleBoundary t) : D.faceAt p = D.triangleInside t := by
  have hEq := D.face_eq_component_compl_frontier hp hfrontier
  have hoff : p ∈ (D.triangleBoundary t)ᶜ :=
    fun h => hp (D.triangleBoundary_subset_support t h)
  rw [← D.triangleInside_union_triangleOutside t] at hoff
  rcases hoff with hi | ho
  · exact hEq.symm.trans (D.component_eq_triangleInside t hi)
  · exact ((D.triangle_separates t).not_isBounded_outside
      ((hEq.symm.trans (D.component_eq_triangleOutside t ho)) ▸ hb)).elim

theorem finite_triangles [Finite V] : Finite (Triangle G) := by
  apply Finite.of_injective (fun t : Triangle G => (t.a, t.b, t.c))
  intro s t h
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun p => p.2.1) h
  have hc := congrArg (fun p => p.2.2) h
  cases s
  cases t
  simp_all

theorem open_edge_isolated_from_others [Finite V] {a b : V} (hab : G.Adj a b)
    {p : PlanePoint} (hp : p ∈ (D.edge a b hab).openImage) :
    ∃ U : Set PlanePoint, IsOpen U ∧ p ∈ U ∧ U ∩ D.support ⊆ (D.edge a b hab).image := by
  let Different := {e : ArcIndex G //
    ¬((a = e.val.1 ∧ b = e.val.2) ∨ (a = e.val.2 ∧ b = e.val.1))}
  let others : Set PlanePoint := Set.range D.vertex ∪ ⋃ e : Different, D.arcImage e.val
  have hclosed : IsClosed others := by
    apply IsClosed.union (Set.finite_range D.vertex).isClosed
    exact isClosed_iUnion_of_finite fun e =>
      (D.edge e.val.val.1 e.val.val.2 e.val.property).isCompact_image.isClosed
  have hpout : p ∈ othersᶜ := by
    rintro (⟨x, rfl⟩ | hp')
    · rcases D.vertex_on_edge a b hab x hp.1 with rfl | rfl <;> exact hp.2 (by simp)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hp'
      obtain ⟨x, hx, _, rfl⟩ := D.edge_intersection a b e.val.val.1 e.val.val.2
        hab e.val.property e.property p hp.1 he
      rcases hx with rfl | rfl <;> exact hp.2 (by simp)
  refine ⟨othersᶜ, hclosed.isOpen_compl, hpout, ?_⟩
  rintro z ⟨hz, ⟨x, rfl⟩ | ⟨x, y, hxy, hzEdge⟩⟩
  · exact (hz (Or.inl ⟨x, rfl⟩)).elim
  · by_cases heq : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzEdge
      · rw [D.reverse_image _ _ hxy] at hzEdge
        exact hzEdge
    · exact (hz (Or.inr (mem_iUnion.2 ⟨⟨⟨(x, y), hxy⟩, heq⟩, hzEdge⟩))).elim

/-- A side of a triangle disk has an incident triangular face on its inside. -/
theorem exists_inside_face_on_edge [Finite V] (hD : D.IsNearTriangulation) (t : Triangle G)
    {a b : V} (hab : G.Adj a b) (ha : a ∈ t.vertices) (hb : b ∈ t.vertices) :
    ∃ s : Triangle G, a ∈ s.vertices ∧ b ∈ s.vertices ∧
      D.triangleInside s ⊆ D.triangleInside t ∧ ∃ p ∉ D.support, D.faceAt p = D.triangleInside s := by
  obtain ⟨z, hz⟩ := (D.edge a b hab).isConnected_openImage.nonempty
  obtain ⟨U, hU, hzU, hLocal⟩ := D.open_edge_isolated_from_others hab hz
  have hzB := D.edge_image_subset_triangleBoundary t hab ha hb hz.1
  have hzCl : z ∈ closure (D.triangleInside t) := frontier_subset_closure
    ((D.triangle_separates t).frontier_inside.symm ▸ hzB)
  have hzFree : z ∈ closure (D.triangleInside t \ D.support) := by
    apply mem_closure_iff.2
    intro W hW hzW
    obtain ⟨x, hx⟩ := mem_closure_iff.1 hzCl (W ∩ U) (hW.inter hU) ⟨hzW, hzU⟩
    exact ⟨x, hx.1.1, hx.2, fun hxDrawn =>
      hx.2.1 (D.edge_image_subset_triangleBoundary t hab ha hb (hLocal ⟨hx.1.2, hxDrawn⟩))⟩
  let Candidates := {s : Triangle G // D.triangleInside s ⊆ D.triangleInside t ∧
    ∃ p ∉ D.support, D.faceAt p = D.triangleInside s}
  letI : Finite (Triangle G) := finite_triangles
  have hCover : D.triangleInside t \ D.support ⊆ ⋃ s : Candidates, D.triangleDisk s.val := by
    rintro p ⟨hpI, hp⟩
    have hIn := D.faceAt_subset_triangleInside t hp hpI
    have hpBound := (D.triangle_separates t).isBounded_inside.subset hIn
    obtain ⟨s, hs⟩ := D.bounded_face_has_triangle hD hp hpBound
    have hEq := D.face_eq_triangleInside_of_frontier hp hpBound s hs
    have hsub : D.triangleInside s ⊆ D.triangleInside t := hEq ▸ hIn
    have hpS : p ∈ D.triangleInside s := hEq ▸ mem_connectedComponentIn hp
    exact mem_iUnion.2 ⟨⟨s, hsub, p, hp, hEq⟩, Or.inl hpS⟩
  have hClosed : IsClosed (⋃ s : Candidates, D.triangleDisk s.val) :=
    isClosed_iUnion_of_finite fun s => D.closure_triangleInside s.val ▸ isClosed_closure
  obtain ⟨⟨s, hsub, hface⟩, hzS⟩ := mem_iUnion.1 (closure_minimal hCover hClosed hzFree)
  have hzBoundary := hzS.resolve_left (fun hi => (hsub hi).1 hzB)
  refine ⟨s, ?_, ?_, hsub, hface⟩
  · by_contra hnot
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary s hab (Or.inl hnot)) hz hzBoundary
  · by_contra hnot
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary s hab (Or.inr hnot)) hz hzBoundary

end PlaneDrawing
end NearTriangulations
