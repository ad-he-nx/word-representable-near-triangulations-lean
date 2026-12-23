module

public import NearTriangulations.TriangleDisks

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology

variable {V : Type*} {G : SimpleGraph V}

def Triangle.induce (t : Triangle G) (s : Set V) (h : t.vertices ⊆ s) : Triangle (G.induce s) where
  a := ⟨t.a, h (by simp [Triangle.vertices])⟩
  b := ⟨t.b, h (by simp [Triangle.vertices])⟩
  c := ⟨t.c, h (by simp [Triangle.vertices])⟩
  ab := t.ab
  bc := t.bc
  ca := t.ca

namespace PlaneDrawing

variable (D : PlaneDrawing G)

/-- Restrict a drawing to the induced subgraph on a set of vertices. -/
def induce (s : Set V) : PlaneDrawing (G.induce s) where
  vertex x := D.vertex x
  vertex_injective := fun _ _ h => Subtype.ext (D.vertex_injective h)
  edge x y h := D.edge x y h
  reverse_image x y h := D.reverse_image x y h
  vertex_on_edge x y h z hz := (D.vertex_on_edge x y h z hz).imp Subtype.ext Subtype.ext
  edge_intersection x y u v hxy huv hne p hp hq := by
    have hne' : ¬(((x : V) = u ∧ (y : V) = v) ∨ ((x : V) = v ∧ (y : V) = u)) := by
      rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact hne (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
      · exact hne (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    obtain ⟨z, hz₁, hz₂, hpz⟩ := D.edge_intersection x y u v hxy huv hne' p hp hq
    have hz : z ∈ s := by
      rcases hz₁ with h | h
      · exact h.symm ▸ x.property
      · exact h.symm ▸ y.property
    exact ⟨⟨z, hz⟩, hz₁.imp Subtype.ext Subtype.ext, hz₂.imp Subtype.ext Subtype.ext, hpz⟩

theorem support_induce_subset (s : Set V) : (D.induce s).support ⊆ D.support := by
  rintro p (⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, y, hxy, hp⟩

theorem triangleBoundary_induce (s : Set V) (t : Triangle G) (ht : t.vertices ⊆ s) :
    (D.induce s).triangleBoundary (t.induce s ht) = D.triangleBoundary t := rfl

theorem bounded_face_has_triangle (h : D.IsNearTriangulation) {p : PlanePoint}
    (hp : p ∉ D.support) (hb : IsBounded (D.faceAt p)) :
    ∃ t : Triangle G, frontier (D.faceAt p) = D.triangleBoundary t := by
  obtain ⟨a, b, c, hab, hbc, hca, hf⟩ := h p hp hb
  exact ⟨⟨a, b, c, hab, hbc, hca⟩, hf⟩

def diskVertices (t : Triangle G) : Set V := {x | D.vertex x ∈ D.triangleDisk t}

theorem triangle_vertices_subset_diskVertices (t : Triangle G) : t.vertices ⊆ D.diskVertices t :=
  fun _ hx => Or.inr ((D.vertex_mem_triangleBoundary_iff t).2 hx)

theorem support_induce_disk_subset_disk (t : Triangle G) :
    (D.induce (D.diskVertices t)).support ⊆ D.triangleDisk t := by
  rintro p (⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩)
  · exact x.property
  · exact D.edge_image_subset_triangleDisk t hxy x.property y.property hp

theorem triangleBoundary_subset_support_induce_disk (t : Triangle G) :
    D.triangleBoundary t ⊆ (D.induce (D.diskVertices t)).support := by
  rw [← D.triangleBoundary_induce (D.diskVertices t) t (D.triangle_vertices_subset_diskVertices t)]
  exact (D.induce (D.diskVertices t)).triangleBoundary_subset_support _

private theorem neighbour_mem_disk_of_inside (t : Triangle G) {x y : V}
    (hx : D.vertex x ∈ D.triangleInside t) (hxy : G.Adj x y) : y ∈ D.diskVertices t := by
  by_contra hy
  have hy' : D.vertex y ∈ D.triangleOutside t := by
    rw [D.triangleOutside_eq_compl_disk]
    exact hy
  exact D.not_adj_triangleInside_triangleOutside t hx hy' hxy

theorem support_inside_subset_support_induce_disk (t : Triangle G) :
    D.support ∩ D.triangleInside t ⊆ (D.induce (D.diskVertices t)).support := by
  intro p hp
  rcases hp with ⟨⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩, hi⟩
  · exact Or.inl ⟨⟨x, Or.inl hi⟩, rfl⟩
  · have hEnd : D.vertex x ∈ D.triangleInside t ∨ D.vertex y ∈ D.triangleInside t := by
      by_contra hEnd
      exact D.edge_image_avoids_triangleInside t hxy
        (fun hx => hEnd (Or.inl hx)) (fun hy => hEnd (Or.inr hy)) hp hi
    rcases hEnd with hx | hy
    · exact Or.inr ⟨⟨x, Or.inl hx⟩, ⟨y, D.neighbour_mem_disk_of_inside t hx hxy⟩, hxy, hp⟩
    · exact Or.inr ⟨⟨x, D.neighbour_mem_disk_of_inside t hy hxy.symm⟩, ⟨y, Or.inl hy⟩, hxy, hp⟩

theorem faceAt_induce_disk_eq_of_inside (t : Triangle G) {p : PlanePoint}
    (hi : p ∈ D.triangleInside t) (hp : p ∉ (D.induce (D.diskVertices t)).support) :
    (D.induce (D.diskVertices t)).faceAt p = D.faceAt p := by
  let E := D.induce (D.diskVertices t)
  have hfaceSub : E.faceAt p ⊆ (D.triangleBoundary t)ᶜ :=
    (connectedComponentIn_subset E.supportᶜ p).trans
      (Set.compl_subset_compl.2 (D.triangleBoundary_subset_support_induce_disk t))
  have hIn := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hp) hfaceSub
  rw [D.component_eq_triangleInside t hi] at hIn
  have hdisjoint : E.faceAt p ⊆ D.supportᶜ := by
    intro q hq hDrawn
    exact connectedComponentIn_subset E.supportᶜ p hq
      (D.support_inside_subset_support_induce_disk t ⟨hDrawn, hIn hq⟩)
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp) hdisjoint)
    (connectedComponentIn_mono p (Set.compl_subset_compl.2 (D.support_induce_subset _)))

/-- The induced drawing on a closed triangle disk inherits triangular bounded faces. -/
theorem isNearTriangulation_induce_disk (h : D.IsNearTriangulation) (t : Triangle G) :
    (D.induce (D.diskVertices t)).IsNearTriangulation := by
  let E := D.induce (D.diskVertices t)
  intro p hp hb
  have hpB : p ∈ (D.triangleBoundary t)ᶜ :=
    fun hB => hp (D.triangleBoundary_subset_support_induce_disk t hB)
  rw [← D.triangleInside_union_triangleOutside t] at hpB
  have hpI : p ∈ D.triangleInside t := hpB.resolve_right fun hpO => by
    have hsub : D.triangleOutside t ⊆ E.supportᶜ := by
      rw [D.triangleOutside_eq_compl_disk]
      exact Set.compl_subset_compl.2 (D.support_induce_disk_subset_disk t)
    have hconn := (D.triangle_separates t).isConnected_outside.isPreconnected
    have hO := hconn.subset_connectedComponentIn hpO hsub
    exact (D.triangle_separates t).not_isBounded_outside (hb.subset hO)
  have hpOrig : p ∉ D.support := fun hDrawn => hp (D.support_inside_subset_support_induce_disk t ⟨hDrawn, hpI⟩)
  have heq := D.faceAt_induce_disk_eq_of_inside t hpI hp
  obtain ⟨s, hs⟩ := D.bounded_face_has_triangle h hpOrig (heq ▸ hb)
  have hFaceSub : D.faceAt p ⊆ D.triangleInside t := by
    have hsub : D.faceAt p ⊆ (D.triangleBoundary t)ᶜ :=
      (connectedComponentIn_subset D.supportᶜ p).trans
        (Set.compl_subset_compl.2 (D.triangleBoundary_subset_support t))
    have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpOrig) hsub
    rwa [D.component_eq_triangleInside t hpI] at hcomp
  have hsDisk : s.vertices ⊆ D.diskVertices t := by
    intro x hx
    have hBoundary := (D.vertex_mem_triangleBoundary_iff s).2 hx
    rw [← hs] at hBoundary
    change D.vertex x ∈ D.triangleDisk t
    rw [← D.closure_triangleInside]
    exact closure_mono hFaceSub (frontier_subset_closure hBoundary)
  let s' := s.induce (D.diskVertices t) hsDisk
  refine ⟨s'.a, s'.b, s'.c, s'.ab, s'.bc, s'.ca, ?_⟩
  change frontier (E.faceAt p) = E.triangleBoundary s'
  rw [heq, D.triangleBoundary_induce]
  exact hs

/-- A triangle with no vertex strictly inside it bounds a face of the original drawing. -/
theorem triangleInside_is_face_of_no_vertices (t : Triangle G)
    (h : ∀ x, D.vertex x ∉ D.triangleInside t) :
    ∃ p ∉ D.support, D.faceAt p = D.triangleInside t := by
  have hFree : D.triangleInside t ⊆ D.supportᶜ := by
    intro p hi hp
    rcases hp with ⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩
    · exact h x hi
    · exact D.edge_image_avoids_triangleInside t hxy (h x) (h y) hp hi
  obtain ⟨p, hp⟩ := (D.triangle_separates t).isConnected_inside.nonempty
  refine ⟨p, hFree hp, Set.Subset.antisymm ?_ ?_⟩
  · have hsub : D.faceAt p ⊆ (D.triangleBoundary t)ᶜ :=
      (connectedComponentIn_subset D.supportᶜ p).trans
        (Set.compl_subset_compl.2 (D.triangleBoundary_subset_support t))
    have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hFree hp)) hsub
    rwa [D.component_eq_triangleInside t hp] at hcomp
  · exact (D.triangle_separates t).isConnected_inside.isPreconnected.subset_connectedComponentIn hp hFree

end PlaneDrawing
end NearTriangulations
