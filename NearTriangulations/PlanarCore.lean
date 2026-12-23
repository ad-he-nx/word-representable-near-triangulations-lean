module

public import NearTriangulations.MaximalFillings
public import NearTriangulations.Necessity

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set Bornology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : PlaneDrawing G)

noncomputable def coreDrawing : PlaneDrawing (G.induce (D.coreFinset : Set V)) :=
  D.induce _

theorem maximalBase_boundary_in_core_support (b : D.MaximalBase) :
    D.triangleBoundary (b.triangle D) ⊆ D.coreDrawing.support := by
  have hB : (b.triangle D).vertices ⊆ (D.coreFinset : Set V) := by
    rw [← Triangle.coe_vertexFinset]
    exact D.maximalBase_boundary_in_core b
  rw [← D.triangleBoundary_induce _ _ hB]
  exact D.coreDrawing.triangleBoundary_subset_support _

theorem core_support_eq :
    D.coreDrawing.support = D.support \ ⋃ b : D.MaximalBase, D.triangleInside (b.triangle D) := by
  apply Set.Subset.antisymm
  · intro p hp
    refine ⟨D.support_induce_subset _ hp, ?_⟩
    intro hHole
    obtain ⟨b, hb⟩ := mem_iUnion.1 hHole
    rcases hp with ⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩
    · exact D.mem_coreFinset.1 x.property b hb
    · exact D.edge_image_avoids_triangleInside (b.triangle D) hxy
        (D.mem_coreFinset.1 x.property b) (D.mem_coreFinset.1 y.property b) hp hb
  · rintro p ⟨hp, hHole⟩
    rcases hp with ⟨x, rfl⟩ | ⟨x, y, hxy, hp⟩
    · have hx := D.mem_coreFinset.2 (fun b hi => hHole (mem_iUnion.2 ⟨b, hi⟩))
      exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · by_cases hStart : p = D.vertex x
      · have hx := D.mem_coreFinset.2 (fun b hi => hHole (mem_iUnion.2 ⟨b, hStart.symm ▸ hi⟩))
        exact Or.inl ⟨⟨x, hx⟩, hStart.symm⟩
      by_cases hFinish : p = D.vertex y
      · have hy := D.mem_coreFinset.2 (fun b hi => hHole (mem_iUnion.2 ⟨b, hFinish.symm ▸ hi⟩))
        exact Or.inl ⟨⟨y, hy⟩, hFinish.symm⟩
      have hpOpen : p ∈ (D.edge x y hxy).openImage := ⟨hp, by simpa using And.intro hStart hFinish⟩
      have hx := D.mem_coreFinset.2 (fun b hi => hHole (mem_iUnion.2
        ⟨b, D.open_edge_inside_of_endpoint_inside (b.triangle D) hxy (Or.inl hi) hpOpen⟩))
      have hy := D.mem_coreFinset.2 (fun b hi => hHole (mem_iUnion.2
        ⟨b, D.open_edge_inside_of_endpoint_inside (b.triangle D) hxy (Or.inr hi) hpOpen⟩))
      exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hp⟩

theorem core_face_subset_side (b : D.MaximalBase) (p : PlanePoint) :
    D.coreDrawing.faceAt p ⊆ D.triangleInside (b.triangle D) ∨
      D.coreDrawing.faceAt p ⊆ D.triangleOutside (b.triangle D) := by
  apply D.preconnected_subset_triangle_side _ isPreconnected_connectedComponentIn
  exact (connectedComponentIn_subset _ _).trans
    (Set.compl_subset_compl.2 (D.maximalBase_boundary_in_core_support b))

theorem core_face_eq_of_inside (b : D.MaximalBase) {p : PlanePoint}
    (hp : p ∈ D.triangleInside (b.triangle D)) :
    D.coreDrawing.faceAt p = D.triangleInside (b.triangle D) := by
  have hFree : D.triangleInside (b.triangle D) ⊆ D.coreDrawing.supportᶜ := by
    rw [D.core_support_eq]
    exact fun _ h hSupp => hSupp.2 (mem_iUnion.2 ⟨b, h⟩)
  apply Set.Subset.antisymm
  · exact (D.core_face_subset_side b p).resolve_right
      (fun h => Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside _) hp
        (h (mem_connectedComponentIn (hFree hp))))
  · exact (D.triangle_separates _).isConnected_inside.isPreconnected.subset_connectedComponentIn hp hFree

theorem core_face_eq_of_outside {p : PlanePoint} (hp : p ∉ D.coreDrawing.support)
    (hOutside : ∀ b : D.MaximalBase, p ∉ D.triangleInside (b.triangle D)) :
    D.coreDrawing.faceAt p = D.faceAt p := by
  have hsub : D.coreDrawing.faceAt p ⊆ D.supportᶜ := by
    intro q hq hSupp
    have hFree := connectedComponentIn_subset _ _ hq
    apply hFree
    rw [D.core_support_eq]
    refine ⟨hSupp, ?_⟩
    intro hHole
    obtain ⟨b, hb⟩ := mem_iUnion.1 hHole
    have hOut := (D.core_face_subset_side b p).resolve_left
      (fun h => hOutside b (h (mem_connectedComponentIn hp)))
    exact Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside _) hb (hOut hq)
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp) hsub)
    (connectedComponentIn_mono _ (Set.compl_subset_compl.2 (D.support_induce_subset _)))

/-- Removing the interiors of maximal base triangles leaves a near-triangulation. -/
theorem core_isNearTriangulation (hD : D.IsNearTriangulation) : D.coreDrawing.IsNearTriangulation := by
  classical
  intro p hp hBounded
  have finish (t : Triangle G) (ht : t.vertices ⊆ (D.coreFinset : Set V))
      (hFrontier : frontier (D.coreDrawing.faceAt p) = D.triangleBoundary t) :
      ∃ (x y z : (D.coreFinset : Set V)) (hxy : (G.induce _).Adj x y)
        (hyz : (G.induce _).Adj y z) (hzx : (G.induce _).Adj z x),
        frontier (D.coreDrawing.faceAt p) =
          (D.coreDrawing.edge x y hxy).image ∪ (D.coreDrawing.edge y z hyz).image ∪
            (D.coreDrawing.edge z x hzx).image := by
    let t' := t.induce (D.coreFinset : Set V) ht
    exact ⟨t'.a, t'.b, t'.c, t'.ab, t'.bc, t'.ca, hFrontier⟩
  by_cases hHole : ∃ b : D.MaximalBase, p ∈ D.triangleInside (b.triangle D)
  · obtain ⟨b, hb⟩ := hHole
    apply finish (b.triangle D)
    · rw [← Triangle.coe_vertexFinset]
      exact D.maximalBase_boundary_in_core b
    · rw [D.core_face_eq_of_inside b hb, (D.triangle_separates _).frontier_inside]
  · have hOutside : ∀ b : D.MaximalBase, p ∉ D.triangleInside (b.triangle D) := fun b h => hHole ⟨b, h⟩
    have heq := D.core_face_eq_of_outside hp hOutside
    have hp' : p ∉ D.support := by
      intro h
      apply hp
      rw [D.core_support_eq]
      exact ⟨h, fun hh => by obtain ⟨b, hb⟩ := mem_iUnion.1 hh; exact hOutside b hb⟩
    obtain ⟨t, ht⟩ := D.bounded_face_has_triangle hD hp' (heq ▸ hBounded)
    rw [← heq] at ht
    refine finish t (fun x hx => D.mem_coreFinset.2 ?_) ht
    intro b hxI
    have hsub := (D.core_face_subset_side b p).resolve_left
      (fun h => hOutside b (h (mem_connectedComponentIn hp)))
    have hClosed := (D.triangle_separates (b.triangle D)).isOpen_inside.isClosed_compl
    have hCl := closure_minimal (hsub.trans (fun _ h ho =>
      Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside _) ho h)) hClosed
    have hxF := (D.vertex_mem_triangleBoundary_iff t).2 hx
    rw [← ht] at hxF
    exact hCl (frontier_subset_closure hxF) hxI

end PlaneDrawing

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The orientation form of the necessity direction holds for every plane drawing. -/
theorem necessary_of_planeDrawing (D : PlaneDrawing G) (h : HasSemiTransitiveOrientation G) :
    ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) :=
  necessary_of_hasSemiTransitiveOrientation (D.cliqueFree_five) h

end NearTriangulations
