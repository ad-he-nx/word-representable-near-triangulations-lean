module

public import NearTriangulations.FaceIncidence

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology

def curveInside (C : Set PlanePoint) : Set PlanePoint :=
  {p | p ∉ C ∧ IsBounded (connectedComponentIn Cᶜ p)}

def curveOutside (C : Set PlanePoint) : Set PlanePoint :=
  {p | p ∉ C ∧ ¬IsBounded (connectedComponentIn Cᶜ p)}

def curveDisk (C : Set PlanePoint) : Set PlanePoint := curveInside C ∪ C

theorem curveInside_union_curveOutside (C : Set PlanePoint) :
    curveInside C ∪ curveOutside C = Cᶜ := by
  ext p
  by_cases h : IsBounded (connectedComponentIn Cᶜ p) <;>
    simp [curveInside, curveOutside, h]

theorem curveOutside_eq_compl_disk (C : Set PlanePoint) : curveOutside C = (curveDisk C)ᶜ := by
  ext p
  by_cases h : p ∈ C <;> simp [curveOutside, curveDisk, curveInside, h]

/-- Separation data in the project’s plane coordinates. -/
structure JordanRegion (C : Set PlanePoint) : Prop where
  isOpen_inside : IsOpen (curveInside C)
  isConnected_inside : IsConnected (curveInside C)
  isConnected_outside : IsConnected (curveOutside C)
  isBounded_inside : IsBounded (curveInside C)
  not_isBounded_outside : ¬IsBounded (curveOutside C)
  frontier_inside : frontier (curveInside C) = C
  frontier_outside : frontier (curveOutside C) = C

theorem jordanRegion {C : Set PlanePoint}
    (h : Schoenflies.IsJordanCurve (planeCoordinates '' C)) : JordanRegion C := by
  have hJ := Schoenflies.jordan_curve_theorem h
  have hin : planeCoordinates '' curveInside C = Schoenflies.inside (planeCoordinates '' C) := by
    ext q
    obtain ⟨p, rfl⟩ := planeCoordinates.surjective q
    rw [planeCoordinates.injective.mem_set_image, Schoenflies.mem_inside_iff]
    change (p ∉ _ ∧ _) ↔ (planeCoordinates p ∉ _ ∧ _)
    rw [planeCoordinates.injective.mem_set_image]
    exact and_congr_right fun hp => (isBounded_mapped_component_iff hp).symm
  have hout : planeCoordinates '' curveOutside C = Schoenflies.outside (planeCoordinates '' C) := by
    ext q
    obtain ⟨p, rfl⟩ := planeCoordinates.surjective q
    rw [planeCoordinates.injective.mem_set_image, Schoenflies.mem_outside_iff]
    change (p ∉ _ ∧ _) ↔ (planeCoordinates p ∉ _ ∧ _)
    rw [planeCoordinates.injective.mem_set_image]
    exact and_congr_right fun hp => not_congr (isBounded_mapped_component_iff hp).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply planeCoordinates.toHomeomorph.isOpen_image.mp
    change IsOpen (planeCoordinates '' curveInside C)
    rw [hin]
    exact hJ.isOpen_inside
  · apply planeCoordinates.toHomeomorph.isConnected_image.mp
    change IsConnected (planeCoordinates '' curveInside C)
    rw [hin]
    exact hJ.isConnected_inside
  · apply planeCoordinates.toHomeomorph.isConnected_image.mp
    change IsConnected (planeCoordinates '' curveOutside C)
    rw [hout]
    exact hJ.isConnected_outside
  · rw [← isBounded_image_coordinates_iff, hin]
    exact hJ.isBounded_inside
  · rw [← isBounded_image_coordinates_iff, hout]
    exact hJ.not_isBounded_outside
  · exact frontier_eq_of_mapped_frontier (hin.symm ▸ hJ.frontier_inside)
  · exact frontier_eq_of_mapped_frontier (hout.symm ▸ hJ.frontier_outside)

namespace JordanRegion

variable {C C' : Set PlanePoint} (h : JordanRegion C)

include h

theorem component_eq_inside {p : PlanePoint} (hp : p ∈ curveInside C) :
    connectedComponentIn Cᶜ p = curveInside C := by
  apply Subset.antisymm
  · intro q hq
    exact ⟨connectedComponentIn_subset _ _ hq, connectedComponentIn_eq hq ▸ hp.2⟩
  · exact h.isConnected_inside.isPreconnected.subset_connectedComponentIn hp (fun _ hz => hz.1)

theorem component_eq_outside {p : PlanePoint} (hp : p ∈ curveOutside C) :
    connectedComponentIn Cᶜ p = curveOutside C := by
  apply Subset.antisymm
  · intro q hq
    exact ⟨connectedComponentIn_subset _ _ hq, connectedComponentIn_eq hq ▸ hp.2⟩
  · exact h.isConnected_outside.isPreconnected.subset_connectedComponentIn hp (fun _ hz => hz.1)

theorem closure_inside : closure (curveInside C) = curveDisk C := by
  rw [closure_eq_self_union_frontier, h.frontier_inside, curveDisk]

theorem interior_disk : interior (curveDisk C) = curveInside C := by
  apply compl_injective
  rw [← closure_compl, ← curveOutside_eq_compl_disk, closure_eq_self_union_frontier, h.frontier_outside]
  ext x
  by_cases hx : x ∈ C <;> simp [curveInside, curveOutside, hx]

theorem disk_subset_of_boundary_subset (h' : JordanRegion C') (hsub : C' ⊆ curveDisk C) :
    curveDisk C' ⊆ curveDisk C := by
  have ho : curveOutside C ⊆ C'ᶜ := by
    rw [curveOutside_eq_compl_disk]
    exact Set.compl_subset_compl.2 hsub
  obtain ⟨p, hp⟩ := h.isConnected_outside.nonempty
  have hcomp := h.isConnected_outside.isPreconnected.subset_connectedComponentIn hp ho
  have hside := ho hp
  rw [← curveInside_union_curveOutside C'] at hside
  rcases hside with hi | ho'
  · rw [h'.component_eq_inside hi] at hcomp
    exact (h.not_isBounded_outside (h'.isBounded_inside.subset hcomp)).elim
  · rw [h'.component_eq_outside ho', curveOutside_eq_compl_disk, curveOutside_eq_compl_disk] at hcomp
    exact Set.compl_subset_compl.1 hcomp

theorem inside_subset_of_disk_subset (h' : JordanRegion C') (hs : curveDisk C' ⊆ curveDisk C) :
    curveInside C' ⊆ curveInside C := by
  simpa only [h.interior_disk, h'.interior_disk] using interior_mono hs

end JordanRegion

namespace PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : PlaneDrawing G)

/-- Every open point of an edge on a Jordan boundary is on a triangular face on its inside. -/
theorem exists_inside_face_at_open_edge [Finite V] (hD : D.IsNearTriangulation)
    {C : Set PlanePoint} (hC : JordanRegion C) (hSupport : C ⊆ D.support)
    {a b : V} (hab : G.Adj a b) (he : (D.edge a b hab).image ⊆ C)
    {z : PlanePoint} (hz : z ∈ (D.edge a b hab).openImage) :
    ∃ t : Triangle G, a ∈ t.vertices ∧ b ∈ t.vertices ∧
      D.triangleInside t ⊆ curveInside C ∧ z ∈ D.triangleBoundary t := by
  obtain ⟨U, hU, hzU, hLocal⟩ := D.open_edge_isolated_from_others hab hz
  have hzC := he hz.1
  have hzCl : z ∈ closure (curveInside C) := frontier_subset_closure (hC.frontier_inside.symm ▸ hzC)
  have hzFree : z ∈ closure (curveInside C \ D.support) := by
    apply mem_closure_iff.2
    intro W hW hzW
    obtain ⟨x, hx⟩ := mem_closure_iff.1 hzCl (W ∩ U) (hW.inter hU) ⟨hzW, hzU⟩
    exact ⟨x, hx.1.1, hx.2, fun h => hx.2.1 (he (hLocal ⟨hx.1.2, h⟩))⟩
  let Candidates := {t : Triangle G // D.triangleInside t ⊆ curveInside C}
  letI : Finite (Triangle G) := finite_triangles
  have hCover : curveInside C \ D.support ⊆ ⋃ t : Candidates, D.triangleDisk t.val := by
    rintro p ⟨hpI, hp⟩
    have hSub : D.faceAt p ⊆ Cᶜ :=
      (connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hSupport)
    have hIn := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp) hSub
    rw [hC.component_eq_inside hpI] at hIn
    have hBound := hC.isBounded_inside.subset hIn
    obtain ⟨t, hF⟩ := D.bounded_face_has_triangle hD hp hBound
    have hEq := D.face_eq_triangleInside_of_frontier hp hBound t hF
    exact mem_iUnion.2 ⟨⟨t, hEq ▸ hIn⟩, Or.inl (hEq ▸ mem_connectedComponentIn hp)⟩
  have hClosed : IsClosed (⋃ t : Candidates, D.triangleDisk t.val) :=
    isClosed_iUnion_of_finite fun t => D.closure_triangleInside t.val ▸ isClosed_closure
  obtain ⟨⟨t, hsub⟩, ht⟩ := mem_iUnion.1 (closure_minimal hCover hClosed hzFree)
  have hzB := ht.resolve_left (fun h => (hsub h).1 hzC)
  refine ⟨t, ?_, ?_, hsub, hzB⟩
  · by_contra ha
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary t hab (Or.inl ha)) hz hzB
  · by_contra hb
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary t hab (Or.inr hb)) hz hzB

end PlaneDrawing
end NearTriangulations
