module

public import NearTriangulations.Triangle
public import Mathlib.Topology.Path
public import Schoenflies.JordanClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology

/-- The coordinate change preserves boundedness in the drawing's plane. -/
noncomputable def planeCoordinates : PlanePoint ≃L[ℝ] Schoenflies.Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem isBounded_image_coordinates_iff (s : Set PlanePoint) :
    IsBounded (planeCoordinates '' s) ↔ IsBounded s := by
  constructor
  · intro h
    have h' := planeCoordinates.symm.toContinuousLinearMap.lipschitzWith.isBounded_image h
    simpa [Set.image_image, Function.comp_def] using h'
  · exact planeCoordinates.toContinuousLinearMap.lipschitzWith.isBounded_image

theorem isBounded_mapped_component_iff {C : Set PlanePoint} {p : PlanePoint}
    (hp : p ∉ C) :
    IsBounded (connectedComponentIn (planeCoordinates '' C)ᶜ (planeCoordinates p)) ↔
      IsBounded (connectedComponentIn Cᶜ p) := by
  have h := planeCoordinates.toHomeomorph.image_connectedComponentIn (s := Cᶜ) hp
  change planeCoordinates '' connectedComponentIn Cᶜ p =
    connectedComponentIn (planeCoordinates '' Cᶜ) (planeCoordinates p) at h
  rw [Set.image_compl_eq planeCoordinates.bijective] at h
  rw [← h, isBounded_image_coordinates_iff]

theorem frontier_eq_of_mapped_frontier {s t : Set PlanePoint}
    (h : frontier (planeCoordinates '' s) = planeCoordinates '' t) : frontier s = t := by
  apply planeCoordinates.injective.image_injective
  change planeCoordinates.toHomeomorph '' frontier s = planeCoordinates '' t
  rw [planeCoordinates.toHomeomorph.image_frontier]
  exact h

theorem EdgeArc.image_coordinates_isArcBetween {p q : PlanePoint} (arc : EdgeArc p q) :
    Schoenflies.IsArcBetween (planeCoordinates '' arc.image) (planeCoordinates p)
      (planeCoordinates q) := by
  let γ : Path (planeCoordinates p) (planeCoordinates q) :=
    { toFun := planeCoordinates ∘ arc.path
      continuous_toFun := planeCoordinates.continuous.comp arc.continuous
      source' := congrArg planeCoordinates arc.start
      target' := congrArg planeCoordinates arc.finish }
  refine ⟨γ.extend, γ.continuous_extend.continuousOn, ?_, ?_, γ.extend_zero, γ.extend_one⟩
  · intro x hx y hy hxy
    rw [γ.extend_apply hx, γ.extend_apply hy] at hxy
    exact congrArg Subtype.val (arc.injective (planeCoordinates.injective hxy))
  · change γ.extend '' _ = planeCoordinates '' Set.range arc.path
    rw [γ.image_extend_of_subset Subset.rfl, ← Set.range_comp]
    rfl

variable {V : Type*} {G : SimpleGraph V}

namespace PlaneDrawing

variable (drawing : PlaneDrawing G)

/-- The three arcs of the triangle form a Jordan curve in Euclidean coordinates. -/
theorem image_triangleBoundary_isJordanCurve (t : Triangle G) :
    Schoenflies.IsJordanCurve (planeCoordinates '' drawing.triangleBoundary t) := by
  have meet {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
      {p : Schoenflies.Plane} (h₁ : p ∈ planeCoordinates '' (drawing.edge x y hxy).image)
      (h₂ : p ∈ planeCoordinates '' (drawing.edge y z hyz).image) :
      p = planeCoordinates (drawing.vertex y) := by
    obtain ⟨q, hq, rfl⟩ := h₁
    exact congrArg planeCoordinates (drawing.edge_images_meet_at_shared_vertex hxy hyz hxz hq
      (planeCoordinates.injective.mem_set_image.mp h₂))
  have hab := (drawing.edge t.a t.b t.ab).image_coordinates_isArcBetween
  have hbc := (drawing.edge t.b t.c t.bc).image_coordinates_isArcBetween
  have hca := (drawing.edge t.c t.a t.ca).image_coordinates_isArcBetween
  have habbc := hab.concatenate hbc (fun _ hp hq => meet t.ab t.bc t.ca.ne.symm hp hq)
  rw [triangleBoundary, Set.image_union, Set.image_union]
  refine Schoenflies.IsJordanCurve.of_two_arcs habbc hca ?_
  intro p hp hq
  rcases hp with hp | hp
  · exact Or.inl (meet t.ca t.ab t.bc.ne.symm hq hp)
  · exact Or.inr (meet t.bc t.ca t.ab.ne.symm hp hq)

theorem image_triangleInside (t : Triangle G) :
    planeCoordinates '' drawing.triangleInside t =
      Schoenflies.inside (planeCoordinates '' drawing.triangleBoundary t) := by
  ext q
  obtain ⟨p, rfl⟩ := planeCoordinates.surjective q
  rw [planeCoordinates.injective.mem_set_image, Schoenflies.mem_inside_iff]
  change (p ∉ _ ∧ _) ↔ (planeCoordinates p ∉ _ ∧ _)
  rw [planeCoordinates.injective.mem_set_image]
  exact and_congr_right fun hp => (isBounded_mapped_component_iff hp).symm

theorem image_triangleOutside (t : Triangle G) :
    planeCoordinates '' drawing.triangleOutside t =
      Schoenflies.outside (planeCoordinates '' drawing.triangleBoundary t) := by
  ext q
  obtain ⟨p, rfl⟩ := planeCoordinates.surjective q
  rw [planeCoordinates.injective.mem_set_image, Schoenflies.mem_outside_iff]
  change (p ∉ _ ∧ _) ↔ (planeCoordinates p ∉ _ ∧ _)
  rw [planeCoordinates.injective.mem_set_image]
  exact and_congr_right fun hp => not_congr (isBounded_mapped_component_iff hp).symm

/-- The bounded and unbounded sides are connected open sets with the triangle as frontier. -/
structure TriangleSeparation (t : Triangle G) : Prop where
  isOpen_inside : IsOpen (drawing.triangleInside t)
  isOpen_outside : IsOpen (drawing.triangleOutside t)
  isConnected_inside : IsConnected (drawing.triangleInside t)
  isConnected_outside : IsConnected (drawing.triangleOutside t)
  isBounded_inside : IsBounded (drawing.triangleInside t)
  not_isBounded_outside : ¬IsBounded (drawing.triangleOutside t)
  frontier_inside : frontier (drawing.triangleInside t) = drawing.triangleBoundary t
  frontier_outside : frontier (drawing.triangleOutside t) = drawing.triangleBoundary t

/-- Every drawn triangle has one bounded and one unbounded side. -/
theorem triangle_separates (t : Triangle G) : drawing.TriangleSeparation t := by
  have h := Schoenflies.jordan_curve_theorem (drawing.image_triangleBoundary_isJordanCurve t)
  have hin := drawing.image_triangleInside t
  have hout := drawing.image_triangleOutside t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply planeCoordinates.toHomeomorph.isOpen_image.mp
    change IsOpen (planeCoordinates '' drawing.triangleInside t)
    rw [hin]
    exact h.isOpen_inside
  · apply planeCoordinates.toHomeomorph.isOpen_image.mp
    change IsOpen (planeCoordinates '' drawing.triangleOutside t)
    rw [hout]
    exact h.isOpen_outside
  · apply planeCoordinates.toHomeomorph.isConnected_image.mp
    change IsConnected (planeCoordinates '' drawing.triangleInside t)
    rw [hin]
    exact h.isConnected_inside
  · apply planeCoordinates.toHomeomorph.isConnected_image.mp
    change IsConnected (planeCoordinates '' drawing.triangleOutside t)
    rw [hout]
    exact h.isConnected_outside
  · rw [← isBounded_image_coordinates_iff, hin]
    exact h.isBounded_inside
  · rw [← isBounded_image_coordinates_iff, hout]
    exact h.not_isBounded_outside
  · exact frontier_eq_of_mapped_frontier (hin.symm ▸ h.frontier_inside)
  · exact frontier_eq_of_mapped_frontier (hout.symm ▸ h.frontier_outside)

theorem component_eq_triangleInside (t : Triangle G) {p : PlanePoint}
    (hp : p ∈ drawing.triangleInside t) :
    connectedComponentIn (drawing.triangleBoundary t)ᶜ p = drawing.triangleInside t := by
  have hconnected := (drawing.triangle_separates t).isConnected_inside
  refine Set.Subset.antisymm ?_
    (hconnected.isPreconnected.subset_connectedComponentIn hp (fun _ h => h.1))
  intro q hq
  exact ⟨connectedComponentIn_subset _ _ hq, (connectedComponentIn_eq hq) ▸ hp.2⟩

theorem component_eq_triangleOutside (t : Triangle G) {p : PlanePoint}
    (hp : p ∈ drawing.triangleOutside t) :
    connectedComponentIn (drawing.triangleBoundary t)ᶜ p = drawing.triangleOutside t := by
  have hconnected := (drawing.triangle_separates t).isConnected_outside
  refine Set.Subset.antisymm ?_
    (hconnected.isPreconnected.subset_connectedComponentIn hp (fun _ h => h.1))
  intro q hq
  exact ⟨connectedComponentIn_subset _ _ hq, (connectedComponentIn_eq hq) ▸ hp.2⟩

end PlaneDrawing

end NearTriangulations
