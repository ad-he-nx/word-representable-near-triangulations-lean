module

public import NearTriangulations.Plane
public import Mathlib.Topology.UnitInterval

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set

variable {V : Type*} {G : SimpleGraph V}

/-- A triangle is a 3-cycle. Its vertices are distinct by irreflexivity of adjacency. -/
structure Triangle (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  ab : G.Adj a b
  bc : G.Adj b c
  ca : G.Adj c a

theorem EdgeArc.start_mem_image {p q : PlanePoint} (arc : EdgeArc p q) : p ∈ arc.image :=
  ⟨⟨0, by simp⟩, arc.start⟩

theorem EdgeArc.finish_mem_image {p q : PlanePoint} (arc : EdgeArc p q) : q ∈ arc.image :=
  ⟨⟨1, by simp⟩, arc.finish⟩

theorem EdgeArc.isConnected_image {p q : PlanePoint} (arc : EdgeArc p q) :
    IsConnected arc.image :=
  isConnected_range arc.continuous

namespace PlaneDrawing

variable (drawing : PlaneDrawing G)

def triangleBoundary (t : Triangle G) : Set PlanePoint :=
  (drawing.edge t.a t.b t.ab).image ∪ (drawing.edge t.b t.c t.bc).image ∪
    (drawing.edge t.c t.a t.ca).image

/-- The points of the complement whose connected component is bounded. -/
def triangleInside (t : Triangle G) : Set PlanePoint :=
  {p | p ∉ drawing.triangleBoundary t ∧
    Bornology.IsBounded (connectedComponentIn (drawing.triangleBoundary t)ᶜ p)}

/-- The points of the complement whose connected component is unbounded. -/
def triangleOutside (t : Triangle G) : Set PlanePoint :=
  {p | p ∉ drawing.triangleBoundary t ∧
    ¬Bornology.IsBounded (connectedComponentIn (drawing.triangleBoundary t)ᶜ p)}

theorem triangleInside_union_triangleOutside (t : Triangle G) :
    drawing.triangleInside t ∪ drawing.triangleOutside t = (drawing.triangleBoundary t)ᶜ := by
  ext p
  change (_ ∧ _) ∨ (_ ∧ _) ↔ p ∉ drawing.triangleBoundary t
  by_cases h : Bornology.IsBounded (connectedComponentIn (drawing.triangleBoundary t)ᶜ p)
  <;> simp [h]

theorem disjoint_triangleInside_triangleOutside (t : Triangle G) :
    Disjoint (drawing.triangleInside t) (drawing.triangleOutside t) :=
  Set.disjoint_left.2 fun _ hp hq => hq.2 hp.2

/-- Consecutive sides with distinct outer endpoints can only meet at their shared vertex. -/
theorem edge_images_meet_at_shared_vertex {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : x ≠ z) {p : PlanePoint} (h₁ : p ∈ (drawing.edge x y hxy).image)
    (h₂ : p ∈ (drawing.edge y z hyz).image) : p = drawing.vertex y := by
  have hne : ¬((x = y ∧ y = z) ∨ (x = z ∧ y = y)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hxy.ne h
    · exact hxz h
  obtain ⟨v, hv₁, hv₂, rfl⟩ := drawing.edge_intersection x y y z hxy hyz hne p h₁ h₂
  rcases hv₁ with rfl | rfl
  · rcases hv₂ with h | h
    · exact (hxy.ne h).elim
    · exact (hxz h).elim
  · rfl

private theorem edge_images_disjoint_of_endpoints_off {x y u v : V}
    (hxy : G.Adj x y) (huv : G.Adj u v)
    (hx : drawing.vertex x ∉ (drawing.edge u v huv).image)
    (hy : drawing.vertex y ∉ (drawing.edge u v huv).image) :
    Disjoint (drawing.edge x y hxy).image (drawing.edge u v huv).image := by
  have hne : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hx (drawing.edge _ _ huv).start_mem_image
    · exact hx (drawing.edge _ _ huv).finish_mem_image
  refine Set.disjoint_left.2 fun p hp hq => ?_
  obtain ⟨w, hw, _, rfl⟩ := drawing.edge_intersection x y u v hxy huv hne p hp hq
  rcases hw with rfl | rfl
  · exact hx hq
  · exact hy hq

/-- If both endpoints avoid the triangle, their edge avoids the entire triangle. -/
theorem edge_image_disjoint_triangleBoundary (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hx : drawing.vertex x ∉ drawing.triangleBoundary t)
    (hy : drawing.vertex y ∉ drawing.triangleBoundary t) :
    Disjoint (drawing.edge x y hxy).image (drawing.triangleBoundary t) := by
  have offSide {u v : V} (huv : G.Adj u v)
      (hside : (drawing.edge u v huv).image ⊆ drawing.triangleBoundary t) :
      Disjoint (drawing.edge x y hxy).image (drawing.edge u v huv).image :=
    drawing.edge_images_disjoint_of_endpoints_off hxy huv
      (fun hp => hx (hside hp)) (fun hp => hy (hside hp))
  rw [triangleBoundary, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨offSide t.ab (fun _ hp => Or.inl (Or.inl hp)),
      offSide t.bc (fun _ hp => Or.inl (Or.inr hp))⟩,
    offSide t.ca (fun _ hp => Or.inr hp)⟩

/-- Adjacent vertices off the triangle belong to the same component of its complement. -/
theorem adj_mem_component_compl_triangleBoundary (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hx : drawing.vertex x ∉ drawing.triangleBoundary t)
    (hy : drawing.vertex y ∉ drawing.triangleBoundary t) :
    drawing.vertex y ∈ connectedComponentIn (drawing.triangleBoundary t)ᶜ (drawing.vertex x) := by
  let arc := drawing.edge x y hxy
  have hsubset : arc.image ⊆ (drawing.triangleBoundary t)ᶜ :=
    fun _ hp => Set.disjoint_left.mp (drawing.edge_image_disjoint_triangleBoundary t hxy hx hy) hp
  exact arc.isConnected_image.isPreconnected.subset_connectedComponentIn
    arc.start_mem_image hsubset arc.finish_mem_image

/-- There is no edge from a vertex strictly inside the triangle to one strictly outside. -/
theorem not_adj_triangleInside_triangleOutside (t : Triangle G) {x y : V}
    (hx : drawing.vertex x ∈ drawing.triangleInside t)
    (hy : drawing.vertex y ∈ drawing.triangleOutside t) : ¬G.Adj x y := by
  intro hxy
  have hm := drawing.adj_mem_component_compl_triangleBoundary t hxy hx.1 hy.1
  exact hy.2 ((connectedComponentIn_eq hm) ▸ hx.2)

end PlaneDrawing

end NearTriangulations
