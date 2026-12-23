module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

abbrev PlanePoint := ℝ × ℝ
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

structure EdgeArc (p q : PlanePoint) where
  path : UnitInterval → PlanePoint
  continuous : Continuous path
  injective : Function.Injective path
  start : path ⟨0, by simp⟩ = p
  finish : path ⟨1, by simp⟩ = q

def EdgeArc.image {p q : PlanePoint} (arc : EdgeArc p q) : Set PlanePoint :=
  Set.range arc.path

variable {V : Type*}

/-- A drawing by simple arcs, with vertex intersections only at shared endpoints. -/
structure PlaneDrawing (G : SimpleGraph V) where
  vertex : V → PlanePoint
  vertex_injective : Function.Injective vertex
  edge : (x y : V) → G.Adj x y → EdgeArc (vertex x) (vertex y)
  reverse_image : ∀ x y (h : G.Adj x y), (edge x y h).image = (edge y x h.symm).image
  vertex_on_edge : ∀ x y (h : G.Adj x y) z,
    vertex z ∈ (edge x y h).image → z = x ∨ z = y
  edge_intersection : ∀ x y u v (hxy : G.Adj x y) (huv : G.Adj u v),
    ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
    ∀ p, p ∈ (edge x y hxy).image → p ∈ (edge u v huv).image →
      ∃ z, (z = x ∨ z = y) ∧ (z = u ∨ z = v) ∧ p = vertex z

variable {G : SimpleGraph V}

def PlaneDrawing.support (drawing : PlaneDrawing G) : Set PlanePoint :=
  Set.range drawing.vertex ∪
    {p | ∃ (x y : V) (h : G.Adj x y), p ∈ (drawing.edge x y h).image}

/-- For a point outside the drawing, this is its face. -/
def PlaneDrawing.faceAt (drawing : PlaneDrawing G) (p : PlanePoint) : Set PlanePoint :=
  connectedComponentIn drawing.supportᶜ p

/-- Every bounded complementary component has a triangle as its entire frontier. -/
def PlaneDrawing.IsNearTriangulation (drawing : PlaneDrawing G) : Prop :=
  ∀ p ∉ drawing.support, Bornology.IsBounded (drawing.faceAt p) →
    ∃ (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x),
      frontier (drawing.faceAt p) =
        (drawing.edge x y hxy).image ∪ (drawing.edge y z hyz).image ∪
          (drawing.edge z x hzx).image

def IsNearTriangulation (G : SimpleGraph V) : Prop :=
  ∃ drawing : PlaneDrawing G, drawing.IsNearTriangulation

end NearTriangulations
