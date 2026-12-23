module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.Chain
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Connected.Basic

/-! # Word-representable near-triangulations containing K₄ -/

@[expose] public section

namespace NearTriangulations

variable {V : Type*}

/-- In the subword on `x` and `y`, consecutive letters differ. -/
def Alternates [DecidableEq V] (word : List V) (x y : V) : Prop :=
  (word.filter fun v => decide (v = x ∨ v = y)).IsChain (· ≠ ·)

/-- Every vertex occurs in the word, and alternation encodes adjacency. -/
def WordRepresentable [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ word : List V, (∀ v, v ∈ word) ∧
    ∀ x y, x ≠ y → (Alternates word x y ↔ G.Adj x y)

/-- Adjacency in cyclic index order, including the last-to-first edge. -/
def CyclicAdjacent {n : ℕ} (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

def HasInducedOddWheel (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (_ : 2 ≤ k) (hub : V) (rim : Fin (2 * k + 1) ↪ V),
    (∀ i, hub ≠ rim i ∧ G.Adj hub (rim i)) ∧
    ∀ i j, G.Adj (rim i) (rim j) ↔ CyclicAdjacent i j

abbrev FourClique (G : SimpleGraph V) := {vertices : Finset V // G.IsNClique 4 vertices}

/-- The witness is outside the clique and tested for adjacency in the whole graph. -/
def Decorated (G : SimpleGraph V) (K : FourClique G) (x y : K.val) : Prop :=
  ∃ z : V, z ∉ K.val ∧ G.Adj z x ∧ G.Adj z y ∧
    ∀ v ∈ K.val, v ≠ x → v ≠ y → ¬G.Adj z v

/-- A fixed-point-free involution on each four-clique encodes its two unordered pairs. -/
structure DiagonalSystem (G : SimpleGraph V) [DecidableEq V] where
  mate : (K : FourClique G) → K.val → K.val
  mate_involutive : ∀ K, Function.Involutive (mate K)
  mate_ne : ∀ K x, mate K x ≠ x
  undecorated : ∀ K x, ¬Decorated G K x (mate K x)
  agrees : ∀ (K L : FourClique G), (K.val ∩ L.val).card = 3 →
    ∃ (x : K.val) (y : L.val), (x : V) = (y : V) ∧
      (mate K x : V) = (mate L y : V)

structure Orientation (G : SimpleGraph V) where
  arc : V → V → Prop
  adj_iff : ∀ x y, G.Adj x y ↔ arc x y ∨ arc y x
  asymmetric : ∀ x y, arc x y → ¬arc y x

/-- Acyclicity and the shortcut condition, for paths of at least two edges. -/
def Orientation.IsSemiTransitive {G : SimpleGraph V} (O : Orientation G) : Prop :=
  (∀ v, ¬Relation.TransGen O.arc v v) ∧
    ∀ (k : ℕ) (path : Fin (k + 1) → V), 2 ≤ k → Function.Injective path →
      (∀ i : Fin k, O.arc (path i.castSucc) (path i.succ)) →
      O.arc (path 0) (path (Fin.last k)) →
      ∀ i j, i < j → O.arc (path i) (path j)

def HasSemiTransitiveOrientation (G : SimpleGraph V) : Prop :=
  ∃ O : Orientation G, O.IsSemiTransitive

end NearTriangulations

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

namespace NearTriangulations

universe u

def Theorem1_5 : Prop :=
  ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
    IsNearTriangulation G →
    (WordRepresentable G ↔ ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G))

theorem theorem1_5 : Theorem1_5.{u} := by sorry

theorem wordRepresentable_necessity_of_nearTriangulation
    {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (hNear : IsNearTriangulation G) (hWord : WordRepresentable G) :
    ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) := by sorry

theorem wordRepresentable_iff_hasSemiTransitiveOrientation
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} :
    WordRepresentable G ↔ HasSemiTransitiveOrientation G := by sorry

end NearTriangulations
