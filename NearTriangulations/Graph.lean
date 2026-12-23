module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.Chain

@[expose] public section

set_option backward.isDefEq.respectTransparency false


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
