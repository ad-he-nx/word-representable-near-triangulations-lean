module

public import NearTriangulations.CoreColourReduction
public import NearTriangulations.NeighbourColouring
public import NearTriangulations.PlanarWalkWeights
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Map the labels at the second endpoint of an edge back to the first endpoint.
At each vertex the local label of the vertex itself is zero. -/
private def across (a b : Fin 2) : Equiv.Perm (Fin 3) :=
  ((Equiv.swap (1 : Fin 3) b.succ).symm.trans (Equiv.swap 0 1)).trans (Equiv.swap 1 a.succ)

private theorem across_zero : ∀ a b : Fin 2, across a b 0 = a.succ := by decide

private theorem across_inverse : ∀ a b : Fin 2, across a b * across b a = 1 := by decide

private theorem across_triangle : ∀ ab ac ba bc ca cb : Fin 2,
    ab ≠ ac → ba ≠ bc → ca ≠ cb →
    across ab ba = across ac ca * across cb bc := by decide

private noncomputable def colourWeight (c : ∀ a, G.neighborSet a → Fin 2) (a b : V) :
    Equiv.Perm (Fin 3) := by
  classical
  exact if h : G.Adj a b then across (c a ⟨b, h⟩) (c b ⟨a, h.symm⟩) else 1

private theorem colourWeight_of_adj (c : ∀ a, G.neighborSet a → Fin 2) {a b : V}
    (h : G.Adj a b) :
    colourWeight c a b = across (c a ⟨b, h⟩) (c b ⟨a, h.symm⟩) := by
  simp [colourWeight, h]

private theorem colourWeight_inverse (c : ∀ a, G.neighborSet a → Fin 2)
    {a b : V} (h : G.Adj a b) : colourWeight c a b * colourWeight c b a = 1 := by
  rw [colourWeight_of_adj c h, colourWeight_of_adj c h.symm]
  exact across_inverse _ _

private theorem colourWeight_triangle (c : ∀ a, G.neighborSet a → Fin 2)
    (hc : ∀ a ⦃x y : G.neighborSet a⦄, (G.induce (G.neighborSet a)).Adj x y → c a x ≠ c a y)
    {a b d : V} (hab : G.Adj a b) (had : G.Adj a d) (hdb : G.Adj d b) :
    colourWeight c a b = colourWeight c a d * colourWeight c d b := by
  rw [colourWeight_of_adj c hab, colourWeight_of_adj c had, colourWeight_of_adj c hdb]
  apply across_triangle
  · exact hc a (x := ⟨b, hab⟩) (y := ⟨d, had⟩) hdb.symm
  · exact hc b (x := ⟨a, hab.symm⟩) (y := ⟨d, hdb.symm⟩) had
  · exact hc d (x := ⟨a, had.symm⟩) (y := ⟨b, hdb⟩) hab

/-- Transfer the label zero at each vertex along a walk to the same root. Triangle
relations give path independence, and the transfer across an edge changes zero. -/
theorem PlaneDrawing.exists_three_colouring_of_neighbour_two_colouring
    [Finite V] [Nonempty V] (D : PlaneDrawing G) (hD : D.IsNearTriangulation) (hConn : G.Preconnected)
    (hNeighbour : ∀ x, ∃ c : G.neighborSet x → Fin 2, ∀ ⦃a b⦄,
      (G.induce (G.neighborSet x)).Adj a b → c a ≠ c b) :
    ∃ colour : V → Fin 3, ProperColourOn G Set.univ colour := by
  classical
  let c (x : V) : G.neighborSet x → Fin 2 := (hNeighbour x).choose
  have hc (x : V) : ∀ ⦃a b : G.neighborSet x⦄,
      (G.induce (G.neighborSet x)).Adj a b → c x a ≠ c x b := (hNeighbour x).choose_spec
  let root : V := Classical.choice ‹Nonempty V›
  let p (v : V) : G.Walk root v := Classical.choice (hConn root v)
  let w := colourWeight c
  let colour (v : V) : Fin 3 := walkWeight w (p v) 0
  refine ⟨colour, ?_⟩
  intro a b _ _ hab
  have hInv {a b : V} (h : G.Adj a b) : w a b * w b a = 1 := colourWeight_inverse c h
  have hTriangle {a b d : V} (h₁ : G.Adj a b) (h₂ : G.Adj a d) (h₃ : G.Adj d b) :
      w a b = w a d * w d b := colourWeight_triangle c hc h₁ h₂ h₃
  have hClosed := D.closed_walk_weight_eq_one hD w (fun {_ _} h => hInv h)
    (fun {_ _ _} h₁ h₂ h₃ => hTriangle h₁ h₂ h₃) (((p a).concat hab).append (p b).reverse)
  rw [walkWeight_append, walkWeight_concat, walkWeight_reverse w (fun {_ _} h => hInv h)] at hClosed
  have hEqual : walkWeight w (p a) * w a b = walkWeight w (p b) := by
    calc
      walkWeight w (p a) * w a b =
        ((walkWeight w (p a) * w a b) * (walkWeight w (p b))⁻¹) * walkWeight w (p b) := by
          rw [mul_assoc (walkWeight w (p a) * w a b), inv_mul_cancel, mul_one]
      _ = walkWeight w (p b) := by rw [hClosed, one_mul]
  have hZero : w a b 0 ≠ 0 := by
    change colourWeight c a b 0 ≠ 0
    rw [colourWeight_of_adj c hab, across_zero]
    exact Fin.succ_ne_zero _
  change walkWeight w (p a) 0 ≠ walkWeight w (p b) 0
  rw [← hEqual, Equiv.Perm.mul_apply]
  exact (walkWeight w (p a)).injective.ne hZero.symm

/-- The core three-colouring lemma. The walk proof needs only connectedness of
the drawing’s graph and the hypotheses on four-cliques and odd wheels. -/
theorem twoConnectedCoreColouring : TwoConnectedCoreColouring.{u} := by
  intro V _ G hCard hConn _ hNear hFree hNoWheel
  letI : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨D, hD⟩ := hNear
  exact D.exists_three_colouring_of_neighbour_two_colouring hD hConn
    (exists_neighbour_two_colouring hFree hNoWheel)

end NearTriangulations
