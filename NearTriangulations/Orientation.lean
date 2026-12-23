module

public import NearTriangulations.Graph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace Orientation

open Relation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

def IsAcyclic (O : Orientation G) : Prop := ∀ v, ¬TransGen O.arc v v

theorem IsSemiTransitive.acyclic (h : O.IsSemiTransitive) : O.IsAcyclic := h.1

theorem adj_of_arc {x y : V} (h : O.arc x y) : G.Adj x y :=
  (O.adj_iff x y).2 (Or.inl h)

theorem IsAcyclic.ne_of_reaches (h : O.IsAcyclic) {x y : V}
    (hxy : TransGen O.arc x y) : x ≠ y := by
  rintro rfl
  exact h _ hxy

theorem IsAcyclic.arc_of_reaches (h : O.IsAcyclic) {x y : V}
    (hxy : TransGen O.arc x y) (hadj : G.Adj x y) : O.arc x y := by
  rcases (O.adj_iff x y).1 hadj with hforward | hback
  · exact hforward
  · exact (h _ (.tail hxy hback)).elim

/-- The two chords forced by the shortcut condition on a three-edge directed path. -/
theorem IsSemiTransitive.chords_of_three_arcs (h : O.IsSemiTransitive) {a b c d : V}
    (hab : O.arc a b) (hbc : O.arc b c) (hcd : O.arc c d) (had : O.arc a d) :
    O.arc a c ∧ O.arc b d := by
  have hab' := (adj_of_arc hab).ne
  have hbc' := (adj_of_arc hbc).ne
  have hcd' := (adj_of_arc hcd).ne
  have had' := (adj_of_arc had).ne
  have hac' := h.acyclic.ne_of_reaches (.tail (.single hab) hbc)
  have hbd' := h.acyclic.ne_of_reaches (.tail (.single hbc) hcd)
  let path : Fin 4 → V := ![a, b, c, d]
  have hinj : Function.Injective path := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [path, ne_comm]
  have hpath (i : Fin 3) : O.arc (path i.castSucc) (path i.succ) := by
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
  have hshortcut := h.2 3 path (by decide) hinj hpath had
  exact ⟨hshortcut 0 2 (by decide), hshortcut 1 3 (by decide)⟩

/-- A middle lies on a two-edge directed path between the endpoints, in either order. -/
def Middle (O : Orientation G) (x y z : V) : Prop :=
  (O.arc x z ∧ O.arc z y) ∨ (O.arc y z ∧ O.arc z x)

theorem IsAcyclic.middle_iff_of_arc (h : O.IsAcyclic) {x y z : V} (hxy : O.arc x y) :
    O.Middle x y z ↔ O.arc x z ∧ O.arc z y := by
  constructor
  · rintro (hm | ⟨hyz, hzx⟩)
    · exact hm
    · exact (h x (.tail (.tail (.single hxy) hyz) hzx)).elim
  · exact Or.inl

private theorem IsSemiTransitive.middle_forward_of_nonadjacent (h : O.IsSemiTransitive)
    {x y z w : V} (hxz : O.arc x z) (hzy : O.arc z y)
    (hxw : G.Adj x w) (hyw : G.Adj y w) (hzw : ¬G.Adj z w) : O.arc x w ∧ O.arc w y := by
  have hnot_wx : ¬O.arc w x := by
    intro hwx
    have hwy := h.acyclic.arc_of_reaches (.tail (.tail (.single hwx) hxz) hzy) hyw.symm
    exact hzw (adj_of_arc (h.chords_of_three_arcs hwx hxz hzy hwy).1).symm
  have hnot_yw : ¬O.arc y w := by
    intro hyw'
    have hxw' := h.acyclic.arc_of_reaches (.tail (.tail (.single hxz) hzy) hyw') hxw
    exact hzw (adj_of_arc (h.chords_of_three_arcs hxz hzy hyw' hxw').2)
  exact ⟨((O.adj_iff x w).1 hxw).resolve_right hnot_wx,
    ((O.adj_iff y w).1 hyw).resolve_left hnot_yw⟩

private theorem IsSemiTransitive.middle_of_nonadjacent (h : O.IsSemiTransitive)
    {x y z w : V} (hm : O.Middle x y z) (hxw : G.Adj x w) (hyw : G.Adj y w)
    (hzw : ¬G.Adj z w) : O.Middle x y w := by
  rcases hm with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
  · exact Or.inl (h.middle_forward_of_nonadjacent hxz hzy hxw hyw hzw)
  · exact Or.inr (h.middle_forward_of_nonadjacent hyz hzx hyw hxw hzw)

/-- The diamond lemma. Nonadjacent common neighbours are both middles or both ends. -/
theorem IsSemiTransitive.middle_iff_of_nonadjacent (h : O.IsSemiTransitive)
    {x y z w : V} (hxz : G.Adj x z) (hyz : G.Adj y z) (hxw : G.Adj x w)
    (hyw : G.Adj y w) (hzw : ¬G.Adj z w) : O.Middle x y z ↔ O.Middle x y w :=
  ⟨fun hz => h.middle_of_nonadjacent hz hxw hyw hzw,
    fun hw => h.middle_of_nonadjacent hw hxz hyz (fun hwz => hzw hwz.symm)⟩

end Orientation
end NearTriangulations
