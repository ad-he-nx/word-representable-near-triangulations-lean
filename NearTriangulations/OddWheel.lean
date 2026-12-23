module

public import NearTriangulations.Orientation

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace Orientation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

/-- Orient the hub's neighbourhood by reversing the arcs between its two sides. -/
def NeighbourArc (O : Orientation G) (hub x y : V) : Prop :=
  (O.arc x hub ∧ O.arc y hub ∧ O.arc x y) ∨
  (O.arc hub x ∧ O.arc hub y ∧ O.arc x y) ∨
  (O.arc hub x ∧ O.arc y hub ∧ O.arc y x)

theorem adj_of_neighbourArc {hub x y : V} (h : O.NeighbourArc hub x y) : G.Adj x y := by
  rcases h with ⟨_, _, hxy⟩ | ⟨_, _, hxy⟩ | ⟨_, _, hyx⟩
  · exact adj_of_arc hxy
  · exact adj_of_arc hxy
  · exact (adj_of_arc hyx).symm

theorem IsAcyclic.neighbourArc_or_reverse (h : O.IsAcyclic) {hub x y : V}
    (hx : G.Adj x hub) (hy : G.Adj y hub) (hxy : G.Adj x y) :
    O.NeighbourArc hub x y ∨ O.NeighbourArc hub y x := by
  rcases (O.adj_iff x hub).1 hx with hx | hx <;>
    rcases (O.adj_iff y hub).1 hy with hy | hy
  · rcases (O.adj_iff x y).1 hxy with hxy | hyx
    · exact Or.inl (Or.inl ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl ⟨hy, hx, hyx⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, h.arc_of_reaches (.tail (.single hx) hy) hxy⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h.arc_of_reaches (.tail (.single hy) hx) hxy.symm⟩))
  · rcases (O.adj_iff x y).1 hxy with hxy | hyx
    · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, hxy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, hyx⟩))

/-- The reoriented neighbourhood is transitive. Each compatible case uses one shortcut. -/
theorem IsSemiTransitive.neighbourArc_trans (h : O.IsSemiTransitive) {hub x y z : V}
    (hxy : O.NeighbourArc hub x y) (hyz : O.NeighbourArc hub y z) :
    O.NeighbourArc hub x z := by
  rcases hxy with ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩ | ⟨hx, hy, hyx⟩ <;>
    rcases hyz with ⟨hy', hz, hyz⟩ | ⟨hy', hz, hyz⟩ | ⟨hy', hz, hzy⟩
  all_goals try solve
    | exact (O.asymmetric _ _ hy hy').elim
  · exact Or.inl ⟨hx, hz, (h.chords_of_three_arcs hxy hyz hz hx).1⟩
  · exact Or.inr (Or.inl ⟨hx, hz, (h.chords_of_three_arcs hx hxy hyz hz).2⟩)
  · exact Or.inr (Or.inr ⟨hx, hz, (h.chords_of_three_arcs hz hx hxy hzy).1⟩)
  · exact Or.inr (Or.inr ⟨hx, hz, (h.chords_of_three_arcs hyz hz hx hyx).2⟩)

end Orientation

open Orientation

/-- A positive cyclic step shorter than the period changes the index. -/
private theorem mod_ne_add_mod {n i d : ℕ} (hd : 0 < d) (hdn : d < n) :
    i % n ≠ (i + d) % n := by
  have hi := Nat.mod_lt i (by omega : 0 < n)
  rw [← Nat.mod_add_mod i n d]
  by_cases hsmall : i % n + d < n
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hreduce : (i % n + d) % n = i % n + d - n :=
      (Nat.mod_eq_sub_mod (by omega : n ≤ i % n + d)).trans
        (Nat.mod_eq_of_lt (by omega))
    intro heq
    have := heq.trans hreduce
    omega

/-- The cyclic orientations must alternate because the two-step endpoints are nonadjacent. -/
theorem Orientation.IsSemiTransitive.noInducedOddWheel {V : Type*} {G : SimpleGraph V}
    {O : Orientation G} (h : O.IsSemiTransitive) : ¬HasInducedOddWheel G := by
  rintro ⟨k, hk, hub, rim, spokes, rimAdj⟩
  let n := 2 * k + 1
  have hn : 5 ≤ n := by dsimp [n]; omega
  let idx (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (by omega)⟩
  let v (i : ℕ) := rim (idx i)
  let forward (i : ℕ) := O.NeighbourArc hub (v i) (v (i + 1))
  have spoke (i : ℕ) : G.Adj (v i) hub := (spokes (idx i)).2.symm
  have step (i : ℕ) : ((idx i).val + 1) % n = (idx (i + 1)).val := Nat.mod_add_mod i n 1
  have edge (i : ℕ) : forward i ∨ O.NeighbourArc hub (v (i + 1)) (v i) :=
    h.acyclic.neighbourArc_or_reverse (spoke i) (spoke (i + 1))
      ((rimAdj (idx i) (idx (i + 1))).2 (Or.inl (step i)))
  have noChord (i : ℕ) : ¬G.Adj (v i) (v (i + 1 + 1)) := by
    intro hAdj
    rcases (rimAdj (idx i) (idx (i + 1 + 1))).1 hAdj with hfirst | hsecond
    · exact (mod_ne_add_mod (i := i + 1) (n := n) (d := 1) (by decide) (by omega))
        ((step i).symm.trans hfirst)
    · exact (mod_ne_add_mod (i := i) (n := n) (d := 3) (by decide) (by omega))
        (hsecond.symm.trans (step (i + 1 + 1)))
  have alternates (i : ℕ) : forward (i + 1) ↔ ¬forward i := by
    constructor
    · intro hnext hfirst
      exact noChord i (adj_of_neighbourArc (h.neighbourArc_trans hfirst hnext))
    · intro hnotFirst
      rcases edge (i + 1) with hnext | hnext
      · exact hnext
      · have hfirst := (edge i).resolve_left hnotFirst
        exact (noChord i (adj_of_neighbourArc (h.neighbourArc_trans hnext hfirst)).symm).elim
  have even (i : ℕ) : forward (2 * i) ↔ forward 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, alternates (2 * i + 1),
        alternates (2 * i), not_not, ih]
  have wrap : forward n ↔ forward 0 := by
    have hzero : idx n = idx 0 := Fin.ext (by simp [idx])
    have hone : idx (n + 1) = idx 1 := Fin.ext (by simp [idx])
    change O.NeighbourArc hub (rim (idx n)) (rim (idx (n + 1))) ↔
      O.NeighbourArc hub (rim (idx 0)) (rim (idx 1))
    rw [hzero, hone]
  have hOdd : forward n ↔ ¬forward 0 := (alternates (2 * k)).trans (not_congr (even k))
  have hcontr := wrap.symm.trans hOdd
  by_cases hzero : forward 0
  · exact hcontr.mp hzero hzero
  · exact hzero (hcontr.mpr hzero)

end NearTriangulations
