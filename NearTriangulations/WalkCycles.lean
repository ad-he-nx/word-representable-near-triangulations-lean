module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A repeated vertex in the tail allows a closed walk to be split into two
strictly shorter closed walks, by removing the intervening closed subwalk. -/
theorem exists_shorter_closed_walks {u : V} {p : G.Walk u u}
    (hPath : ¬p.tail.IsPath) :
    ∃ (v : V) (a : G.Walk u v) (b : G.Walk v v) (c : G.Walk v u),
      p = a.append (b.append c) ∧ b.length < p.length ∧ (a.append c).length < p.length := by
  cases p with
  | nil => exact (hPath (by simp)).elim
  | cons h q =>
    have hq : ¬q.IsPath := by simpa using hPath
    rw [Walk.isPath_iff_isSubwalk_imp_nil] at hq
    push Not at hq
    obtain ⟨v, b, ⟨a, c, hsplit⟩, hb⟩ := hq
    refine ⟨v, a.cons h, b, c, ?_, ?_, ?_⟩
    · simp [hsplit, Walk.append_assoc]
    · have hlen : q.length = a.length + b.length + c.length := by
        rw [hsplit]
        simp [Walk.length_append]
      simp only [Walk.length_cons]
      omega
    · have hlen : q.length = a.length + b.length + c.length := by
        rw [hsplit]
        simp [Walk.length_append]
      have hb' := Walk.not_nil_iff_lt_length.mp hb
      simp only [Walk.length_append, Walk.length_cons]
      omega

/-- A one-edge walk contains the unordered edge joining its endpoints. -/
theorem edge_mem_of_length_one {u v : V} (p : G.Walk u v) (hp : p.length = 1) :
    s(u, v) ∈ p.edges := by
  cases p with
  | nil => simp at hp
  | cons h q =>
    have hq : q.Nil := Walk.length_eq_zero_iff.mp (by simp_all)
    cases hq
    simp

theorem closed_walk_length_ne_one {u : V} (p : G.Walk u u) : p.length ≠ 1 :=
  fun h => (Walk.adj_of_length_eq_one h).ne rfl

/-- A shortest odd closed walk is a chordless simple cycle. -/
theorem exists_odd_chordless_cycle_of_odd_closed_walk
    (h : ∃ u, ∃ p : G.Walk u u, Odd p.length) :
    ∃ u, ∃ p : G.Walk u u, Odd p.length ∧ p.IsCycle ∧ p.IsChordless := by
  classical
  let P (n : ℕ) := ∃ u, ∃ p : G.Walk u u, Odd p.length ∧ p.length = n
  have hP : ∃ n, P n := by obtain ⟨u, p, hp⟩ := h; exact ⟨p.length, u, p, hp, rfl⟩
  obtain ⟨u, p, hpOdd, hpLen⟩ := Nat.find_spec hP
  have minimal {v : V} (q : G.Walk v v) (hq : Odd q.length) : p.length ≤ q.length := by
    rw [hpLen]
    exact Nat.find_min' hP ⟨v, q, hq, rfl⟩
  have hPath : p.tail.IsPath := by
    by_contra hNot
    obtain ⟨v, a, b, c, hsplit, hb, hac⟩ := exists_shorter_closed_walks hNot
    have hlen : p.length = (a.append c).length + b.length := by
      rw [hsplit]
      simp [Walk.length_append, Nat.add_assoc, Nat.add_comm]
    by_cases hOdd : Odd b.length
    · exact (Nat.not_lt_of_ge (minimal b hOdd)) hb
    · have hOdd' : Odd (a.append c).length := by
        rw [Nat.odd_iff, hlen] at hpOdd
        rw [Nat.not_odd_iff] at hOdd
        rw [Nat.odd_iff]
        omega
      exact (Nat.not_lt_of_ge (minimal (a.append c) hOdd')) hac
  have hCycle : p.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hPath, by have := closed_walk_length_ne_one p; obtain ⟨k, hk⟩ := hpOdd; omega⟩
  refine ⟨u, p, hpOdd, hCycle, Walk.isChordless_iff_forall_mem_edges.mpr ?_⟩
  intro a b ha hb hab
  by_contra hChord
  let q := p.rotate a ha
  have hLen : q.length = p.length := p.length_rotate a ha
  have hqb : b ∈ q.support := (p.mem_support_rotate_iff a ha).mpr hb
  have hqChord : s(a, b) ∉ q.edges := fun he =>
    hChord ((p.rotate_edges a ha).perm.mem_iff.mp he)
  let r := q.takeUntil b hqb
  let s' := q.dropUntil b hqb
  have hsplit : r.append s' = q := q.take_spec hqb
  have hr : 2 ≤ r.length := by
    by_contra hn
    have hn0 : r.length ≠ 0 := fun h =>
      Walk.not_nil_of_ne hab.ne (Walk.length_eq_zero_iff.mp h)
    have he := edge_mem_of_length_one r (by omega)
    exact hqChord (by rw [← hsplit, Walk.edges_append]; exact List.mem_append_left _ he)
  have hs : 2 ≤ s'.length := by
    by_contra hn
    have hn0 : s'.length ≠ 0 := fun h =>
      Walk.not_nil_of_ne hab.ne.symm (Walk.length_eq_zero_iff.mp h)
    have he := edge_mem_of_length_one s' (by omega)
    rw [Sym2.eq_swap] at he
    exact hqChord (by rw [← hsplit, Walk.edges_append]; exact List.mem_append_right _ he)
  have hlen : r.length + s'.length = p.length := by
    rw [← hLen, ← hsplit, Walk.length_append]
  have hr' : (r.concat hab.symm).length < p.length := by rw [Walk.length_concat]; omega
  have hs' : (s'.concat hab).length < p.length := by rw [Walk.length_concat]; omega
  by_cases ho : Odd (r.concat hab.symm).length
  · exact (Nat.not_lt_of_ge (minimal _ ho)) hr'
  · have ho' : Odd (s'.concat hab).length := by
      rw [Nat.not_odd_iff, Walk.length_concat] at ho
      rw [Nat.odd_iff, Walk.length_concat]
      rw [Nat.odd_iff, ← hlen] at hpOdd
      omega
    exact (Nat.not_lt_of_ge (minimal _ ho')) hs'

end NearTriangulations
