module

public import NearTriangulations.WalkCycles
public import NearTriangulations.PlanarStacks
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem getVert_mod_succ {u : V} (p : G.Walk u u) {i : ℕ} (hi : i < p.length) :
    p.getVert ((i + 1) % p.length) = p.getVert (i + 1) := by
  by_cases h : i + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have he : i + 1 = p.length := by omega
    rw [he, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

theorem cycle_index_injective {u : V} {p : G.Walk u u} (hc : p.IsCycle) :
    Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
  intro i j he
  apply Fin.ext
  exact hc.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
    (by change j.val ≤ p.length - 1; omega) he

theorem chordless_cycle_adjacency_iff {u : V} {p : G.Walk u u} (hc : p.IsCycle)
    (hChordless : p.IsChordless) (i j : Fin p.length) :
    G.Adj (p.getVert i.val) (p.getVert j.val) ↔ CyclicAdjacent i j := by
  constructor
  · intro h
    have he := hChordless.mem_edges (p.getVert_mem_support _) (p.getVert_mem_support _) h
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp he
    have hkLen : k < p.length := p.length_edges ▸ hk
    have hPair : s(p.getVert k, p.getVert (k + 1)) = s(p.getVert i.val, p.getVert j.val) := by
      simpa [Walk.edges, Walk.darts_getElem_eq_getVert, Dart.edge] using hAt
    rw [← getVert_mod_succ p hkLen, Sym2.eq, Sym2.rel_iff] at hPair
    let a : Fin p.length := ⟨k, hkLen⟩
    let b : Fin p.length := ⟨(k + 1) % p.length, Nat.mod_lt _ (by omega)⟩
    rcases hPair with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · have hia : a = i := cycle_index_injective hc hi
      have hjb : b = j := cycle_index_injective hc hj
      exact Or.inl (by rw [← hia, ← hjb])
    · have hja : a = j := cycle_index_injective hc hj
      have hib : b = i := cycle_index_injective hc hi
      exact Or.inr (by rw [← hja, ← hib])
  · rintro (h | h)
    · rw [← h, getVert_mod_succ p i.isLt]
      exact p.adj_getVert_succ i.isLt
    · rw [← h, getVert_mod_succ p j.isLt]
      exact (p.adj_getVert_succ j.isLt).symm

private theorem no_triangle_in_neighbourhood (hFree : G.CliqueFree 4) (x : V)
    {a b c : G.neighborSet x} (hab : (G.induce (G.neighborSet x)).Adj a b)
    (hbc : (G.induce (G.neighborSet x)).Adj b c) (hca : (G.induce (G.neighborSet x)).Adj c a) :
    False := by
  classical
  let t : Triangle G := ⟨a, b, c, hab, hbc, hca⟩
  have hAdj : ∀ ⦃z⦄, z ∈ t.vertexFinset → G.Adj x z := by
    intro z hz
    change z ∈ ({(a : V), (b : V), (c : V)} : Finset V) at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact a.property
    · exact b.property
    · exact c.property
  have hx : x ∉ t.vertexFinset := fun hx => (hAdj hx).ne rfl
  let K := StackedFilling.insertedClique t.isNClique hx hAdj
  exact hFree K.val K.property

/-- In a four-clique-free graph, an odd closed walk among neighbours gives an induced odd wheel. -/
theorem inducedOddWheel_of_odd_walk_in_neighbourhood (hFree : G.CliqueFree 4) (x : V)
    (hOdd : ∃ u, ∃ p : (G.induce (G.neighborSet x)).Walk u u, Odd p.length) :
    HasInducedOddWheel G := by
  obtain ⟨u, p, hpOdd, hp, hChordless⟩ := exists_odd_chordless_cycle_of_odd_closed_walk hOdd
  have hpLen : 3 ≤ p.length := hp.three_le_length
  have hne : p.length ≠ 3 := by
    intro h3
    have e₀ := p.adj_getVert_succ (i := 0) (by omega)
    have e₁ := p.adj_getVert_succ (i := 1) (by omega)
    have e₂ := p.adj_getVert_succ (i := 2) (by omega)
    have hend : p.getVert 3 = p.getVert 0 := by
      rw [← h3, Walk.getVert_length, Walk.getVert_zero]
    exact no_triangle_in_neighbourhood hFree x e₀ e₁ (hend ▸ e₂)
  obtain ⟨k, hk⟩ := hpOdd
  have he : 2 * k + 1 = p.length := by omega
  let rim₀ : Fin p.length ↪ G.neighborSet x :=
    ⟨fun i => p.getVert i.val, cycle_index_injective hp⟩
  let rim := ((finCongr he).toEmbedding.trans rim₀).trans (Function.Embedding.subtype _)
  refine ⟨k, by omega, x, rim, ?_, ?_⟩
  · intro i
    have h : G.Adj x (rim i) := (rim₀ (finCongr he i)).property
    exact ⟨h.ne, h⟩
  · intro i j
    have hh := chordless_cycle_adjacency_iff hp hChordless (finCongr he i) (finCongr he j)
    change (G.induce (G.neighborSet x)).Adj (p.getVert i.val) (p.getVert j.val) ↔ CyclicAdjacent i j
    simpa only [CyclicAdjacent, finCongr_apply_coe, ← he] using hh

theorem exists_two_colouring_of_no_odd_closed_walk
    (h : ∀ (v : V) (p : G.Walk v v), ¬Odd p.length) :
    ∃ c : V → Fin 2, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  classical
  let root (C : G.ConnectedComponent) : V := Classical.choose C.nonempty_supp
  have root_mem (C : G.ConnectedComponent) : G.connectedComponentMk (root C) = C :=
    Classical.choose_spec C.nonempty_supp
  let p (x : V) : G.Walk (root (G.connectedComponentMk x)) x :=
    Classical.choice (ConnectedComponent.exact (root_mem (G.connectedComponentMk x)))
  let c (x : V) : Fin 2 := ⟨(p x).length % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, ?_⟩
  intro x y hxy he
  have hRoot : root (G.connectedComponentMk y) = root (G.connectedComponentMk x) :=
    congrArg root (ConnectedComponent.sound hxy.reachable.symm)
  let q := (p y).copy hRoot rfl
  let loop := ((p x).concat hxy).append q.reverse
  have hLength : loop.length = (p x).length + 1 + (p y).length := by
    simp [loop, q, Walk.length_append, Walk.length_concat, Walk.length_reverse]
  have hMod := congrArg Fin.val he
  change (p x).length % 2 = (p y).length % 2 at hMod
  apply h _ loop
  rw [Nat.odd_iff, hLength]
  omega

/-- Every neighbourhood of a four-clique-free graph without induced odd wheels
has a proper two-colouring. -/
theorem exists_neighbour_two_colouring (hFree : G.CliqueFree 4) (hNoWheel : ¬HasInducedOddWheel G) :
    ∀ x, ∃ c : G.neighborSet x → Fin 2, ∀ ⦃a b⦄,
      (G.induce (G.neighborSet x)).Adj a b → c a ≠ c b := by
  intro x
  apply exists_two_colouring_of_no_odd_closed_walk
  intro v p hp
  exact hNoWheel (inducedOddWheel_of_odd_walk_in_neighbourhood hFree x ⟨v, p, hp⟩)

end NearTriangulations
