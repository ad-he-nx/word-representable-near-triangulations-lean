module

public import NearTriangulations.FillingOrientation

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}

/-- The decomposition required by the six-level construction. The planar proof must supply
these data, including the maximality condition on common neighbours of a boundary triangle. -/
structure CoreWithFillings (G : SimpleGraph V) (n : ℕ) where
  core : Finset V
  boundary : Fin n → Finset V
  interior : Fin n → Finset V
  boundary_subset : ∀ i, boundary i ⊆ core
  interior_disjoint_core : ∀ i, Disjoint (interior i) core
  interiors_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (interior i) (interior j)
  boundaries_distinct : ∀ ⦃i j⦄, i ≠ j → boundary i ≠ boundary j
  cover : ∀ x, x ∈ core ∨ ∃ i, x ∈ interior i
  stacked : ∀ i, StackedFilling G (boundary i) (boundary i ∪ interior i)
  separated : ∀ i ⦃x y⦄, x ∈ interior i → y ∉ boundary i ∪ interior i → ¬G.Adj x y
  noExternalComplete : ∀ i ⦃z⦄, z ∉ boundary i ∪ interior i →
    ¬∀ ⦃x⦄, x ∈ boundary i → G.Adj z x

structure FillingColours (μ : DiagonalSystem G) (c : V → Fin 3) (base piece : Finset V) where
  colour : V → Fin 4
  partner : Fin 3
  agrees : ∀ ⦃x⦄, x ∈ base → colour x = (c x).castSucc
  proper : ProperColourOn G (piece : Set V) colour
  pairs : MatchesColours μ piece colour partner

namespace CoreWithFillings

variable (D : CoreWithFillings G n)

def piece (i : Fin n) : Finset V := D.boundary i ∪ D.interior i

theorem mem_piece_of_boundary {i : Fin n} {x : V} (hx : x ∈ D.boundary i) : x ∈ D.piece i :=
  Finset.mem_union.2 (Or.inl hx)

theorem mem_piece_of_interior {i : Fin n} {x : V} (hx : x ∈ D.interior i) : x ∈ D.piece i :=
  Finset.mem_union.2 (Or.inr hx)

theorem not_core_of_interior {i : Fin n} {x : V} (hx : x ∈ D.interior i) : x ∉ D.core :=
  Finset.disjoint_left.1 (D.interior_disjoint_core i) hx

theorem mem_boundary_of_core_and_piece {i : Fin n} {x : V} (hc : x ∈ D.core) (hp : x ∈ D.piece i) :
    x ∈ D.boundary i :=
  (Finset.mem_union.1 hp).resolve_right (fun hx => D.not_core_of_interior hx hc)

noncomputable def colourFilling (μ : DiagonalSystem G) {c : V → Fin 3}
    (hc : ProperColourOn G (D.core : Set V) c) (i : Fin n) : FillingColours μ c (D.boundary i) (D.piece i) := by
  let h := (D.stacked i).exists_colouring (hc.mono (D.boundary_subset i))
  let χ := Classical.choose h
  have hχ := Classical.choose_spec h
  let hpair := (D.stacked i).exists_uniform_pairing μ hχ.2
  exact ⟨χ, Classical.choose hpair, hχ.1, hχ.2, Classical.choose_spec hpair⟩

variable {μ : DiagonalSystem G} {c : V → Fin 3}
variable (col : ∀ i, FillingColours μ c (D.boundary i) (D.piece i))

/-- The level in the core is its core colour. Elsewhere it is the level of the unique filling. -/
noncomputable def sixLevel (x : V) : Fin 6 :=
  if h : x ∈ D.core then coreLevel (c x)
  else
    let i := Classical.choose ((D.cover x).resolve_left h)
    fillingLevel (col i).partner ((col i).colour x)

theorem level_on_core {x : V} (hx : x ∈ D.core) : D.sixLevel col x = coreLevel (c x) := by
  rw [sixLevel, dif_pos hx]

theorem level_on_piece {i : Fin n} {x : V} (hx : x ∈ D.piece i) :
    D.sixLevel col x = fillingLevel (col i).partner ((col i).colour x) := by
  rcases Finset.mem_union.1 hx with hx | hx
  · rw [D.level_on_core col (D.boundary_subset i hx), (col i).agrees hx, fillingLevel_on_core]
  · have hOut := D.not_core_of_interior hx
    rw [sixLevel, dif_neg hOut]
    let j := Classical.choose ((D.cover x).resolve_left hOut)
    change fillingLevel (col j).partner ((col j).colour x) = _
    have hj : x ∈ D.interior j := Classical.choose_spec ((D.cover x).resolve_left hOut)
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (D.interiors_disjoint hne) hj hx
    rw [hji]

theorem sixLevel_proper (hc : ProperColourOn G (D.core : Set V) c) :
    ProperColourOn G Set.univ (D.sixLevel col) := by
  have interiorEdge (i : Fin n) {x y : V} (hx : x ∈ D.interior i) (hxy : G.Adj x y) :
      D.sixLevel col x ≠ D.sixLevel col y := by
    have hxP := D.mem_piece_of_interior hx
    have hy : y ∈ D.piece i := by
      by_contra hnot
      exact D.separated i hx hnot hxy
    rw [D.level_on_piece col hxP, D.level_on_piece col hy]
    exact fun heq => (col i).proper hxP hy hxy (fillingLevel_injective _ heq)
  intro x y _ _ hxy
  rcases D.cover x with hx | ⟨i, hx⟩
  · rcases D.cover y with hy | ⟨j, hy⟩
    · rw [D.level_on_core col hx, D.level_on_core col hy]
      exact coreLevel_strictMono.injective.ne (hc hx hy hxy)
    · exact (interiorEdge j hy hxy.symm).symm
  · exact interiorEdge i hx hxy

end CoreWithFillings
end NearTriangulations
