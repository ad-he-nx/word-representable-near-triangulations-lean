module

public import NearTriangulations.StackedFilling
public import NearTriangulations.FourCliqueOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- All four-clique matches within the filling use the same colour pairing. -/
def MatchesColours (μ : DiagonalSystem G) (s : Finset V) (χ : V → Fin 4) (r : Fin 3) : Prop :=
  ∀ (K : FourClique G), K.val ⊆ s → ∀ x : K.val, ColourPaired r (χ x) (χ (μ.mate K x))

namespace StackedFilling

variable {μ : DiagonalSystem G} {s base : Finset V} {χ : V → Fin 4} {r : Fin 3}

private theorem matching_of_one_pair (K : FourClique G) (hχ : ProperColourOn G (K.val : Set V) χ)
    {x : K.val} (hp : ColourPaired r (χ x) (χ (μ.mate K x))) (y : K.val) :
    ColourPaired r (χ y) (χ (μ.mate K y)) := by
  have colourInj : Function.Injective (fun v : K.val => χ v) := fun v w heq =>
    Subtype.ext (colour_injOn_clique K.property.isClique hχ v.property w.property heq)
  by_cases hy : y = x
  · simpa only [hy] using hp
  by_cases hy' : y = μ.mate K x
  · rw [hy', μ.mate_involutive K x]
    exact colourPaired_symm _ _ _ hp
  have hmate : μ.mate K y ≠ x := by
    intro heq
    have heq' := congrArg (μ.mate K) heq
    rw [μ.mate_involutive K y] at heq'
    exact hy' heq'
  exact colourPaired_other_pair _ _ _ _ _ hp (colourInj.ne hy) (colourInj.ne hy')
    (colourInj.ne hmate) (colourInj.ne ((μ.mate_involutive K).injective.ne hy))
    (colourInj.ne (μ.mate_ne K y).symm)

theorem mate_of_colourPaired (K : FourClique G) (hχ : ProperColourOn G (K.val : Set V) χ)
    {x y : K.val} (hknown : ColourPaired r (χ x) (χ (μ.mate K x)))
    (hpair : ColourPaired r (χ x) (χ y)) : μ.mate K x = y :=
  Subtype.ext (colour_injOn_clique K.property.isClique hχ (μ.mate K x).property y.property
    (colourPaired_unique _ _ _ _ hknown hpair))

private theorem exists_pairing_on_clique (μ : DiagonalSystem G) (K : FourClique G)
    (hχ : ProperColourOn G (K.val : Set V) χ) :
    ∃ r : Fin 3, ∀ x : K.val, ColourPaired r (χ x) (χ (μ.mate K x)) := by
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < K.val.card by rw [K.property.card_eq]; decide)
  let x : K.val := ⟨v, hv⟩
  have hne := hχ x.property (μ.mate K x).property (K.adj_of_ne (μ.mate_ne K x).symm)
  obtain ⟨r, hr⟩ := exists_colourPaired (χ x) (χ (μ.mate K x)) hne
  exact ⟨r, matching_of_one_pair K hχ hr⟩

/-- D2 propagates the colour pairing along the insertion history. -/
theorem exists_uniform_pairing (h : StackedFilling G base s) (μ : DiagonalSystem G)
    (hχ : ProperColourOn G (s : Set V) χ) : ∃ r : Fin 3, MatchesColours μ s χ r := by
  induction h with
  | first hbase hfresh hattach =>
    let K₀ := insertedClique hbase hfresh hattach
    obtain ⟨r, hr⟩ := exists_pairing_on_clique μ K₀ hχ
    refine ⟨r, ?_⟩
    intro K hK
    have heq : K.val = K₀.val := Finset.eq_of_subset_of_card_le hK
      (by rw [K.property.card_eq, K₀.property.card_eq])
    rw [show K = K₀ from Subtype.ext heq]
    exact hr
  | @step earlier face u prev hface hsub hfresh hattach ih =>
    have hEarlier : earlier ⊆ insert u earlier := Finset.subset_insert _ _
    obtain ⟨r, hr⟩ := ih (hχ.mono hEarlier)
    let Knew := insertedClique hface (fun h => hfresh (hsub h))
      (fun {_} hx => (hattach (hsub hx)).2 hx)
    have hKnew : Knew.val ⊆ insert u earlier := Finset.insert_subset_insert u hsub
    obtain ⟨Kold, hKold, hcontains⟩ := prev.exists_fourClique_of_triangle hface hsub
    have hinter : Kold.val ∩ Knew.val = face := by
      ext v
      change v ∈ Kold.val ∩ insert u face ↔ v ∈ face
      rw [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hv, rfl | h⟩
        · exact (hfresh (hKold hv)).elim
        · exact h
      · intro hv
        exact ⟨hcontains hv, Or.inr hv⟩
    obtain ⟨x, y, hxy, hmates⟩ := μ.agrees Kold Knew (by rw [hinter, hface.card_eq])
    have hp : ColourPaired r (χ y) (χ (μ.mate Knew y)) := by
      rw [← hxy, ← hmates]
      exact hr Kold hKold x
    have hnew := matching_of_one_pair Knew (hχ.mono hKnew) hp
    refine ⟨r, ?_⟩
    intro K hK
    by_cases hu : u ∈ K.val
    · have hsubNew := clique_subset_inserted hattach K.property.isClique hK hu
      have heq : K.val = Knew.val := Finset.eq_of_subset_of_card_le hsubNew
        (by rw [K.property.card_eq, Knew.property.card_eq])
      rw [show K = Knew from Subtype.ext heq]
      exact hnew
    · apply hr K
      intro v hv
      exact (Finset.mem_insert.1 (hK hv)).resolve_left (fun heq => hu (heq ▸ hv))

end StackedFilling
end NearTriangulations
