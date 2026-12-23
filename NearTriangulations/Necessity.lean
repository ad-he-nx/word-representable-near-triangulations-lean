module

public import NearTriangulations.DiagonalSystem
public import NearTriangulations.OddWheel

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

/-- Proposition 3.1 in its orientation form. -/
theorem necessary_of_hasSemiTransitiveOrientation {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hfree : G.CliqueFree 5) (hor : HasSemiTransitiveOrientation G) :
    ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) := by
  obtain ⟨O, h⟩ := hor
  exact ⟨h.noInducedOddWheel, ⟨h.diagonalSystem hfree⟩⟩

end NearTriangulations
