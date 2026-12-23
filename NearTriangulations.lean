module

public import NearTriangulations.CoreColouring
public import NearTriangulations.WordOrientation

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

universe u

/-- Statement of Theorem 1.5 of Henriksson's preprint. -/
def Theorem1_5 : Prop :=
  ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
    IsNearTriangulation G →
    (WordRepresentable G ↔ ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G))

/-- Theorem 1.5, given the remaining planar three-colouring lemma. -/
theorem theorem1_5_of_twoConnected_core_colouring
    (hColour : TwoConnectedCoreColouring.{u}) : Theorem1_5.{u} := by
  intro V _ _ G hNear
  exact wordRepresentable_iff_hasSemiTransitiveOrientation.trans
    (orientation_characterization_of_twoConnected_core_colouring hColour hNear)

/-- Theorem 1.5 of Henriksson's preprint. -/
theorem theorem1_5 : Theorem1_5.{u} :=
  theorem1_5_of_twoConnected_core_colouring twoConnectedCoreColouring

/-- The necessity direction of Theorem 1.5 for word-representable near-triangulations. -/
theorem wordRepresentable_necessity_of_nearTriangulation
    {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (hNear : IsNearTriangulation G) (hWord : WordRepresentable G) :
    ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) := by
  obtain ⟨D, _⟩ := hNear
  exact necessary_of_planeDrawing D (hasSemiTransitiveOrientation_of_wordRepresentable hWord)

end NearTriangulations
