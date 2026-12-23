module

public import NearTriangulations.OrientationToWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

/-- Halldórsson, Kitaev and Pyatkin's characterization of word-representable graphs. -/
theorem wordRepresentable_iff_hasSemiTransitiveOrientation
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} :
    WordRepresentable G ↔ HasSemiTransitiveOrientation G :=
  ⟨hasSemiTransitiveOrientation_of_wordRepresentable, wordRepresentable_of_hasSemiTransitiveOrientation⟩

end NearTriangulations
