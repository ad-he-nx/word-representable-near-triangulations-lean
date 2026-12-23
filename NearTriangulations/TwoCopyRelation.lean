module

public import NearTriangulations.OrientationChains

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace TwoCopyRelation

open Relation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

/-- Two layers with edges between them allowed only from the left layer to the right layer. -/
def layered (L R C : V → V → Prop) : Sum V V → Sum V V → Prop
  | .inl a, .inl b => L a b
  | .inr a, .inr b => R a b
  | .inl a, .inr b => C a b
  | .inr _, .inl _ => False

private def layeredReach (L R C : V → V → Prop) : Sum V V → Sum V V → Prop
  | .inl x, .inl y => TransGen L x y
  | .inr x, .inr y => TransGen R x y
  | .inl x, .inr y => ∃ u v, ReflTransGen L x u ∧ C u v ∧ ReflTransGen R v y
  | .inr _, .inl _ => False

private theorem layered_reaches {L R C : V → V → Prop} {a b : Sum V V}
    (h : TransGen (layered L R C) a b) : layeredReach L R C a b := by
  induction h with
  | @single b h =>
    cases a <;> cases b <;> simp only [layered, layeredReach] at h ⊢
    · exact .single h
    · exact ⟨_, _, .refl, h, .refl⟩
    · exact .single h
  | @tail b c _ h ih =>
    cases a <;> cases b <;> cases c <;> simp only [layered, layeredReach] at h ih ⊢
    · exact .tail ih h
    · exact ⟨_, _, ih.to_reflTransGen, h, .refl⟩
    · obtain ⟨u, v, hu, hC, hv⟩ := ih
      exact ⟨u, v, hu, hC, hv.tail h⟩
    · exact .tail ih h

theorem layered_acyclic {L R C : V → V → Prop} (hL : ∀ x, ¬TransGen L x x)
    (hR : ∀ x, ¬TransGen R x x) : ∀ x, ¬TransGen (layered L R C) x x := by
  intro x h
  cases x with
  | inl a => exact hL a (layered_reaches h)
  | inr a => exact hR a (layered_reaches h)

/-- A relation with one additional directed edge. -/
def addArc (r : V → V → Prop) (a b : V) (x y : V) : Prop :=
  r x y ∨ (x = a ∧ y = b)

theorem addArc_acyclic {r : V → V → Prop} {a b : V}
    (hr : ∀ x, ¬TransGen r x x) (hBack : ¬ReflTransGen r b a) :
    ∀ x, ¬TransGen (addArc r a b) x x := by
  have split {x y : V} (h : TransGen (addArc r a b) x y) :
      TransGen r x y ∨ (ReflTransGen r x a ∧ ReflTransGen r b y) := by
    induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl (.single h)
      · exact Or.inr ⟨.refl, .refl⟩
    | tail _ h ih =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact ih.imp (fun old => old.tail h) (fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.tail h⟩)
      · rcases ih with old | ⟨h₁, h₂⟩
        · exact Or.inr ⟨old.to_reflTransGen, .refl⟩
        · exact (hBack h₂).elim
  intro x h
  rcases split h with h | ⟨h₁, h₂⟩
  · exact hr x h
  · exact hBack (h₂.trans h₁)

def cross (O : Orientation G) (a b : V) : Prop :=
  a = b ∨ O.arc b a

def relation (O : Orientation G) : Sum V V → Sum V V → Prop :=
  layered O.arc O.arc (cross O)

/-- Every edge in the original orientation forces four letters to alternate in
any linear extension of the two-copy relation. -/
theorem edge_constraints {x y : V} (h : O.arc x y) :
    relation O (.inl x) (.inl y) ∧ relation O (.inl y) (.inr x) ∧
      relation O (.inr x) (.inr y) := ⟨h, Or.inr h, h⟩

/-- For a comparable nonedge, the right copy of the earlier vertex may be
ordered before the left copy of the later vertex. -/
theorem not_reaches_cross_of_nonadj (hO : O.IsSemiTransitive) {x y : V}
    (hxy : TransGen O.arc x y) (hNonedge : ¬G.Adj x y) :
    ¬ReflTransGen (relation O) (.inl y) (.inr x) := by
  intro h
  have h' : TransGen (relation O) (.inl y) (.inr x) :=
    (reflTransGen_iff_eq_or_transGen.1 h).resolve_left (by simp)
  obtain ⟨a, b, hya, hCross, hbx⟩ := layered_reaches h'
  rcases hCross with rfl | hba
  · exact hO.1 _ ((TransGen.trans_right hbx hxy).trans_left hya)
  · exact hNonedge (hO.adj_of_reaches_between_shortcut hba hbx hxy hya)

end TwoCopyRelation
end NearTriangulations
