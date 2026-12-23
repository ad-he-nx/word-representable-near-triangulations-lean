module

public import NearTriangulations.Orientation
public import Mathlib.Data.Fintype.Sort

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Orientation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

theorem FourClique.adj_of_ne (K : FourClique G) {x y : K.val} (hne : x ≠ y) :
    G.Adj x y :=
  K.property.isClique x.property y.property (fun h => hne (Subtype.ext h))

@[implicit_reducible]
private noncomputable def cliqueOrder (h : O.IsAcyclic) (K : FourClique G) :
    LinearOrder K.val := by
  classical
  exact {
    le := fun x y => x = y ∨ O.arc x y
    lt := fun x y => O.arc x y
    le_refl := fun _ => Or.inl rfl
    le_trans := by
      rintro x y z (rfl | hxy) (rfl | hyz)
      · exact Or.inl rfl
      · exact Or.inr hyz
      · exact Or.inr hxy
      · have hreach := Relation.TransGen.tail (.single hxy) hyz
        exact Or.inr (h.arc_of_reaches hreach
          (K.property.isClique x.property z.property (h.ne_of_reaches hreach)))
    le_antisymm := by
      rintro x y (hxy | hxy) (hyx | hyx)
      · exact hxy
      · exact hxy
      · exact hyx.symm
      · exact (O.asymmetric _ _ hxy hyx).elim
    lt_iff_le_not_ge := by
      intro x y
      constructor
      · refine fun hxy => ⟨Or.inr hxy, ?_⟩
        rintro (hyx | hyx)
        · exact (adj_of_arc hxy).ne (congrArg Subtype.val hyx.symm)
        · exact O.asymmetric _ _ hxy hyx
      · rintro ⟨hxy | hxy, hnot⟩
        · exact (hnot (Or.inl hxy.symm)).elim
        · exact hxy
    le_total := by
      intro x y
      by_cases hxy : x = y
      · exact Or.inl (Or.inl hxy)
      · rcases (O.adj_iff x y).1 (K.adj_of_ne hxy) with hxy | hyx
        · exact Or.inl (Or.inr hxy)
        · exact Or.inr (Or.inr hyx)
    toDecidableLE := fun _ _ => Classical.propDecidable _ }

/-- Number the four vertices in their orientation order. -/
structure OrderedFourClique (O : Orientation G) (K : FourClique G) where
  rank : K.val ≃ Fin 4
  arc_iff (x y : K.val) : O.arc x y ↔ rank x < rank y

noncomputable def OrderedFourClique.ofAcyclic (h : O.IsAcyclic) (K : FourClique G) :
    OrderedFourClique O K := by
  letI : LinearOrder K.val := cliqueOrder h K
  let e := (Fintype.orderIsoFinOfCardEq K.val
    ((Fintype.card_coe K.val).trans K.property.card_eq)).symm
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt.symm⟩

namespace OrderedFourClique

variable {K : FourClique G} (order : OrderedFourClique O K)

/-- Opposite ranks in cyclic order, so the two pairs are 0–2 and 1–3. -/
def mate (x : K.val) : K.val := order.rank.symm (order.rank x + 2)

private theorem fin_mate_involutive : ∀ x : Fin 4, x + 2 + 2 = x := by decide

private theorem fin_mate_ne : ∀ x : Fin 4, x + 2 ≠ x := by decide

theorem mate_involutive : Function.Involutive order.mate := by
  intro x
  apply order.rank.injective
  simpa only [mate, Equiv.apply_symm_apply] using fin_mate_involutive (order.rank x)

theorem mate_ne (x : K.val) : order.mate x ≠ x := by
  intro h
  apply fin_mate_ne (order.rank x)
  simpa only [mate, Equiv.apply_symm_apply] using congrArg order.rank h

private theorem fin_other_two : ∀ (x y : Fin 4), x ≠ y →
    ∃ u v : Fin 4, u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by decide

include order in
theorem exists_other_two {x y : K.val} (hxy : x ≠ y) :
    ∃ u v : K.val, u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  obtain ⟨u, v, huv, hux, huy, hvx, hvy⟩ :=
    fin_other_two (order.rank x) (order.rank y) (order.rank.injective.ne hxy)
  refine ⟨order.rank.symm u, order.rank.symm v, order.rank.symm.injective.ne huv, ?_, ?_, ?_, ?_⟩
  · simpa using order.rank.symm.injective.ne hux
  · simpa using order.rank.symm.injective.ne huy
  · simpa using order.rank.symm.injective.ne hvx
  · simpa using order.rank.symm.injective.ne hvy

private theorem fin_mate_characterization : ∀ (x y u v : Fin 4),
    x ≠ y → u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    (x + 2 = y ↔ ¬((x < u ∧ u < y ∨ y < u ∧ u < x) ↔
      (x < v ∧ v < y ∨ y < v ∧ v < x))) := by decide

/-- The rank-pairing criterion. The other two vertices have different kinds on a matched edge. -/
theorem mate_iff {x y u v : K.val} (hxy : x ≠ y) (huv : u ≠ v)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    order.mate x = y ↔ ¬(O.Middle x y u ↔ O.Middle x y v) := by
  have hfin := fin_mate_characterization (order.rank x) (order.rank y) (order.rank u)
    (order.rank v) (order.rank.injective.ne hxy) (order.rank.injective.ne huv)
    (order.rank.injective.ne hux) (order.rank.injective.ne huy)
    (order.rank.injective.ne hvx) (order.rank.injective.ne hvy)
  rw [mate, Equiv.symm_apply_eq]
  simpa only [Orientation.Middle, order.arc_iff] using hfin

end OrderedFourClique
end NearTriangulations
