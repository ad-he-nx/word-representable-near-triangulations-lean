module

public import NearTriangulations.FourCliqueOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Orientation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

/-- D1. A decoration would force the two other clique vertices to have the same kind. -/
theorem matched_edge_undecorated (h : O.IsSemiTransitive) {K : FourClique G}
    (order : OrderedFourClique O K) (x : K.val) : ¬Decorated G K x (order.mate x) := by
  let y := order.mate x
  have hxy : x ≠ y := (order.mate_ne x).symm
  obtain ⟨u, v, huv, hux, huy, hvx, hvy⟩ := order.exists_other_two hxy
  rintro ⟨z, _, hzx, hzy, hdecorates⟩
  have nonadjacent {w : K.val} (hwx : w ≠ x) (hwy : w ≠ y) : ¬G.Adj (w : V) z :=
    fun hwz => hdecorates w w.property (Subtype.val_injective.ne hwx)
      (Subtype.val_injective.ne hwy) hwz.symm
  have hsame_u := h.middle_iff_of_nonadjacent (K.adj_of_ne hux.symm) (K.adj_of_ne huy.symm)
    hzx.symm hzy.symm (nonadjacent hux huy)
  have hsame_v := h.middle_iff_of_nonadjacent (K.adj_of_ne hvx.symm) (K.adj_of_ne hvy.symm)
    hzx.symm hzy.symm (nonadjacent hvx hvy)
  exact ((order.mate_iff hxy huv hux huy hvx hvy).1 rfl) (hsame_u.trans hsame_v.symm)

variable [DecidableEq V]

private theorem exists_exclusive_vertex (K L : FourClique G) (hinter : (K.val ∩ L.val).card = 3) :
    ∃ u : K.val, (u : V) ∉ L.val ∧ ∀ x : K.val, x ≠ u → (x : V) ∈ L.val := by
  have hcard := Finset.card_sdiff_add_card_inter K.val L.val
  rw [hinter, K.property.card_eq] at hcard
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show (K.val \ L.val).card = 1 by omega)
  have humem : u ∈ K.val \ L.val := by simp [hu]
  obtain ⟨huK, huL⟩ := Finset.mem_sdiff.1 humem
  refine ⟨⟨u, huK⟩, huL, ?_⟩
  intro x hxu
  by_contra hxL
  have hmem := Finset.mem_sdiff.2 ⟨x.property, hxL⟩
  rw [hu, Finset.mem_singleton] at hmem
  exact hxu (Subtype.ext hmem)

private theorem nonadjacent_exclusive_vertices (hfree : G.CliqueFree 5) (K L : FourClique G)
    (hinter : (K.val ∩ L.val).card = 3) {u : K.val} {w : L.val}
    (hK : ∀ x : K.val, x ≠ u → (x : V) ∈ L.val)
    (hL : ∀ y : L.val, y ≠ w → (y : V) ∈ K.val) : ¬G.Adj (u : V) (w : V) := by
  intro huw
  have cross {a b : V} (ha : a ∈ K.val) (hb : b ∈ L.val) (hne : a ≠ b) : G.Adj a b := by
    by_cases hbK : b ∈ K.val
    · exact K.property.isClique ha hbK hne
    by_cases haL : a ∈ L.val
    · exact L.property.isClique haL hb hne
    have hau : a = (u : V) := by
      by_contra hnot
      exact haL (hK ⟨a, ha⟩ (fun h => hnot (congrArg Subtype.val h)))
    have hbw : b = (w : V) := by
      by_contra hnot
      exact hbK (hL ⟨b, hb⟩ (fun h => hnot (congrArg Subtype.val h)))
    simpa [hau, hbw] using huw
  apply hfree (K.val ∪ L.val)
  constructor
  · intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact K.property.isClique ha hb hne
    · exact cross ha hb hne
    · exact (cross hb ha hne.symm).symm
    · exact L.property.isClique ha hb hne
  · have hcard := Finset.card_union_add_card_inter K.val L.val
    rw [hinter, K.property.card_eq, L.property.card_eq] at hcard
    omega

/-- D2. The edge of the first matching contained in the common triangle is also in the second. -/
theorem matched_edges_agree (h : O.IsSemiTransitive) (hfree : G.CliqueFree 5)
    (K L : FourClique G) (hinter : (K.val ∩ L.val).card = 3)
    (orderK : OrderedFourClique O K) (orderL : OrderedFourClique O L) :
    ∃ (x : K.val) (y : L.val), (x : V) = (y : V) ∧ (orderK.mate x : V) = (orderL.mate y : V) := by
  obtain ⟨u, _, hK⟩ := exists_exclusive_vertex K L hinter
  obtain ⟨w, hwK, hL⟩ := exists_exclusive_vertex L K (by simpa [Finset.inter_comm] using hinter)
  have huw := nonadjacent_exclusive_vertices hfree K L hinter hK hL
  let z := orderK.mate u
  have hzu : z ≠ u := orderK.mate_ne u
  obtain ⟨x, _, _, hxu, hxz, _, _⟩ := orderK.exists_other_two hzu.symm
  let y := orderK.mate x
  have hxy : x ≠ y := (orderK.mate_ne x).symm
  have hyu : y ≠ u := by
    intro hyu
    have heq : orderK.mate (orderK.mate x) = z := congrArg orderK.mate hyu
    exact hxz ((orderK.mate_involutive x).symm.trans heq)
  have hyz : y ≠ z := orderK.mate_involutive.injective.ne hxu
  let toL (a : K.val) (ha : a ≠ u) : L.val := ⟨a, hK a ha⟩
  have toL_ne {a b : K.val} (ha : a ≠ u) (hb : b ≠ u) (hne : a ≠ b) :
      toL a ha ≠ toL b hb := by
    intro heq
    have hval := congrArg (fun v : L.val => (v : V)) heq
    exact hne (Subtype.ext hval)
  have w_ne_toL (a : K.val) (ha : a ≠ u) : w ≠ toL a ha := by
    intro heq
    have hval : (w : V) = (a : V) := congrArg Subtype.val heq
    exact hwK (hval.symm ▸ a.property)
  have hsame := h.middle_iff_of_nonadjacent (K.adj_of_ne hxu) (K.adj_of_ne hyu)
    (L.adj_of_ne (w_ne_toL x hxu).symm) (L.adj_of_ne (w_ne_toL y hyu).symm) huw
  have hdifferent := (orderK.mate_iff hxy hzu.symm hxu.symm hyu.symm hxz.symm hyz.symm).1 rfl
  have hmate : orderL.mate (toL x hxu) = toL y hyu :=
    (orderL.mate_iff (toL_ne hxu hyu hxy) (w_ne_toL z hzu) (w_ne_toL x hxu)
      (w_ne_toL y hyu) (toL_ne hzu hxu hxz.symm) (toL_ne hzu hyu hyz.symm)).2
      (fun hsameL => hdifferent (hsame.trans hsameL))
  exact ⟨x, toL x hxu, rfl, congrArg Subtype.val hmate.symm⟩

/-- The diagonal system extracted from a semi-transitive orientation of a K₅-free graph. -/
noncomputable def Orientation.IsSemiTransitive.diagonalSystem (h : O.IsSemiTransitive)
    (hfree : G.CliqueFree 5) : DiagonalSystem G :=
  let order := OrderedFourClique.ofAcyclic h.acyclic
  { mate := fun K => (order K).mate
    mate_involutive := fun K => (order K).mate_involutive
    mate_ne := fun K => (order K).mate_ne
    undecorated := fun K => matched_edge_undecorated h (order K)
    agrees := fun K L hinter => matched_edges_agree h hfree K L hinter (order K) (order L) }

end NearTriangulations
