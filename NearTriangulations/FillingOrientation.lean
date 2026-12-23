module

public import NearTriangulations.FillingPairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace StackedFilling

open Orientation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable {base s : Finset V} {μ : DiagonalSystem G} {χ : V → Fin 4} {r : Fin 3}

/-- A paired base edge has no common neighbour outside the filling. -/
theorem no_outside_common_neighbour (h : StackedFilling G base s)
    (hχ : ProperColourOn G (s : Set V) χ) (hm : MatchesColours μ s χ r)
    (separated : ∀ ⦃x z⦄, x ∈ s → x ∉ base → z ∉ s → ¬G.Adj x z)
    (noCompleteBase : ∀ ⦃z⦄, z ∉ s → ¬∀ ⦃x⦄, x ∈ base → G.Adj z x)
    {a b z : V} (ha : a ∈ base) (hb : b ∈ base) (hab : a ≠ b)
    (hpair : ColourPaired r (χ a) (χ b)) (hz : z ∉ s)
    (hza : G.Adj z a) (hzb : G.Adj z b) : False := by
  obtain ⟨K, hK, hbaseK⟩ := h.exists_fourClique_of_triangle h.base_clique h.base_subset
  let aK : K.val := ⟨a, hbaseK ha⟩
  let bK : K.val := ⟨b, hbaseK hb⟩
  have hmate : μ.mate K aK = bK := mate_of_colourPaired K (hχ.mono hK) (hm K hK aK) hpair
  have hundec := μ.undecorated K aK
  rw [hmate] at hundec
  apply hundec
  refine ⟨z, fun hzK => hz (hK hzK), hza, hzb, ?_⟩
  intro x hxK hxa hxb hzx
  change x ≠ a at hxa
  change x ≠ b at hxb
  by_cases hx : x ∈ base
  · have hsub : ({a, b, x} : Finset V) ⊆ base := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hx
    have hcard : ({a, b, x} : Finset V).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hxa.symm, hxb.symm]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h.base_clique.card_eq, hcard])
    apply noCompleteBase hz
    intro v hv
    rw [← heq] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hza
    · exact hzb
    · exact hzx
  · exact separated (hK hxK) hx hz hzx.symm

private theorem step_compatible {t : Finset V} {u : V} (htri : G.IsNClique 3 t)
    (hsub : t ⊆ s) (hfresh : u ∉ s) (hattach : ∀ ⦃x⦄, x ∈ s → (G.Adj u x ↔ x ∈ t))
    (hχ : ProperColourOn G (↑(insert u s) : Set V) χ)
    (hm : MatchesColours μ (insert u s) χ r)
    {level : V → Fin 6} {proper : ProperColourOn G Set.univ level}
    (hlev : ∀ ⦃x⦄, x ∈ insert u s → level x = fillingLevel r (χ x)) :
    (ofLevels G level proper).CompatibleAcross (s : Set V) (↑(insert u t) : Set V) := by
  intro a b z w ha hb hab hzS hzK hwK hwS haz hbz haw hbw
  have hwu : w = u := (Finset.mem_insert.1 hwK).resolve_right (fun h => hwS (hsub h))
  subst w
  let K := insertedClique htri (fun h => hfresh (hsub h)) (fun {_} hx => (hattach (hsub hx)).2 hx)
  have hK : K.val ⊆ insert u s := Finset.insert_subset_insert u hsub
  have haS := Finset.subset_insert u s ha.1
  have hbS := Finset.subset_insert u s hb.1
  have hzS' := Finset.subset_insert u s hzS
  have huS : u ∈ insert u s := Finset.mem_insert_self _ _
  have middle_z := ofLevels.middle_iff (proper := proper) haz hbz
  have middle_u := ofLevels.middle_iff (proper := proper) haw hbw
  rw [middle_z, middle_u, hlev haS, hlev hbS, hlev hzS', hlev huS]
  by_cases hSame : χ z = χ u
  · rw [hSame]
  by_contra hdiff
  have hza := hχ hzS' haS haz.symm
  have hzb := hχ hzS' hbS hbz.symm
  have hpair := colourPaired_of_different_kinds r (χ a) (χ b) (χ z) (χ u)
    (hχ haS hbS hab) hza hzb (hχ huS haS haw.symm) (hχ huS hbS hbw.symm) hSame hdiff
  let aK : K.val := ⟨a, ha.2⟩
  let bK : K.val := ⟨b, hb.2⟩
  have hmate : μ.mate K aK = bK := mate_of_colourPaired K (hχ.mono hK) (hm K hK aK) hpair
  obtain ⟨v, hv, hvz⟩ := colour_surjective_on_fourClique K (hχ.mono hK) (χ z)
  have hva : v ≠ a := fun e => hza (hvz.symm.trans (congrArg χ e))
  have hvb : v ≠ b := fun e => hzb (hvz.symm.trans (congrArg χ e))
  have hvu : v ≠ u := fun e => hSame (hvz.symm.trans (congrArg χ e))
  have hquad : ({a, b, u, v} : Finset V) ⊆ K.val := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact Finset.mem_insert_self _ _
    · exact hv
  have hquadCard : ({a, b, u, v} : Finset V).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab.ne, haw.ne, hbw.ne, hva.symm, hvb.symm, hvu.symm]
  have heq := Finset.eq_of_subset_of_card_le hquad (by rw [K.property.card_eq, hquadCard])
  have hundec := μ.undecorated K aK
  rw [hmate] at hundec
  apply hundec
  refine ⟨z, hzK, haz.symm, hbz.symm, ?_⟩
  intro x hx hxa hxb hzx
  change x ≠ a at hxa
  change x ≠ b at hxb
  rw [← heq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hxa rfl
  · exact hxb rfl
  · exact hzK (Finset.mem_insert.2 (Or.inr ((hattach hzS).1 hzx.symm)))
  · exact hχ hzS' (hK hv) hzx hvz.symm

/-- The filling orientation is shortcut-closed. Insertions use clique gluing, with D1
ensuring that the new vertex and every earlier common neighbour have compatible kinds. -/
theorem shortcutClosedOn (h : StackedFilling G base s)
    (hχ : ProperColourOn G (s : Set V) χ) (hm : MatchesColours μ s χ r)
    {level : V → Fin 6} {proper : ProperColourOn G Set.univ level}
    (hlev : ∀ ⦃x⦄, x ∈ s → level x = fillingLevel r (χ x)) :
    (ofLevels G level proper).ShortcutClosedOn (s : Set V) := by
  have hacyc := ofLevels.acyclic (G := G) level proper
  induction h with
  | first hbase hfresh hattach =>
    exact hacyc.shortcutClosedOn_clique (insertedClique hbase hfresh hattach).property.isClique
  | @step earlier t u prev htri hsub hfresh hattach ih =>
    have hEarlier := Finset.subset_insert u earlier
    have hprev := ih (hχ.mono hEarlier) (fun K hK => hm K (hK.trans hEarlier))
      (fun {_} hx => hlev (hEarlier hx))
    have hclique : G.IsClique (↑(insert u t) : Set V) :=
      (insertedClique htri (fun h => hfresh (hsub h)) (fun {_} hx => (hattach (hsub hx)).2 hx)).property.isClique
    have hsep : CliqueSeparator G (earlier : Set V) (↑(insert u t) : Set V) := by
      constructor
      · intro x hx y hy hne
        exact hclique hx.2 hy.2 hne
      · intro x y hx hxt hy hys hxy
        have hyu := (Finset.mem_insert.1 hy).resolve_right (fun hy' => hys (hsub hy'))
        subst y
        exact hxt (Finset.mem_insert.2 (Or.inr ((hattach hx).1 hxy.symm)))
    have hset : (earlier : Set V) ∪ (↑(insert u t) : Set V) = (↑(insert u earlier) : Set V) := by
      ext x
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert]
      constructor
      · rintro (hx | hx | hx)
        · exact Or.inr hx
        · exact Or.inl hx
        · exact Or.inr (hsub hx)
      · rintro (hx | hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl hx
    rw [← hset]
    exact hacyc.shortcutClosedOn_union hsep hprev (hacyc.shortcutClosedOn_clique hclique)
      (step_compatible htri hsub hfresh hattach hχ hm hlev)

end StackedFilling
end NearTriangulations
