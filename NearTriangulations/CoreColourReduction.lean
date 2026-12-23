module

public import NearTriangulations.PlaneSeparators
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem hasInducedOddWheel_of_induce {s : Set V} (h : HasInducedOddWheel (G.induce s)) :
    HasInducedOddWheel G := by
  obtain ⟨k, hk, hub, rim, hHub, hRim⟩ := h
  refine ⟨k, hk, hub, rim.trans (Function.Embedding.subtype _), ?_, hRim⟩
  intro i
  exact ⟨Subtype.val_injective.ne (hHub i).1, (hHub i).2⟩

theorem cliqueFree_induce {s : Set V} {n : ℕ} (h : G.CliqueFree n) :
    (G.induce s).CliqueFree n := by
  rw [SimpleGraph.cliqueFree_induce_iff]
  exact fun t _ ht => h t ht

/-- No proper split into two induced subgraphs joined at at most one vertex. -/
def NoSmallSeparator (G : SimpleGraph V) : Prop :=
  ∀ ⦃s t : Set V⦄, s ∪ t = univ → (s ∩ t).Subsingleton →
    (∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬G.Adj x y) → s = univ ∨ t = univ

theorem NoSmallSeparator.preconnected (h : NoSmallSeparator G) : G.Preconnected := by
  intro a b
  let s : Set V := {x | G.Reachable a x}
  have ha : a ∈ s := SimpleGraph.Reachable.rfl
  have hSplit := h (s := s) (t := sᶜ) (union_compl_self s) (by simp)
    (fun _ _ hx _ hy _ hxy => hy (hx.trans hxy.reachable))
  rcases hSplit with hs | ht
  · exact show b ∈ s by rw [hs]; exact mem_univ _
  · exact False.elim ((show a ∈ sᶜ by rw [ht]; exact mem_univ _) ha)

theorem NoSmallSeparator.preconnected_delete (h : NoSmallSeparator G) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Preconnected := by
  let k : Set V := {v}
  let H := G.induce kᶜ
  intro a b
  by_contra hNot
  let r : Set V := {x | ∃ hx : x ∈ kᶜ, H.Reachable a ⟨x, hx⟩}
  let s := k ∪ r
  let t := k ∪ rᶜ
  have ha : (a : V) ∈ r := ⟨a.property, SimpleGraph.Reachable.rfl⟩
  have hb : (b : V) ∉ r := fun ⟨_, hR⟩ => hNot hR
  have hu : s ∪ t = univ := by
    ext x
    change (x ∈ k ∨ x ∈ r) ∨ (x ∈ k ∨ x ∉ r) ↔ True
    tauto
  have hi : (s ∩ t).Subsingleton := by
    apply (subsingleton_singleton (a := v)).anti
    intro x hx
    change (x ∈ k ∨ x ∈ r) ∧ (x ∈ k ∨ x ∉ r) at hx
    tauto
  have hSep : ∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬G.Adj x y := by
    intro x y hx hxt _ hys hxy
    have hxr : x ∈ r := hx.resolve_left (fun hK => hxt (Or.inl hK))
    have hyK : y ∈ kᶜ := fun hK => hys (Or.inl hK)
    obtain ⟨hxK, hRx⟩ := hxr
    have hAdj : H.Adj ⟨x, hxK⟩ ⟨y, hyK⟩ := hxy
    exact hys (Or.inr ⟨hyK, hRx.trans hAdj.reachable⟩)
  rcases h hu hi hSep with hs | ht
  · have hbs : (b : V) ∈ s := by rw [hs]; exact mem_univ _
    exact hbs.elim b.property hb
  · have hat : (a : V) ∈ t := by rw [ht]; exact mem_univ _
    exact hat.elim a.property (fun h => h ha)

private theorem boundary_subsingleton {s t : Set V} (hu : s ∪ t = univ)
    (hi : (s ∩ t).Subsingleton)
    (hs : ∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬G.Adj x y) :
    {x ∈ s | ∃ y ∉ s, G.Adj x y}.Subsingleton := by
  have overlap : {x ∈ s | ∃ y ∉ s, G.Adj x y} ⊆ s ∩ t := by
    rintro x ⟨hx, y, hy, hxy⟩
    have hyT : y ∈ t := ((show y ∈ s ∪ t by rw [hu]; exact mem_univ _)).resolve_left hy
    exact ⟨hx, by_contra fun hxT => hs hx hxT hyT hy hxy⟩
  exact fun _ hx _ hy => hi (overlap hx) (overlap hy)

theorem colour_glue_of_subsingleton {s t : Set V} {c d : V → Fin 3}
    (hc : ProperColourOn G s c) (hd : ProperColourOn G t d)
    (hu : s ∪ t = univ) (hi : (s ∩ t).Subsingleton)
    (hsep : ∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬G.Adj x y) :
    ∃ f : V → Fin 3, ProperColourOn G univ f := by
  classical
  have align : ∃ e : Equiv.Perm (Fin 3), ∀ x ∈ s ∩ t, e (d x) = c x := by
    rcases (s ∩ t).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact ⟨Equiv.refl _, fun x hx => (show x ∈ (∅ : Set V) from h ▸ hx).elim⟩
    · refine ⟨Equiv.swap (d z) (c z), ?_⟩
      intro x hx
      rw [hi hx hz]
      exact Equiv.swap_apply_left _ _
  obtain ⟨e, he⟩ := align
  let f := fun x => if x ∈ s then c x else e (d x)
  have hcs {x : V} (hx : x ∈ s) : f x = c x := if_pos hx
  have hdt {x : V} (hx : x ∈ t) : f x = e (d x) := by
    by_cases hs : x ∈ s
    · exact (hcs hs).trans (he x ⟨hs, hx⟩).symm
    · exact if_neg hs
  have covers (x : V) : x ∈ s ∨ x ∈ t := by
    change x ∈ s ∪ t
    rw [hu]
    exact mem_univ _
  refine ⟨f, ?_⟩
  intro x y _ _ hxy
  rcases covers x with hx | hx <;> rcases covers y with hy | hy
  · simpa only [hcs hx, hcs hy] using hc hx hy hxy
  · by_cases hx' : x ∈ t
    · simpa only [hdt hx', hdt hy, ne_eq, e.injective.eq_iff] using hd hx' hy hxy
    by_cases hy' : y ∈ s
    · simpa only [hcs hx, hcs hy'] using hc hx hy' hxy
    exact (hsep hx hx' hy hy' hxy).elim
  · by_cases hy' : y ∈ t
    · simpa only [hdt hx, hdt hy', ne_eq, e.injective.eq_iff] using hd hx hy' hxy
    by_cases hx' : x ∈ s
    · simpa only [hcs hx', hcs hy] using hc hx' hy hxy
    exact (hsep hy hy' hx hx' hxy.symm).elim
  · simpa only [hdt hx, hdt hy, ne_eq, e.injective.eq_iff] using hd hx hy hxy

theorem properColourOn_of_induced {C : Type*} [Inhabited C] {s : Set V}
    {c : s → C} (hc : ProperColourOn (G.induce s) univ c) :
    ∃ f : V → C, ProperColourOn G s f := by
  classical
  let f (x : V) := if h : x ∈ s then c ⟨x, h⟩ else default
  refine ⟨f, ?_⟩
  intro x y hx hy hxy
  simpa only [f, dif_pos hx, dif_pos hy] using
    hc (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (mem_univ _) (mem_univ _) hxy

/-- The remaining colouring claim can be restricted to graphs with no proper split
at a cut vertex or between connected components. -/
def CoreColouringWithoutSeparators : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), NoSmallSeparator H →
    IsNearTriangulation H → H.CliqueFree 4 → ¬HasInducedOddWheel H →
    ∃ c : W → Fin 3, ProperColourOn H univ c

/-- The colouring claim for 2-connected near-triangulations in Lemma 2.5. -/
def TwoConnectedCoreColouring : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), 3 ≤ Nat.card W → H.Preconnected →
    (∀ v : W, (H.induce ({v}ᶜ : Set W)).Preconnected) →
    IsNearTriangulation H → H.CliqueFree 4 → ¬HasInducedOddWheel H →
    ∃ c : W → Fin 3, ProperColourOn H univ c

theorem coreColouringWithoutSeparators_of_twoConnected (h : TwoConnectedCoreColouring.{u}) :
    CoreColouringWithoutSeparators.{u} := by
  intro W _ H hSep hNear hFree hOdd
  by_cases hCard : 3 ≤ Nat.card W
  · exact h W H hCard hSep.preconnected hSep.preconnected_delete hNear hFree hOdd
  letI : Fintype W := Fintype.ofFinite W
  have hLe : Fintype.card W ≤ 3 := by rw [← Nat.card_eq_fintype_card]; omega
  let e := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hLe)
  exact ⟨e, fun _ _ _ _ hxy => e.injective.ne hxy.ne⟩

theorem core_three_colourable_of_noSmallSeparator_case (hColour : CoreColouringWithoutSeparators.{u})
    [Finite V] (hD : IsNearTriangulation G) (hFree : G.CliqueFree 4) (hOdd : ¬HasInducedOddWheel G) :
    ∃ c : V → Fin 3, ProperColourOn G univ c := by
  classical
  have main (n : ℕ) : ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      Nat.card W = n → IsNearTriangulation H → H.CliqueFree 4 → ¬HasInducedOddWheel H →
      ∃ c : W → Fin 3, ProperColourOn H univ c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H hn hNear hFree hOdd
      by_cases hCase : NoSmallSeparator H
      · exact hColour W H hCase hNear hFree hOdd
      obtain ⟨s, t, hu, hi, hs, hsProper, htProper⟩ :
          ∃ s t : Set W, s ∪ t = univ ∧ (s ∩ t).Subsingleton ∧
            (∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬H.Adj x y) ∧ s ≠ univ ∧ t ≠ univ := by
        simpa only [NoSmallSeparator, not_forall, Classical.not_imp, not_or, exists_prop] using hCase
      obtain ⟨D, hD⟩ := hNear
      have restrict (s : Set W) (hProper : s ≠ univ)
          (hBoundary : {x ∈ s | ∃ y ∉ s, H.Adj x y}.Subsingleton) :
          ∃ c : W → Fin 3, ProperColourOn H s c := by
        have hLt : Nat.card s < n := by
          rw [← hn, Nat.card_coe_set_eq]
          exact Set.ncard_lt_card hProper
        have hNear' : IsNearTriangulation (H.induce s) :=
          ⟨D.induce s, D.isNearTriangulation_induce_of_subsingleton_boundary hD s hBoundary⟩
        obtain ⟨c, hc⟩ := ih (Nat.card s) hLt s (H.induce s) rfl hNear'
          (cliqueFree_induce hFree) (fun h => hOdd (hasInducedOddWheel_of_induce h))
        exact properColourOn_of_induced hc
      obtain ⟨c, hc⟩ := restrict s hsProper (boundary_subsingleton hu hi hs)
      obtain ⟨d, hd⟩ := restrict t htProper
        (boundary_subsingleton (union_comm s t ▸ hu) (inter_comm s t ▸ hi)
          (fun _ _ hx hxt hy hys h => hs hy hys hx hxt h.symm))
      exact colour_glue_of_subsingleton hc hd hu hi hs
  exact main (Nat.card V) V G rfl hD hFree hOdd

/-- The orientation characterization reduced to the three-colouring claim for
four-clique-free near-triangulations without small separators. -/
theorem orientation_characterization_of_core_colouring
    (hColour : CoreColouringWithoutSeparators.{u})
    [Finite V] [DecidableEq V] (hNear : IsNearTriangulation G) :
    HasSemiTransitiveOrientation G ↔ ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) := by
  obtain ⟨D, hD⟩ := hNear
  refine ⟨necessary_of_planeDrawing D, ?_⟩
  rintro ⟨hOdd, ⟨μ⟩⟩
  letI : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := core_three_colourable_of_noSmallSeparator_case hColour
    ⟨D.coreDrawing, D.core_isNearTriangulation hD⟩ D.core_cliqueFree_four
    (fun h => hOdd (hasInducedOddWheel_of_induce h))
  obtain ⟨f, hf⟩ := properColourOn_of_induced hc
  exact (D.coreWithFillings μ hD).hasSemiTransitiveOrientation hf μ

theorem orientation_characterization_of_twoConnected_core_colouring
    (hColour : TwoConnectedCoreColouring.{u})
    [Finite V] [DecidableEq V] (hNear : IsNearTriangulation G) :
    HasSemiTransitiveOrientation G ↔ ¬HasInducedOddWheel G ∧ Nonempty (DiagonalSystem G) :=
  orientation_characterization_of_core_colouring (coreColouringWithoutSeparators_of_twoConnected hColour) hNear

end NearTriangulations
