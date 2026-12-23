module

public import NearTriangulations.Levels

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The graph of a nonempty stack. At insertion a new vertex has exactly the three earlier
neighbours of its attachment triangle. A planar face-insertion history gives these data. -/
inductive StackedFilling (G : SimpleGraph V) (base : Finset V) : Finset V → Prop
  | first {u : V} (baseClique : G.IsNClique 3 base) (fresh : u ∉ base)
      (attached : ∀ ⦃x⦄, x ∈ base → G.Adj u x) : StackedFilling G base (insert u base)
  | step {s t : Finset V} {u : V} (prev : StackedFilling G base s)
      (triangle : G.IsNClique 3 t) (inside : t ⊆ s) (fresh : u ∉ s)
      (attached : ∀ ⦃x⦄, x ∈ s → (G.Adj u x ↔ x ∈ t)) :
      StackedFilling G base (insert u s)

namespace StackedFilling

variable {base s t : Finset V}

theorem base_subset (h : StackedFilling G base s) : base ⊆ s := by
  induction h with
  | first => exact Finset.subset_insert _ _
  | step _ _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem base_clique (h : StackedFilling G base s) : G.IsNClique 3 base := by
  induction h with
  | first h => exact h
  | step _ _ _ _ _ ih => exact ih

/-- A stack can be inserted into an existing stack along its base triangle. -/
theorem append {child filled : Finset V} (h : StackedFilling G base s)
    (f : StackedFilling G child filled) (hsub : child ⊆ s)
    (hoverlap : ∀ ⦃x⦄, x ∈ filled → x ∈ s → x ∈ child)
    (hsep : ∀ ⦃x y⦄, x ∈ filled → x ∉ child → y ∈ s → y ∉ child → ¬G.Adj x y) :
    StackedFilling G base (s ∪ filled) := by
  induction f with
  | @first u hclique hnew hAdj =>
    rw [Finset.union_insert, Finset.union_eq_left.2 hsub]
    have hu : u ∈ insert u child := Finset.mem_insert_self _ _
    apply h.step hclique hsub (fun hus => hnew (hoverlap hu hus))
    intro y hys
    exact ⟨fun hadj => by_contra (fun hn => hsep hu hnew hys hn hadj), fun hy => hAdj hy⟩
  | @step previous face u _ hclique hface hfresh hAdj ih =>
    rw [Finset.union_insert]
    have hu : u ∈ insert u previous := Finset.mem_insert_self _ _
    have hun : u ∉ child := fun hc => hfresh (StackedFilling.base_subset ‹StackedFilling G child previous› hc)
    have hs : StackedFilling G base (s ∪ previous) :=
      ih (fun _ hx => hoverlap (Finset.mem_insert_of_mem hx))
        (fun _ _ hx => hsep (Finset.mem_insert_of_mem hx))
    apply hs.step hclique (fun _ hx => Finset.mem_union_right _ (hface hx))
    · intro h
      rcases Finset.mem_union.1 h with hs' | hp
      · exact hun (hoverlap hu hs')
      · exact hfresh hp
    · intro y hy
      by_cases hyp : y ∈ previous
      · exact hAdj hyp
      · have hys := (Finset.mem_union.1 hy).resolve_right hyp
        have hyc : y ∉ child := fun hyc =>
          hyp (StackedFilling.base_subset ‹StackedFilling G child previous› hyc)
        exact ⟨fun hadj => (hsep hu hun hys hyc hadj).elim, fun hyf => (hyp (hface hyf)).elim⟩

def insertedClique {u : V} (triangle : G.IsNClique 3 t) (fresh : u ∉ t)
    (attached : ∀ ⦃x⦄, x ∈ t → G.Adj u x) : FourClique G := by
  refine ⟨insert u t, ?_, by rw [Finset.card_insert_of_notMem fresh, triangle.card_eq]⟩
  intro a ha b hb hne
  simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hne rfl).elim
  · exact attached hb
  · exact (attached ha).symm
  · exact triangle.isClique ha hb hne

theorem clique_subset_inserted {u : V} {q : Finset V}
    (attached : ∀ ⦃x⦄, x ∈ s → (G.Adj u x ↔ x ∈ t))
    (hclique : G.IsClique (q : Set V)) (hq : q ⊆ insert u s) (huq : u ∈ q) :
    q ⊆ insert u t := by
  intro x hx
  by_cases hxu : x = u
  · exact Finset.mem_insert.2 (Or.inl hxu)
  · have hxs := (Finset.mem_insert.1 (hq hx)).resolve_left hxu
    exact Finset.mem_insert.2 (Or.inr ((attached hxs).1 (hclique huq hx (fun e => hxu e.symm))))

/-- Every triangle of a nonempty stack lies in a four-clique of the stack. -/
theorem exists_fourClique_of_triangle (h : StackedFilling G base s)
    {q : Finset V} (htriangle : G.IsNClique 3 q) (hq : q ⊆ s) :
    ∃ K : FourClique G, K.val ⊆ s ∧ q ⊆ K.val := by
  induction h with
  | first hbase hfresh hattach => exact ⟨insertedClique hbase hfresh hattach, fun _ hx => hx, hq⟩
  | @step earlier face u _ hface hsub hfresh hattach ih =>
    by_cases hu : u ∈ q
    · let K := insertedClique hface (fun h => hfresh (hsub h))
        (fun {_} hx => (hattach (hsub hx)).2 hx)
      exact ⟨K, Finset.insert_subset_insert u hsub,
        clique_subset_inserted hattach htriangle.isClique hq hu⟩
    · have hqe : q ⊆ earlier := fun x hx =>
        (Finset.mem_insert.1 (hq hx)).resolve_left (fun heq => hu (heq ▸ hx))
      obtain ⟨K, hK, hqK⟩ := ih hqe
      exact ⟨K, hK.trans (Finset.subset_insert _ _), hqK⟩

theorem colour_injOn_clique {C : Type*} {χ : V → C} {q : Finset V}
    (hclique : G.IsClique (q : Set V)) (hχ : ProperColourOn G (q : Set V) χ) :
    Set.InjOn χ (q : Set V) := by
  intro x hx y hy hxy
  by_contra hne
  exact hχ hx hy (hclique hx hy hne) hxy

theorem colour_surjective_on_fourClique {χ : V → Fin 4} (K : FourClique G)
    (hχ : ProperColourOn G (K.val : Set V) χ) (c : Fin 4) :
    ∃ x ∈ K.val, χ x = c := by
  have hcard := Finset.card_image_of_injOn (colour_injOn_clique K.property.isClique hχ)
  have hfull : K.val.image χ = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp [hcard, K.property.card_eq])
  exact Finset.mem_image.1 (by rw [hfull]; exact Finset.mem_univ _)

private theorem extend_colour {χ : V → Fin 4} {u : V}
    (hχ : ProperColourOn G (s : Set V) χ) (triangle : G.IsNClique 3 t)
    (hsub : t ⊆ s) (hfresh : u ∉ s) (hattach : ∀ ⦃x⦄, x ∈ s → G.Adj u x → x ∈ t) :
    ∃ χ' : V → Fin 4, (∀ ⦃x⦄, x ∈ s → χ' x = χ x) ∧
      ProperColourOn G (↑(insert u s) : Set V) χ' := by
  have hcard := Finset.card_image_of_injOn (colour_injOn_clique triangle.isClique (hχ.mono hsub))
  have hlt : (t.image χ).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [hcard, triangle.card_eq]
    decide
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let χ' := Function.update χ u c
  have old {x : V} (hx : x ∈ s) : χ' x = χ x := by
    have hne : x ≠ u := fun heq => hfresh (heq ▸ hx)
    exact Function.update_of_ne hne c χ
  have new {x : V} (hx : x ∈ s) (hadj : G.Adj u x) : χ' u ≠ χ' x := by
    rw [old hx, show χ' u = c from Function.update_self u c χ]
    exact fun heq => hc (Finset.mem_image.2 ⟨x, hattach hx hadj, heq.symm⟩)
  refine ⟨χ', fun {_} hx => old hx, ?_⟩
  intro x y hx hy hadj
  simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hadj.ne rfl).elim
  · exact new hy hadj
  · exact (new hx hadj.symm).symm
  · rw [old hx, old hy]
    exact hχ hx hy hadj

/-- The three colours on the base extend to a proper four-colouring. -/
theorem exists_colouring (h : StackedFilling G base s) {c : V → Fin 3}
    (hc : ProperColourOn G (base : Set V) c) :
    ∃ χ : V → Fin 4, (∀ ⦃x⦄, x ∈ base → χ x = (c x).castSucc) ∧
      ProperColourOn G (s : Set V) χ := by
  induction h with
  | first hbase hfresh hattach =>
    have hχ : ProperColourOn G (base : Set V) (fun x => (c x).castSucc) := by
      intro x y hx hy hadj heq
      exact hc hx hy hadj (Fin.ext (congrArg (fun z : Fin 4 => z.val) heq))
    exact extend_colour hχ hbase (fun _ hx => hx) hfresh (fun {_} hx _ => hx)
  | step prev htriangle hsub hfresh hattach ih =>
    obtain ⟨χ, hbase, hχ⟩ := ih
    obtain ⟨χ', hold, hχ'⟩ := extend_colour hχ htriangle hsub hfresh (fun {_} hx => (hattach hx).1)
    exact ⟨χ', fun {_} hx => (hold (prev.base_subset hx)).trans (hbase hx), hχ'⟩

end StackedFilling
end NearTriangulations
