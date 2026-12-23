module

public import NearTriangulations.PlanarStacks

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : PlaneDrawing G)

noncomputable def interiorFinset (t : Triangle G) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ D.insideVertices t)

omit [DecidableEq V] in
@[simp] theorem mem_interiorFinset (t : Triangle G) {x : V} :
    x ∈ D.interiorFinset t ↔ x ∈ D.insideVertices t := by
  classical
  simp [interiorFinset]

theorem mem_piece_iff (t : Triangle G) {x : V} :
    x ∈ t.vertexFinset ∪ D.interiorFinset t ↔ D.vertex x ∈ D.triangleDisk t := by
  rw [D.vertex_mem_disk_iff, Finset.mem_union, D.mem_interiorFinset]
  change (x ∈ (t.vertexFinset : Set V) ∨ _) ↔ _
  rw [Triangle.coe_vertexFinset]

theorem inside_disjoint_vertices (t : Triangle G) :
    Disjoint (D.interiorFinset t) t.vertexFinset := by
  apply Finset.disjoint_left.2
  intro x hx hB
  have hI : D.vertex x ∈ D.triangleInside t := (D.mem_interiorFinset t).1 hx
  exact hI.1 ((D.vertex_mem_triangleBoundary_iff t).2 (by
    simpa using (show x ∈ (t.vertexFinset : Set V) from hB)))

/-- Lemma 4.2. A triangle that is the base of a drawn four-clique fills by vertex insertions. -/
theorem stackedFilling_of_hasApex (μ : DiagonalSystem G) (hD : D.IsNearTriangulation)
    (t : Triangle G) (ht : D.HasApex t) :
    StackedFilling G t.vertexFinset (t.vertexFinset ∪ D.interiorFinset t) := by
  classical
  induction t using (measure (fun s : Triangle G => (D.interiorFinset s).card)).wf.induction with
  | h t ih =>
    obtain ⟨w, hw, hAdj⟩ := ht
    have hwOff : w ∉ t.vertices := fun h =>
      (show D.vertex w ∈ D.triangleInside t from hw).1 ((D.vertex_mem_triangleBoundary_iff t).2 h)
    let K := LabelledFourClique.withApex t w hwOff hAdj
    have hK : K.oppositeTriangle 3 = t := LabelledFourClique.withApex_oppositeThree ..
    have hwEq : K.vertex 3 = w := rfl
    have h3 : K.vertex 3 ∈ D.insideVertices (K.oppositeTriangle 3) := by simpa only [hK, hwEq]
    let S := insert w t.vertexFinset
    have hS : StackedFilling G t.vertexFinset S := by
      apply StackedFilling.first t.isNClique
      · intro h
        exact hwOff (by simpa using (show w ∈ (t.vertexFinset : Set V) from h))
      · intro x hx
        exact hAdj x (by simpa using (show x ∈ (t.vertexFinset : Set V) from hx))
    let child := K.oppositeTriangle
    let interior := fun i => D.interiorFinset (child i)
    have child_mem_S (i : Fin 4) {x : V} (hx : x ∈ (child i).vertexFinset) : x ∈ S := by
      obtain ⟨j, _, rfl⟩ := (K.mem_vertices_iff i).1 (by
        simpa using (show x ∈ ((child i).vertexFinset : Set V) from hx))
      by_cases hj : j = 3
      · subst j
        exact Finset.mem_insert.2 (Or.inl hwEq)
      · apply Finset.mem_insert_of_mem
        change K.vertex j ∈ (t.vertexFinset : Set V)
        rw [Triangle.coe_vertexFinset, ← hK]
        exact (K.vertex_mem_oppositeTriangle_iff 3 j).2 hj
    have child_disj_S {i : Fin 4} (hi : i ≠ 3) {x : V} (hx : x ∈ interior i) (hxS : x ∈ S) : False := by
      have hx' := (D.mem_interiorFinset (child i)).1 hx
      rcases Finset.mem_insert.1 hxS with hxw | hxB
      · have hB := (K.vertex_mem_oppositeTriangle_iff i 3).2 hi.symm
        rw [hwEq, ← hxw] at hB
        exact (show D.vertex x ∈ D.triangleInside (child i) from hx').1
          ((D.vertex_mem_triangleBoundary_iff _).2 hB)
      · have hxV : x ∈ t.vertices := by
          simpa using (show x ∈ (t.vertexFinset : Set V) from hxB)
        have hxParent := K.child_inside_subset D hi h3 hx'
        rw [hK] at hxParent
        exact hxParent.1 ((D.vertex_mem_triangleBoundary_iff t).2 hxV)
    have child_lt {i : Fin 4} (hi : i ≠ 3) : (interior i).card < (D.interiorFinset t).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.2
      refine ⟨?_, ?_⟩
      · intro x hx
        apply (D.mem_interiorFinset t).2
        rw [← hK]
        exact K.child_inside_subset D hi h3 ((D.mem_interiorFinset (child i)).1 hx)
      · intro heq
        exact child_disj_S hi (heq.symm ▸ (D.mem_interiorFinset t).2 hw) (Finset.mem_insert_self _ _)
    have child_stack (i : Fin 4) (hi : i ≠ 3) (hne : (interior i).Nonempty) :
        StackedFilling G (child i).vertexFinset ((child i).vertexFinset ∪ interior i) := by
      obtain ⟨x, hx⟩ := hne
      exact ih (child i) (child_lt hi)
        (K.child_hasApex D μ hD hi h3 ⟨x, (D.mem_interiorFinset (child i)).1 hx⟩)
    have build (I : Finset (Fin 4)) (hI : ∀ i ∈ I, i ≠ 3) :
        StackedFilling G t.vertexFinset (S ∪ I.biUnion interior) := by
      induction I using Finset.induction_on with
      | empty => simpa using hS
      | @insert i I hi prev =>
        have hin := hI i (Finset.mem_insert_self _ _)
        have old := prev (fun j hj => hI j (Finset.mem_insert_of_mem hj))
        by_cases hne : (interior i).Nonempty
        · have next := old.append (child_stack i hin hne)
              (fun x hx => Finset.mem_union_left _ (child_mem_S i hx)) ?_ ?_
          · rw [Finset.biUnion_insert]
            convert next using 1
            ext x
            simp only [Finset.mem_union]
            have h := fun hx : x ∈ (child i).vertexFinset => child_mem_S i hx
            tauto
          · intro x hx hxOld
            rcases Finset.mem_union.1 hx with hxB | hxI
            · exact hxB
            · rcases Finset.mem_union.1 hxOld with hxS | hxPrev
              · exact (child_disj_S hin hxI hxS).elim
              · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hxPrev
                have hj3 := hI j (Finset.mem_insert_of_mem hj)
                exact (Set.disjoint_left.1
                  (K.child_inside_disjoint D hin hj3 (fun e => hi (e ▸ hj)) h3)
                  ((D.mem_interiorFinset _).1 hxI) ((D.mem_interiorFinset _).1 hxj)).elim
          · intro x y hx hxB hy hyB
            have hxI := (D.mem_interiorFinset _).1 ((Finset.mem_union.1 hx).resolve_left hxB)
            apply D.not_adj_triangleInside_triangleOutside (child i) hxI
            apply D.vertex_outside_of_not_mem
            · intro hy'
              apply hyB
              change y ∈ ((child i).vertexFinset : Set V)
              simpa using hy'
            · intro hyI
              have hy' := (D.mem_interiorFinset _).2 hyI
              rcases Finset.mem_union.1 hy with hyS | hyPrev
              · exact child_disj_S hin hy' hyS
              · obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hyPrev
                have hj3 := hI j (Finset.mem_insert_of_mem hj)
                exact Set.disjoint_left.1
                  (K.child_inside_disjoint D hin hj3 (fun e => hi (e ▸ hj)) h3)
                  hyI ((D.mem_interiorFinset _).1 hyj)
        · have hempty := Finset.not_nonempty_iff_eq_empty.1 hne
          simpa only [Finset.biUnion_insert, hempty, Finset.empty_union] using old
    let I := (Finset.univ : Finset (Fin 4)).erase 3
    have hI : ∀ i ∈ I, i ≠ 3 := fun _ h => (Finset.mem_erase.1 h).1
    have hbuild := build I hI
    convert hbuild using 1
    ext x
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, D.mem_interiorFinset]
    constructor
    · rintro (hB | hIn)
      · exact Or.inl (Or.inr hB)
      · by_cases he : x = w
        · exact Or.inl (Or.inl he)
        · have hx3 : x ≠ K.vertex 3 := hwEq ▸ he
          obtain ⟨i, hi, hx⟩ := K.inside_base_partition D h3 (hK.symm ▸ hIn) hx3
          exact Or.inr ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, (D.mem_interiorFinset _).2 hx⟩
    · rintro ((rfl | hB) | ⟨i, hi, hx⟩)
      · exact Or.inr hw
      · exact Or.inl hB
      · exact Or.inr (hK ▸ K.child_inside_subset D (hI i hi) h3 ((D.mem_interiorFinset _).1 hx))

end PlaneDrawing
end NearTriangulations
