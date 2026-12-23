module

public import NearTriangulations.FourCliqueRegions
public import NearTriangulations.Graph

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology Schoenflies

variable {V : Type*} {G : SimpleGraph V}

namespace LabelledFourClique

noncomputable def numbering (K : FourClique G) : Fin 4 ≃ K.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe K.val).trans K.property.card_eq)).symm

noncomputable def ofFourClique (K : FourClique G) : LabelledFourClique G where
  vertex := (numbering K).toEmbedding.trans (Function.Embedding.subtype _)
  adj := by
    intro i j hne
    exact K.property.isClique ((numbering K) i).property ((numbering K) j).property
      (fun e => hne ((numbering K).injective (Subtype.ext e)))

theorem ofFourClique_vertex_mem (K : FourClique G) (i : Fin 4) :
    (ofFourClique K).vertex i ∈ K.val := ((numbering K) i).property

variable (K : LabelledFourClique G) (D : PlaneDrawing G)

theorem vertex_mem_oppositeTriangle_iff (i j : Fin 4) :
    K.vertex j ∈ (K.oppositeTriangle i).vertices ↔ j ≠ i := by
  fin_cases i <;> fin_cases j <;>
    simp [oppositeTriangle, triangle, Triangle.vertices, K.vertex.injective.eq_iff]

theorem point_mem_support (i : Fin 4) : K.point D i ∈ K.support D := by
  fin_cases i
  · exact Or.inl (mem_image_of_mem _ ((D.vertex_mem_triangleBoundary_iff _).2
      ((K.vertex_mem_oppositeTriangle_iff 3 0).2 (by decide))))
  · exact Or.inl (mem_image_of_mem _ ((D.vertex_mem_triangleBoundary_iff _).2
      ((K.vertex_mem_oppositeTriangle_iff 3 1).2 (by decide))))
  · exact Or.inl (mem_image_of_mem _ ((D.vertex_mem_triangleBoundary_iff _).2
      ((K.vertex_mem_oppositeTriangle_iff 3 2).2 (by decide))))
  · exact Or.inr (Or.inr ((K.isArcBetween_edge D (i := 2) (j := 3) (by decide)).right_mem))

theorem support_bounded : IsBounded (K.support D) := by
  have hEdge (i : Fin 4) (hi : i ≠ 3) : IsBounded (K.edge D i 3) :=
    (K.isArcBetween_edge D hi).isArc.isCompact.isBounded
  exact (K.boundary_isJordanCurve D 3).isCompact.isBounded.union
    (((hEdge 0 (by decide)).union (hEdge 1 (by decide))).union (hEdge 2 (by decide)))

theorem point_mem_inside_iff (i : Fin 4) :
    K.point D i ∈ inside (K.boundary D i) ↔ D.vertex (K.vertex i) ∈ D.triangleInside (K.oppositeTriangle i) := by
  rw [boundary, ← D.image_triangleInside]
  exact planeCoordinates.injective.mem_set_image

theorem point_mem_outside_iff (i : Fin 4) :
    K.point D i ∈ outside (K.boundary D i) ↔ D.vertex (K.vertex i) ∈ D.triangleOutside (K.oppositeTriangle i) := by
  rw [boundary, ← D.image_triangleOutside]
  exact planeCoordinates.injective.mem_set_image

theorem point_not_mem_boundary (i : Fin 4) : K.point D i ∉ K.boundary D i := by
  intro h
  exact K.point_not_mem_oppositeTriangle D i (planeCoordinates.injective.mem_set_image.1 h)

theorem exists_regionPartition : Nonempty (K.RegionPartition D) := by
  have hp : K.point D 3 ∈ (K.boundary D 3)ᶜ := K.point_not_mem_boundary D 3
  rw [← inside_union_outside] at hp
  rcases hp with hi | ho
  · obtain ⟨R, _, _⟩ := K.regions_from_side D (Or.inl ⟨rfl, rfl⟩) hi
    exact ⟨R⟩
  · obtain ⟨R, _, _⟩ := K.regions_from_side D (Or.inr ⟨rfl, rfl⟩) ho
    exact ⟨R⟩

theorem region_subset_support_compl (R : K.RegionPartition D) (i : Fin 4) :
    R.region i ⊆ (K.support D)ᶜ := by
  rw [R.cover]
  fin_cases i
  · exact fun _ h => Or.inl h
  · exact fun _ h => Or.inr (Or.inl h)
  · exact fun _ h => Or.inr (Or.inr (Or.inl h))
  · exact fun _ h => Or.inr (Or.inr (Or.inr h))

/-- A drawn four-clique has a vertex strictly inside the opposite triangle. -/
theorem exists_apex : ∃ i, D.vertex (K.vertex i) ∈ D.triangleInside (K.oppositeTriangle i) := by
  obtain ⟨R⟩ := K.exists_regionPartition D
  by_contra hNot
  have all_bounded (i : Fin 4) : IsBounded (R.region i) := by
    rcases R.isRegion i with h | h
    · rw [h]
      exact (jordan_curve_theorem (K.boundary_isJordanCurve D i)).isBounded_inside
    · have hv : K.point D i ∈ (K.boundary D i)ᶜ := K.point_not_mem_boundary D i
      rw [← inside_union_outside] at hv
      have hv' := hv.resolve_left (fun hi => hNot ⟨i, (K.point_mem_inside_iff D i).1 hi⟩)
      exact (K.region_subset_support_compl D R i (h.symm ▸ hv') (K.point_mem_support D i)).elim
  have hCompBounded : IsBounded (K.support D)ᶜ := by
    rw [R.cover]
    exact (all_bounded 0).union ((all_bounded 1).union ((all_bounded 2).union (all_bounded 3)))
  exact NormedSpace.unbounded_univ ℝ Plane
    (Set.union_compl_self (K.support D) ▸ (K.support_bounded D).union hCompBounded)

theorem apex_unique {i j : Fin 4}
    (hi : D.vertex (K.vertex i) ∈ D.triangleInside (K.oppositeTriangle i))
    (hj : D.vertex (K.vertex j) ∈ D.triangleInside (K.oppositeTriangle j)) : i = j := by
  by_contra hne
  have hsub := D.triangleDisk_subset_of_vertex_inside
    ((K.vertex_mem_oppositeTriangle_iff j i).2 hne) hi
  have hj' := D.triangleInside_subset_of_disk_subset hsub hj
  exact hj'.1 ((D.vertex_mem_triangleBoundary_iff _).2
    ((K.vertex_mem_oppositeTriangle_iff i j).2 (fun h => hne h.symm)))

private theorem point_off_support_of_not_vertex {x : V} (hx : ∀ i, x ≠ K.vertex i) :
    planeCoordinates (D.vertex x) ∉ K.support D := by
  have hEdge {i j : Fin 4} (hij : i ≠ j) : planeCoordinates (D.vertex x) ∉ K.edge D i j := by
    rw [K.edge_def D hij, planeCoordinates.injective.mem_set_image]
    intro h
    exact (D.vertex_on_edge _ _ (K.adj hij) x h).elim (hx i) (hx j)
  intro h
  rcases h with h | h
  · change planeCoordinates (D.vertex x) ∈
      planeCoordinates '' D.triangleBoundary (K.oppositeTriangle 3) at h
    have hx' := (D.vertex_mem_triangleBoundary_iff _).1 (planeCoordinates.injective.mem_set_image.1 h)
    simp only [oppositeTriangle, triangle, Triangle.vertices, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx'
    rcases hx' with h | h | h
    · exact hx 0 h
    · exact hx 1 h
    · exact hx 2 h
  · rcases h with (h | h) | h
    · exact hEdge (by decide : (0 : Fin 4) ≠ 3) h
    · exact hEdge (by decide : (1 : Fin 4) ≠ 3) h
    · exact hEdge (by decide : (2 : Fin 4) ≠ 3) h

/-- No fifth vertex can be adjacent to all four vertices of a drawn four-clique. -/
theorem no_external_complete (D : PlaneDrawing G) {x : V} (hx : ∀ i, x ≠ K.vertex i) :
    ¬∀ i, G.Adj x (K.vertex i) := by
  intro hAll
  obtain ⟨R⟩ := K.exists_regionPartition D
  have hOutside : planeCoordinates (D.vertex x) ∈ (K.support D)ᶜ := K.point_off_support_of_not_vertex D hx
  rw [R.cover] at hOutside
  obtain ⟨i, hi⟩ : ∃ i, planeCoordinates (D.vertex x) ∈ R.region i := by
    rcases hOutside with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hxOff : D.vertex x ∉ D.triangleBoundary (K.oppositeTriangle i) := by
    intro h
    have h' := (D.vertex_mem_triangleBoundary_iff _).1 h
    fin_cases i <;>
      simp only [oppositeTriangle, triangle, Triangle.vertices, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h'
    all_goals rcases h' with h' | h' | h' <;> exact (hx _ h').elim
  let arc := D.edge x (K.vertex i) (hAll i)
  have hArc := arc.image_coordinates_isArcBetween
  have hdis := D.edge_image_disjoint_triangleBoundary (K.oppositeTriangle i) (hAll i) hxOff
    (K.point_not_mem_oppositeTriangle D i)
  have hsub : planeCoordinates '' arc.image ⊆ (K.boundary D i)ᶜ := by
    rintro p ⟨q, hq, rfl⟩ hp
    exact Set.disjoint_left.1 hdis hq (planeCoordinates.injective.mem_set_image.1 hp)
  have hconn : IsPreconnected (planeCoordinates '' arc.image) := by
    exact (planeCoordinates.toHomeomorph.isConnected_image.2 arc.isConnected_image).isPreconnected
  have hm := hconn.subset_connectedComponentIn hArc.left_mem hsub hArc.right_mem
  rw [(R.isRegion i).connectedComponentIn_eq (jordan_curve_theorem (K.boundary_isJordanCurve D i)) hi] at hm
  exact K.region_subset_support_compl D R i hm (K.point_mem_support D i)

end LabelledFourClique

namespace PlaneDrawing

variable (D : PlaneDrawing G)

/-- A simple graph with a plane drawing has no five-clique. -/
theorem cliqueFree_five (D : PlaneDrawing G) : G.CliqueFree 5 := by
  classical
  intro T hT
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < T.card by rw [hT.card_eq]; decide)
  have hErase : G.IsNClique 4 (T.erase x) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hne
      exact hT.isClique (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 hb).2 hne
    · rw [Finset.card_erase_of_mem hx, hT.card_eq]
  let K : FourClique G := ⟨T.erase x, hErase⟩
  apply (LabelledFourClique.ofFourClique K).no_external_complete D (x := x)
  · intro i heq
    have hi := LabelledFourClique.ofFourClique_vertex_mem K i
    exact (Finset.mem_erase.1 hi).1 heq.symm
  · intro i
    have hi := Finset.mem_erase.1 (LabelledFourClique.ofFourClique_vertex_mem K i)
    exact hT.isClique hx hi.2 hi.1.symm

end PlaneDrawing
end NearTriangulations
