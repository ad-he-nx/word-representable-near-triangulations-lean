module

public import NearTriangulations.FourCliqueApex
public import NearTriangulations.FaceIncidence
public import NearTriangulations.StackedFilling

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Schoenflies

variable {V : Type*} {G : SimpleGraph V}

namespace Triangle

def vertexFinset [DecidableEq V] (t : Triangle G) : Finset V := {t.a, t.b, t.c}

@[simp] theorem coe_vertexFinset [DecidableEq V] (t : Triangle G) :
    (t.vertexFinset : Set V) = t.vertices := by
  simp [vertexFinset, vertices]

theorem isNClique [DecidableEq V] (t : Triangle G) : G.IsNClique 3 t.vertexFinset := by
  refine ⟨by simpa using t.isClique, ?_⟩
  simp [vertexFinset, Finset.card_insert_of_notMem, t.ab.ne, t.bc.ne, t.ca.ne.symm]

end Triangle

namespace LabelledFourClique

def withApex (t : Triangle G) (w : V) (hw : w ∉ t.vertices)
    (hAdj : ∀ x ∈ t.vertices, G.Adj w x) : LabelledFourClique G where
  vertex :=
    ⟨![t.a, t.b, t.c, w], by
      have hwa : w ≠ t.a := fun h => hw (by simp [Triangle.vertices, h])
      have hwb : w ≠ t.b := fun h => hw (by simp [Triangle.vertices, h])
      have hwc : w ≠ t.c := fun h => hw (by simp [Triangle.vertices, h])
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [t.ab.ne, t.ab.ne.symm, t.bc.ne, t.bc.ne.symm, t.ca.ne, t.ca.ne.symm]⟩
  adj := by
    have ha := hAdj t.a (by simp [Triangle.vertices])
    have hb := hAdj t.b (by simp [Triangle.vertices])
    have hc := hAdj t.c (by simp [Triangle.vertices])
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first | exact t.ab | exact t.bc | exact t.ca | exact t.ab.symm |
      exact t.bc.symm | exact t.ca.symm | exact ha | exact hb | exact hc |
      exact ha.symm | exact hb.symm | exact hc.symm

@[simp] theorem withApex_oppositeThree (t : Triangle G) (w : V) (hw : w ∉ t.vertices)
    (hAdj : ∀ x ∈ t.vertices, G.Adj w x) : (withApex t w hw hAdj).oppositeTriangle 3 = t := by
  cases t
  rfl

theorem mem_vertices_iff (K : LabelledFourClique G) (i : Fin 4) {v : V} :
    v ∈ (K.oppositeTriangle i).vertices ↔ ∃ j : Fin 4, j ≠ i ∧ v = K.vertex j := by
  refine ⟨?_, ?_⟩
  · intro hv
    fin_cases i <;>
      simp only [oppositeTriangle, triangle, Triangle.vertices, mem_insert_iff, mem_singleton_iff] at hv
    · rcases hv with h | h | h
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
    · rcases hv with h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
    · rcases hv with h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨3, by decide, h⟩
    · rcases hv with h | h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
  · rintro ⟨j, hji, rfl⟩
    exact (K.vertex_mem_oppositeTriangle_iff i j).2 hji

section Matching

variable [DecidableEq V] (K : LabelledFourClique G)

def toFourClique : FourClique G :=
  ⟨Finset.univ.map K.vertex, ⟨by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hb
    exact K.adj (fun h => hab (congrArg K.vertex h)),
    by simp⟩⟩

omit [DecidableEq V] in
theorem mem_toFourClique_iff {x : V} : x ∈ K.toFourClique.val ↔ ∃ i, x = K.vertex i := by
  simp only [toFourClique, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

private theorem exists_matched_in_opposite (μ : DiagonalSystem G) (i : Fin 4) :
    ∃ a : K.toFourClique.val, (a : V) ∈ (K.oppositeTriangle i).vertices ∧
      (μ.mate K.toFourClique a : V) ∈ (K.oppositeTriangle i).vertices := by
  let L := K.toFourClique
  let v : L.val := ⟨K.vertex i, K.mem_toFourClique_iff.2 ⟨i, rfl⟩⟩
  let m := μ.mate L
  have hmem (a : L.val) (ha : a ≠ v) : (a : V) ∈ (K.oppositeTriangle i).vertices := by
    obtain ⟨j, hj⟩ := K.mem_toFourClique_iff.1 a.property
    exact (K.mem_vertices_iff i).2 ⟨j, fun e => ha (Subtype.ext (hj.trans (congrArg K.vertex e))), hj⟩
  have hpair : ({v, m v} : Finset L.val).card = 2 := by
    exact Finset.card_pair (μ.mate_ne L v).symm
  have hfull : (Finset.univ : Finset L.val).card = 4 := by simp [L.property.card_eq]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v, m v} : Finset L.val).card < (Finset.univ : Finset L.val).card by rw [hpair, hfull]; decide)
  have hav : a ≠ v := fun e => ha (by simp [e])
  have ham : a ≠ m v := fun e => ha (by simp [e])
  have hmv : m a ≠ v := fun e => ham ((μ.mate_involutive L a).symm.trans (congrArg m e))
  exact ⟨a, hmem a hav, hmem (m a) hmv⟩

end Matching

end LabelledFourClique

namespace PlaneDrawing

variable (D : PlaneDrawing G)

def insideVertices (t : Triangle G) : Set V := D.vertex ⁻¹' D.triangleInside t

def HasApex (t : Triangle G) : Prop :=
  ∃ w ∈ D.insideVertices t, ∀ x ∈ t.vertices, G.Adj w x

theorem vertex_mem_disk_iff (t : Triangle G) {x : V} :
    D.vertex x ∈ D.triangleDisk t ↔ x ∈ t.vertices ∨ x ∈ D.insideVertices t := by
  rw [or_comm]
  exact or_congr Iff.rfl (D.vertex_mem_triangleBoundary_iff t)

theorem vertex_outside_of_not_mem (t : Triangle G) {x : V}
    (hB : x ∉ t.vertices) (hI : x ∉ D.insideVertices t) : D.vertex x ∈ D.triangleOutside t := by
  rw [D.triangleOutside_eq_compl_disk]
  exact fun h => ((D.vertex_mem_disk_iff t).1 h).elim hB hI

/-- When a triangle has a drawn vertex inside it, the face on the inner side of any
boundary edge uses an interior vertex. -/
theorem exists_inner_neighbour_on_edge [Finite V] (hD : D.IsNearTriangulation) (t : Triangle G)
    {a b : V} (hab : G.Adj a b) (ha : a ∈ t.vertices) (hb : b ∈ t.vertices)
    (hNonempty : (D.insideVertices t).Nonempty) :
    ∃ x ∈ D.insideVertices t, G.Adj x a ∧ G.Adj x b := by
  classical
  obtain ⟨s, haS, hbS, hsub, p, hp, hface⟩ := D.exists_inside_face_on_edge hD t hab ha hb
  have hDisk : D.triangleDisk s ⊆ D.triangleDisk t := by
    simpa only [D.closure_triangleInside] using closure_mono hsub
  have hvDisk {v : V} (hv : v ∈ s.vertices) : D.vertex v ∈ D.triangleDisk t :=
    hDisk (Or.inr ((D.vertex_mem_triangleBoundary_iff s).2 hv))
  have hsNonempty : ∃ x ∈ s.vertices, x ∈ D.insideVertices t := by
    by_contra hNot
    have hs : s.vertexFinset ⊆ t.vertexFinset := by
      intro v hv
      have hvs : v ∈ s.vertices := by simpa using (show v ∈ (s.vertexFinset : Set V) from hv)
      have hv := ((D.vertex_mem_disk_iff t).1 (hvDisk hvs)).resolve_right (fun hi => hNot ⟨v, hvs, hi⟩)
      change v ∈ (t.vertexFinset : Set V)
      simpa using hv
    have hEq := Finset.eq_of_subset_of_card_le hs (by rw [s.isNClique.card_eq, t.isNClique.card_eq])
    have hVs : s.vertices = t.vertices := by
      simpa only [Triangle.coe_vertexFinset] using congrArg (fun q : Finset V => (q : Set V)) hEq
    have hRev : D.triangleDisk t ⊆ D.triangleDisk s := by
      apply D.triangleDisk_subset_of_vertices_in_disk
      intro v hv
      exact Or.inr ((D.vertex_mem_triangleBoundary_iff s).2 (hVs.symm ▸ hv))
    obtain ⟨y, hy⟩ := hNonempty
    have hIn := D.triangleInside_subset_of_disk_subset hRev hy
    have hyFace : D.vertex y ∈ D.faceAt p := hface.symm ▸ hIn
    have hyOff : D.vertex y ∈ D.supportᶜ := connectedComponentIn_subset _ _ hyFace
    exact hyOff (Or.inl ⟨y, rfl⟩)
  obtain ⟨x, hxS, hx⟩ := hsNonempty
  have off {v : V} (hv : v ∈ t.vertices) : x ≠ v := fun e =>
    (show D.vertex x ∈ D.triangleInside t from hx).1 ((D.vertex_mem_triangleBoundary_iff t).2 (e.symm ▸ hv))
  exact ⟨x, hx, s.isClique hxS haS (off ha), s.isClique hxS hbS (off hb)⟩

end PlaneDrawing

namespace LabelledFourClique

variable (K : LabelledFourClique G) (D : PlaneDrawing G)

theorem omitted_vertex_outside {i j : Fin 4} (hij : i ≠ j)
    (hj : K.vertex j ∈ D.insideVertices (K.oppositeTriangle j)) :
    D.vertex (K.vertex i) ∈ D.triangleOutside (K.oppositeTriangle i) :=
  D.vertex_outside_of_not_mem _ (fun h => (K.vertex_mem_oppositeTriangle_iff i i).1 h rfl)
    (fun h => hij (K.apex_unique D h hj))

theorem child_inside_subset {i : Fin 4} (hi : i ≠ 3)
    (h3 : K.vertex 3 ∈ D.insideVertices (K.oppositeTriangle 3)) :
    D.triangleInside (K.oppositeTriangle i) ⊆ D.triangleInside (K.oppositeTriangle 3) :=
  D.triangleInside_subset_of_disk_subset
    (D.triangleDisk_subset_of_vertex_inside ((K.vertex_mem_oppositeTriangle_iff i 3).2 hi.symm) h3)

theorem child_inside_disjoint {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j)
    (h3 : K.vertex 3 ∈ D.insideVertices (K.oppositeTriangle 3)) :
    Disjoint (D.triangleInside (K.oppositeTriangle i)) (D.triangleInside (K.oppositeTriangle j)) := by
  rcases D.triangleDisks_laminar (K.oppositeTriangle i) (K.oppositeTriangle j) with h | h | h
  · have hb := (D.vertex_mem_triangleBoundary_iff _).2 ((K.vertex_mem_oppositeTriangle_iff i j).2 hij.symm)
    have hj' := K.omitted_vertex_outside D hj h3
    rw [D.triangleOutside_eq_compl_disk] at hj'
    exact (hj' (h (Or.inr hb))).elim
  · have hb := (D.vertex_mem_triangleBoundary_iff _).2 ((K.vertex_mem_oppositeTriangle_iff j i).2 hij)
    have hi' := K.omitted_vertex_outside D hi h3
    rw [D.triangleOutside_eq_compl_disk] at hi'
    exact (hi' (h (Or.inr hb))).elim
  · exact h

/-- Aside from the apex, each vertex inside the base is inside one of the three smaller triangles. -/
theorem inside_base_partition
    (h3 : K.vertex 3 ∈ D.insideVertices (K.oppositeTriangle 3)) {x : V}
    (hx : x ∈ D.insideVertices (K.oppositeTriangle 3)) (hx3 : x ≠ K.vertex 3) :
    ∃ i : Fin 4, i ≠ 3 ∧ x ∈ D.insideVertices (K.oppositeTriangle i) := by
  let C := K.boundary D 3
  obtain ⟨R, _, hCover⟩ := K.regions_from_side D
    (show IsRegionPair C (inside C) (outside C) from Or.inl ⟨rfl, rfl⟩)
    ((K.point_mem_inside_iff D 3).2 h3)
  have hxI : planeCoordinates (D.vertex x) ∈ inside C := by
    change planeCoordinates (D.vertex x) ∈ inside (planeCoordinates '' D.triangleBoundary _)
    rw [← D.image_triangleInside]
    exact mem_image_of_mem _ hx
  have hxBase (i : Fin 4) (hi : i ≠ 3) : x ≠ K.vertex i := by
    intro h
    have hB := (D.vertex_mem_triangleBoundary_iff _).2 ((K.vertex_mem_oppositeTriangle_iff 3 i).2 hi)
    exact (show D.vertex x ∈ D.triangleInside (K.oppositeTriangle 3) from hx).1 (h.symm ▸ hB)
  have hxEdge (i : Fin 4) (hi : i ≠ 3) : planeCoordinates (D.vertex x) ∉ K.edge D i 3 := by
    rw [K.edge_def D hi, planeCoordinates.injective.mem_set_image]
    intro h
    exact (D.vertex_on_edge _ _ (K.adj hi) x h).elim (hxBase i hi) hx3
  have hxSpokes : planeCoordinates (D.vertex x) ∉ K.spokes D := by
    rintro ((h | h) | h)
    · exact hxEdge 0 (by decide) h
    · exact hxEdge 1 (by decide) h
    · exact hxEdge 2 (by decide) h
  have bounded (i : Fin 4) (hi : i ≠ 3) : Bornology.IsBounded (R.region i) := by
    have hsub : R.region i ⊆ inside C \ K.spokes D := by
      rw [hCover]
      fin_cases i
      · exact fun _ h => Or.inl h
      · exact fun _ h => Or.inr (Or.inl h)
      · exact fun _ h => Or.inr (Or.inr h)
      · exact (hi rfl).elim
    exact (jordan_curve_theorem (K.boundary_isJordanCurve D 3)).isBounded_inside.subset
      (hsub.trans sdiff_subset)
  have region_eq (i : Fin 4) (hi : i ≠ 3) : R.region i = inside (K.boundary D i) := by
    rcases R.isRegion i with h | h
    · exact h
    · exact ((jordan_curve_theorem (K.boundary_isJordanCurve D i)).not_isBounded_outside
        (h ▸ bounded i hi)).elim
  have hxR : planeCoordinates (D.vertex x) ∈ R.region 0 ∪ (R.region 1 ∪ R.region 2) :=
    hCover ▸ (show planeCoordinates (D.vertex x) ∈ inside C \ K.spokes D from ⟨hxI, hxSpokes⟩)
  obtain ⟨i, hi, hxi⟩ : ∃ i : Fin 4, i ≠ 3 ∧ planeCoordinates (D.vertex x) ∈ R.region i := by
    rcases hxR with h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  rw [region_eq i hi, boundary, ← D.image_triangleInside] at hxi
  exact ⟨i, hi, planeCoordinates.injective.mem_set_image.1 hxi⟩

/-- Lemma 4.1. A child triangle with a vertex inside it has an apex. -/
theorem child_hasApex [Finite V] [DecidableEq V] (μ : DiagonalSystem G)
    (hD : D.IsNearTriangulation) {i : Fin 4} (hi : i ≠ 3)
    (h3 : K.vertex 3 ∈ D.insideVertices (K.oppositeTriangle 3))
    (hNonempty : (D.insideVertices (K.oppositeTriangle i)).Nonempty) :
    D.HasApex (K.oppositeTriangle i) := by
  let t := K.oppositeTriangle i
  let L := K.toFourClique
  obtain ⟨a, ha, hb⟩ := K.exists_matched_in_opposite μ i
  let b := μ.mate L a
  have hab : G.Adj (a : V) (b : V) :=
    L.property.isClique a.property b.property (Subtype.val_injective.ne (μ.mate_ne L a).symm)
  obtain ⟨x, hx, hxa, hxb⟩ := D.exists_inner_neighbour_on_edge hD t hab ha hb hNonempty
  refine ⟨x, hx, ?_⟩
  by_contra hNot
  have hOutside := K.omitted_vertex_outside D hi h3
  have hxL : x ∉ L.val := by
    intro hxL
    obtain ⟨j, rfl⟩ := K.mem_toFourClique_iff.1 hxL
    by_cases hij : j = i
    · subst j
      exact Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside t) hx hOutside
    · exact (show D.vertex (K.vertex j) ∈ D.triangleInside t from hx).1
        ((D.vertex_mem_triangleBoundary_iff _).2 ((K.vertex_mem_oppositeTriangle_iff i j).2 hij))
  apply μ.undecorated L a
  refine ⟨x, hxL, hxa, hxb, ?_⟩
  intro v hv hva hvb hxv
  obtain ⟨j, rfl⟩ := K.mem_toFourClique_iff.1 hv
  by_cases hij : j = i
  · subst j
    exact D.not_adj_triangleInside_triangleOutside t hx hOutside hxv
  have hvT := (K.vertex_mem_oppositeTriangle_iff i j).2 hij
  have ha' : (a : V) ∈ t.vertexFinset := by
    change (a : V) ∈ (t.vertexFinset : Set V)
    simpa using ha
  have hb' : (b : V) ∈ t.vertexFinset := by
    change (b : V) ∈ (t.vertexFinset : Set V)
    simpa using hb
  have hv' : K.vertex j ∈ t.vertexFinset := by
    change K.vertex j ∈ (t.vertexFinset : Set V)
    simpa using hvT
  have hsub : ({(a : V), (b : V), K.vertex j} : Finset V) ⊆ t.vertexFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha'
    · exact hb'
    · exact hv'
  have hEq := Finset.eq_of_subset_of_card_le hsub (by
    rw [t.isNClique.card_eq]
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hva.symm]), Finset.card_pair (Ne.symm hvb)])
  apply hNot
  intro v hv
  have hv' : v ∈ t.vertexFinset := by
    change v ∈ (t.vertexFinset : Set V)
    simpa using hv
  rw [← hEq] at hv'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl
  · exact hxa
  · exact hxb
  · exact hxv

end LabelledFourClique

end NearTriangulations
