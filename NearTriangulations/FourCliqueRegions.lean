module

public import NearTriangulations.FaceIncidence
public import NearTriangulations.ArbitraryCrosscut

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Schoenflies Bornology

variable {V : Type*} {G : SimpleGraph V}

/-- A numbering of the vertices of a four-clique. -/
structure LabelledFourClique (G : SimpleGraph V) where
  vertex : Fin 4 ↪ V
  adj : ∀ ⦃i j⦄, i ≠ j → G.Adj (vertex i) (vertex j)

namespace LabelledFourClique

variable (K : LabelledFourClique G) (D : PlaneDrawing G)

noncomputable def point (i : Fin 4) : Plane := planeCoordinates (D.vertex (K.vertex i))

theorem point_injective : Function.Injective (K.point D) :=
  planeCoordinates.injective.comp (D.vertex_injective.comp K.vertex.injective)

noncomputable def edge (i j : Fin 4) : Set Plane :=
  if h : i ≠ j then planeCoordinates '' (D.edge (K.vertex i) (K.vertex j) (K.adj h)).image else ∅

theorem edge_def {i j : Fin 4} (h : i ≠ j) : K.edge D i j =
    planeCoordinates '' (D.edge (K.vertex i) (K.vertex j) (K.adj h)).image := by
  rw [edge, dif_pos h]

theorem edge_symm (i j : Fin 4) : K.edge D i j = K.edge D j i := by
  by_cases h : i = j
  · rw [h]
  · rw [K.edge_def D h, K.edge_def D (fun e => h e.symm), D.reverse_image]

theorem isArcBetween_edge {i j : Fin 4} (h : i ≠ j) :
    IsArcBetween (K.edge D i j) (K.point D i) (K.point D j) := by
  rw [K.edge_def D h]
  exact (D.edge _ _ (K.adj h)).image_coordinates_isArcBetween

theorem point_mem_edge_iff {i j k : Fin 4} (h : i ≠ j) :
    K.point D k ∈ K.edge D i j ↔ k = i ∨ k = j := by
  rw [K.edge_def D h]
  change planeCoordinates (D.vertex (K.vertex k)) ∈
    planeCoordinates '' (D.edge (K.vertex i) (K.vertex j) (K.adj h)).image ↔ _
  rw [planeCoordinates.injective.mem_set_image]
  constructor
  · intro hk
    exact (D.vertex_on_edge _ _ (K.adj h) _ hk).imp
      (fun e => K.vertex.injective e) (fun e => K.vertex.injective e)
  · rintro (rfl | rfl)
    · exact (D.edge _ _ (K.adj h)).start_mem_image
    · exact (D.edge _ _ (K.adj h)).finish_mem_image

private theorem edge_inter_point {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) {p : Plane}
    (hp : p ∈ K.edge D i j) (hq : p ∈ K.edge D k l) :
    ∃ m, (m = i ∨ m = j) ∧ (m = k ∨ m = l) ∧ p = K.point D m := by
  rw [K.edge_def D hij] at hp
  rw [K.edge_def D hkl] at hq
  obtain ⟨p, hp, rfl⟩ := hp
  have hne' : ¬((K.vertex i = K.vertex k ∧ K.vertex j = K.vertex l) ∨
      (K.vertex i = K.vertex l ∧ K.vertex j = K.vertex k)) := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hne (Or.inl ⟨K.vertex.injective h₁, K.vertex.injective h₂⟩)
    · exact hne (Or.inr ⟨K.vertex.injective h₁, K.vertex.injective h₂⟩)
  obtain ⟨v, hv, hv', rfl⟩ := D.edge_intersection _ _ _ _ (K.adj hij) (K.adj hkl) hne' p hp
    (planeCoordinates.injective.mem_set_image.1 hq)
  rcases hv with rfl | rfl
  · exact ⟨i, Or.inl rfl, hv'.imp (fun e => K.vertex.injective e) (fun e => K.vertex.injective e), rfl⟩
  · exact ⟨j, Or.inr rfl, hv'.imp (fun e => K.vertex.injective e) (fun e => K.vertex.injective e), rfl⟩

private theorem edge_inter_subset {i j k l : Fin 4} (s : Finset (Fin 4))
    (hij : i ≠ j) (hkl : k ≠ l) (hne : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)))
    (h : ∀ m, (m = i ∨ m = j) → (m = k ∨ m = l) → m ∈ s) :
    K.edge D i j ∩ K.edge D k l ⊆ K.point D '' (s : Set (Fin 4)) := by
  rintro p ⟨hp, hq⟩
  obtain ⟨m, hm, hm', rfl⟩ := K.edge_inter_point D hij hkl hne hp hq
  exact ⟨m, h m hm hm', rfl⟩

private theorem open_edge_disjoint_edge {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    Disjoint (K.edge D i j \ {K.point D i, K.point D j}) (K.edge D k l) := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  obtain ⟨m, hm, _, rfl⟩ := K.edge_inter_point D hij hkl hne hp.1 hq
  rcases hm with rfl | rfl <;> exact hp.2 (by simp)

private theorem isArcBetween_two_edges {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsArcBetween (K.edge D i j ∪ K.edge D j k) (K.point D i) (K.point D k) := by
  apply (K.isArcBetween_edge D hij).concatenate (K.isArcBetween_edge D hjk)
  intro p hp hq
  have hne : ¬((i = j ∧ j = k) ∨ (i = k ∧ j = j)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hij h
    · exact hik h
  obtain ⟨m, hm, hm', rfl⟩ := K.edge_inter_point D hij hjk hne hp hq
  rcases hm with rfl | rfl
  · exact (hm'.elim (fun h => hij h) (fun h => hik h)).elim
  · rfl

def triangle (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : Triangle G :=
  ⟨K.vertex i, K.vertex j, K.vertex k, K.adj hij, K.adj hjk, K.adj hki⟩

def oppositeTriangle (i : Fin 4) : Triangle G :=
  (![K.triangle 1 2 3 (by decide) (by decide) (by decide),
     K.triangle 0 2 3 (by decide) (by decide) (by decide),
     K.triangle 0 1 3 (by decide) (by decide) (by decide),
     K.triangle 0 1 2 (by decide) (by decide) (by decide)] : Fin 4 → Triangle G) i

private theorem triangleBoundary_formula (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    planeCoordinates '' D.triangleBoundary (K.triangle i j k hij hjk hki) =
      K.edge D i j ∪ (K.edge D i k ∪ K.edge D j k) := by
  rw [K.edge_def D hij, K.edge_symm D i k, K.edge_def D hki, K.edge_def D hjk]
  simp only [PlaneDrawing.triangleBoundary, triangle, Set.image_union]
  ac_rfl

theorem point_not_mem_oppositeTriangle (i : Fin 4) :
    D.vertex (K.vertex i) ∉ D.triangleBoundary (K.oppositeTriangle i) := by
  rw [D.vertex_mem_triangleBoundary_iff]
  fin_cases i <;> simp [oppositeTriangle, triangle, Triangle.vertices, K.vertex.injective.eq_iff]

private theorem open_arc_subset_region {C A Ω Ω' : Set Plane} {p q : Plane}
    (hC : IsSeparating C) (hΩ : IsRegionPair C Ω Ω') (hA : IsArcBetween A p q)
    (hdis : Disjoint (A \ {p, q}) C) (hq : q ∈ Ω) : A \ {p,q} ⊆ Ω := by
  have hcover : A \ {p, q} ⊆ Ω ∪ Ω' := by
    rw [hΩ.union_eq]
    exact fun _ hp => Set.disjoint_left.1 hdis hp
  have hmeet := mem_closure_iff.1 hA.right_mem_closure_diff Ω (hΩ.left.isOpen hC) hq
  exact hA.isPreconnected_diff.subset_left_of_subset_union (hΩ.left.isOpen hC)
    (hΩ.right.isOpen hC) hΩ.disjoint hcover (by rw [Set.inter_comm]; exact hmeet)

noncomputable def boundary (i : Fin 4) : Set Plane :=
  planeCoordinates '' D.triangleBoundary (K.oppositeTriangle i)

theorem boundary_isJordanCurve (i : Fin 4) : IsJordanCurve (K.boundary D i) :=
  D.image_triangleBoundary_isJordanCurve (K.oppositeTriangle i)

noncomputable def spokes : Set Plane := (K.edge D 0 3 ∪ K.edge D 1 3) ∪ K.edge D 2 3

noncomputable def support : Set Plane := K.boundary D 3 ∪ K.spokes D

structure RegionPartition where
  region : Fin 4 → Set Plane
  isRegion : ∀ i, IsRegionOf (K.boundary D i) (region i)
  cover : (K.support D)ᶜ = region 0 ∪ (region 1 ∪ (region 2 ∪ region 3))

/-- The three edges to vertex 3 divide the side containing it into the three remaining regions. -/
theorem regions_from_side {Ω Ω' : Set Plane}
    (hΩ : IsRegionPair (K.boundary D 3) Ω Ω') (h3 : K.point D 3 ∈ Ω) :
    ∃ R : K.RegionPartition D, R.region 3 = Ω' ∧
      Ω \ K.spokes D = R.region 0 ∪ (R.region 1 ∪ R.region 2) := by
  let e := K.edge D
  let v := K.point D
  let C := e 0 1 ∪ (e 0 2 ∪ e 1 2)
  let P := e 0 3 ∪ e 1 3
  let Q := e 2 3
  let J := (e 0 2 ∪ e 1 2) ∪ P
  have hCeq : K.boundary D 3 = C := K.triangleBoundary_formula D 0 1 2 (by decide) (by decide) (by decide)
  rw [hCeq] at hΩ
  have hC : IsJordanCurve C := hCeq ▸ K.boundary_isJordanCurve D 3
  have hCsep := jordan_curve_theorem hC
  have hab := K.isArcBetween_edge D (i := 0) (j := 1) (by decide)
  have had := K.isArcBetween_edge D (i := 0) (j := 3) (by decide)
  have hbd := K.isArcBetween_edge D (i := 1) (j := 3) (by decide)
  have hcd := K.isArcBetween_edge D (i := 2) (j := 3) (by decide)
  have hACB : IsArcBetween (e 0 2 ∪ e 1 2) (v 0) (v 1) := by
    change IsArcBetween (K.edge D 0 2 ∪ K.edge D 1 2) _ _
    rw [K.edge_symm D 1 2]
    exact K.isArcBetween_two_edges D (by decide) (by decide) (by decide)
  have hP : IsArcBetween P (v 0) (v 1) := by
    change IsArcBetween (K.edge D 0 3 ∪ K.edge D 1 3) _ _
    rw [K.edge_symm D 1 3]
    exact K.isArcBetween_two_edges D (by decide) (by decide) (by decide)
  have inter₁ : e 0 1 ∩ (e 0 2 ∪ e 1 2) = {v 0, v 1} := by
    apply Set.Subset.antisymm
    · rintro z ⟨h01, h02 | h12⟩
      · have h := K.edge_inter_subset D ({0, 1} : Finset (Fin 4)) (i := 0) (j := 1) (k := 0) (l := 2)
          (by decide) (by decide) (by decide) (by decide) ⟨h01, h02⟩
        simpa [v, eq_comm] using h
      · have h := K.edge_inter_subset D ({0, 1} : Finset (Fin 4)) (i := 0) (j := 1) (k := 1) (l := 2)
          (by decide) (by decide) (by decide) (by decide) ⟨h01, h12⟩
        simpa [v, eq_comm] using h
    · rintro z (rfl | rfl)
      · exact ⟨hab.left_mem, hACB.left_mem⟩
      · exact ⟨hab.right_mem, hACB.right_mem⟩
  have hcut₁ : IsCutPair C (v 0) (v 1) (e 0 1) (e 0 2 ∪ e 1 2) :=
    ⟨hab, hACB, rfl, inter₁⟩
  have hAdDis : Disjoint (e 0 3 \ {v 0, v 3}) C := by
    simp only [C, Set.disjoint_union_right]
    exact ⟨K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide)⟩
  have hBdDis : Disjoint (e 1 3 \ {v 1, v 3}) C := by
    simp only [C, Set.disjoint_union_right]
    exact ⟨K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide)⟩
  have hAd := open_arc_subset_region hCsep hΩ had hAdDis h3
  have hBd := open_arc_subset_region hCsep hΩ hbd hBdDis h3
  have hPΩ : P \ {v 0, v 1} ⊆ Ω := by
    rintro z ⟨hz | hz, hnot⟩
    · by_cases hz3 : z = v 3
      · rwa [hz3]
      · exact hAd ⟨hz, by
          rintro (rfl | rfl)
          · exact hnot (Or.inl rfl)
          · exact hz3 rfl⟩
    · by_cases hz3 : z = v 3
      · rwa [hz3]
      · exact hBd ⟨hz, by
          rintro (rfl | rfl)
          · exact hnot (Or.inr rfl)
          · exact hz3 rfl⟩
  obtain ⟨U, W, hU, hW, hFirst, hUW, hcloseU, _⟩ := arbitrary_crosscut_regions hC hcut₁ hP hΩ hPΩ
  have hUb : K.boundary D 2 = e 0 1 ∪ P := K.triangleBoundary_formula D 0 1 3 (by decide) (by decide) (by decide)
  have hUsep := jordan_curve_theorem (hUb ▸ K.boundary_isJordanCurve D 2)
  have hJ : IsJordanCurve J := by
    apply isJordanCurve_union hACB hP
    intro z hz hzP
    by_contra hn
    exact hΩ.left.subset_compl (hPΩ ⟨hzP, fun h => hn h⟩) (Or.inr hz)
  have hWsep := jordan_curve_theorem hJ
  have hCdC : Disjoint (Q \ {v 2, v 3}) C := by
    simp only [Q, C, Set.disjoint_union_right]
    exact ⟨K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide)⟩
  have hCdP : Disjoint (Q \ {v 2, v 3}) P := by
    simp only [Q, P, Set.disjoint_union_right]
    exact ⟨K.open_edge_disjoint_edge D (by decide) (by decide) (by decide),
      K.open_edge_disjoint_edge D (by decide) (by decide) (by decide)⟩
  have hCdΩ := open_arc_subset_region hCsep hΩ hcd hCdC h3
  have hv2C : v 2 ∈ C := Or.inr (Or.inl (K.isArcBetween_edge D (i := 0) (j := 2) (by decide)).right_mem)
  have hv2not : v 2 ∉ closure U := by
    intro hv2
    have hp : v 2 ∈ e 0 1 := hcloseU ▸ ⟨hv2, hv2C⟩
    exact (by decide : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1))
      ((K.point_mem_edge_iff D (by decide : (0 : Fin 4) ≠ 1)).1 hp)
  have hCdW : Q \ {v 2, v 3} ⊆ W := by
    have hcover : Q \ {v 2, v 3} ⊆ U ∪ W := by
      rw [← hFirst]
      exact fun _ hz => ⟨hCdΩ hz, Set.disjoint_left.1 hCdP hz⟩
    intro z hz
    by_contra hzW
    have hsub := hcd.isPreconnected_diff.subset_left_of_subset_union (hU.isOpen hUsep)
      (hW.isOpen hWsep) hUW hcover ⟨z, hz, (hcover hz).resolve_right hzW⟩
    exact hv2not (closure_mono hsub hcd.left_mem_closure_diff)
  let A₂ := e 0 2 ∪ e 0 3
  let B₂ := e 1 2 ∪ e 1 3
  have hArcA₂ : IsArcBetween A₂ (v 2) (v 3) := by
    change IsArcBetween (K.edge D 0 2 ∪ K.edge D 0 3) _ _
    rw [K.edge_symm D 0 2]
    exact K.isArcBetween_two_edges D (by decide) (by decide) (by decide)
  have hArcB₂ : IsArcBetween B₂ (v 2) (v 3) := by
    change IsArcBetween (K.edge D 1 2 ∪ K.edge D 1 3) _ _
    rw [K.edge_symm D 1 2]
    exact K.isArcBetween_two_edges D (by decide) (by decide) (by decide)
  have hCut₂ : IsCutPair J (v 2) (v 3) A₂ B₂ := by
    refine ⟨hArcA₂, hArcB₂, ?_, ?_⟩
    · dsimp [J, P, A₂, B₂]
      ac_rfl
    · refine Set.Subset.antisymm ?_ ?_
      · rintro z ⟨hA | hA, hB | hB⟩
        · have h := K.edge_inter_subset D ({2, 3} : Finset (Fin 4)) (i := 0) (j := 2) (k := 1) (l := 2)
            (by decide) (by decide) (by decide) (by decide) ⟨hA, hB⟩
          simpa [v, eq_comm] using h
        · have h := K.edge_inter_subset D ({2, 3} : Finset (Fin 4)) (i := 0) (j := 2) (k := 1) (l := 3)
            (by decide) (by decide) (by decide) (by decide) ⟨hA, hB⟩
          simpa [v, eq_comm] using h
        · have h := K.edge_inter_subset D ({2, 3} : Finset (Fin 4)) (i := 0) (j := 3) (k := 1) (l := 2)
            (by decide) (by decide) (by decide) (by decide) ⟨hA, hB⟩
          simpa [v, eq_comm] using h
        · have h := K.edge_inter_subset D ({2, 3} : Finset (Fin 4)) (i := 0) (j := 3) (k := 1) (l := 3)
            (by decide) (by decide) (by decide) (by decide) ⟨hA, hB⟩
          simpa [v, eq_comm] using h
      · rintro z (rfl | rfl)
        · exact ⟨hArcA₂.left_mem, hArcB₂.left_mem⟩
        · exact ⟨hArcA₂.right_mem, hArcB₂.right_mem⟩
  obtain ⟨W', hWPair⟩ : ∃ W', IsRegionPair J W W' := by
    rcases hW with h | h
    · exact ⟨outside J, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨inside J, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨U₁, U₀, hU₁, hU₀, hSecond, _, _, _⟩ := arbitrary_crosscut_regions hJ hCut₂ hcd hWPair hCdW
  have h2 : U ⊆ Ω \ P := fun _ hz => hFirst.symm ▸ Or.inl hz
  have hv3P : v 3 ∈ P := Or.inl had.right_mem
  have hUQ : Disjoint U Q := by
    refine Set.disjoint_left.2 fun z hz hzQ => ?_
    by_cases hzEnd : z ∈ ({v 2, v 3} : Set Plane)
    · rcases hzEnd with (rfl | rfl)
      · exact hv2not (subset_closure hz)
      · exact (h2 hz).2 hv3P
    · exact Set.disjoint_left.1 hUW hz (hCdW ⟨hzQ, hzEnd⟩)
  have hChild : Ω \ K.spokes D = U₀ ∪ (U₁ ∪ U) := by
    change Ω \ (P ∪ Q) = _
    have hstep : Ω \ (P ∪ Q) = (Ω \ P) \ Q := by
      ext x
      simp [Set.mem_sdiff, Set.mem_union, not_or, and_assoc]
    have hUdiff : U \ Q = U := Set.Subset.antisymm Set.sdiff_subset
      (fun _ hz => ⟨hz, Set.disjoint_left.1 hUQ hz⟩)
    rw [hstep, hFirst, Set.union_sdiff_distrib, hSecond, hUdiff]
    ac_rfl
  have hSpokes : K.spokes D ⊆ Ω ∪ C := by
    change P ∪ Q ⊆ Ω ∪ C
    intro z hz
    rcases hz with h | h
    · by_cases hzEnd : z ∈ ({v 0, v 1} : Set Plane)
      · rcases hzEnd with (rfl | rfl)
        · exact Or.inr (hcut₁.fst_subset hab.left_mem)
        · exact Or.inr (hcut₁.fst_subset hab.right_mem)
      · exact Or.inl (hPΩ ⟨h, hzEnd⟩)
    · by_cases hzEnd : z ∈ ({v 2, v 3} : Set Plane)
      · rcases hzEnd with (rfl | rfl)
        · exact Or.inr hv2C
        · exact Or.inl h3
      · exact Or.inl (hCdΩ ⟨h, hzEnd⟩)
  have hBase : Ω' ⊆ (K.support D)ᶜ := by
    intro z hz hzK
    change z ∈ K.boundary D 3 ∪ K.spokes D at hzK
    rw [hCeq] at hzK
    have hzC : z ∉ C := hΩ.right.subset_compl hz
    have hzΩ : z ∉ Ω := fun h => Set.disjoint_left.1 hΩ.disjoint h hz
    exact hzC ((hSpokes (hzK.resolve_left hzC)).resolve_left hzΩ)
  have hCover : (K.support D)ᶜ = U₀ ∪ (U₁ ∪ (U ∪ Ω')) := by
    rw [show U₀ ∪ (U₁ ∪ (U ∪ Ω')) = (U₀ ∪ (U₁ ∪ U)) ∪ Ω' by ac_rfl, ← hChild]
    ext z
    constructor
    · intro hz
      change z ∉ K.boundary D 3 ∪ K.spokes D at hz
      rw [hCeq] at hz
      have hoff : z ∈ Cᶜ := fun h => hz (Or.inl h)
      rw [← hΩ.union_eq] at hoff
      exact hoff.imp (fun h => ⟨h, fun hs => hz (Or.inr hs)⟩) id
    · rintro (⟨hz, hnot⟩ | hz)
      · intro h
        change z ∈ K.boundary D 3 ∪ K.spokes D at h
        rw [hCeq] at h
        exact h.elim (hΩ.left.subset_compl hz) hnot
      · exact hBase hz
  let R : K.RegionPartition D := {
    region := ![U₀, U₁, U, Ω']
    cover := hCover
    isRegion := by
      intro i
      fin_cases i
      · have heq : K.boundary D 0 = B₂ ∪ Q := by
          rw [show K.boundary D 0 = e 1 2 ∪ (e 1 3 ∪ e 2 3) from
            K.triangleBoundary_formula D 1 2 3 (by decide) (by decide) (by decide)]
          dsimp [B₂, Q]
          ac_rfl
        exact heq.symm ▸ hU₀
      · have heq : K.boundary D 1 = A₂ ∪ Q := by
          rw [show K.boundary D 1 = e 0 2 ∪ (e 0 3 ∪ e 2 3) from
            K.triangleBoundary_formula D 0 2 3 (by decide) (by decide) (by decide)]
          dsimp [A₂, Q]
          ac_rfl
        exact heq.symm ▸ hU₁
      · exact hUb.symm ▸ hU
      · exact hCeq.symm ▸ hΩ.right }
  exact ⟨R, rfl, hChild⟩

end LabelledFourClique
end NearTriangulations
