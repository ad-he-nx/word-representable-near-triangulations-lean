module

public import NearTriangulations.TriangleSeparation
public import Schoenflies.Subarc
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set Bornology

variable {V : Type*} {G : SimpleGraph V}

def Triangle.vertices (t : Triangle G) : Set V := {t.a, t.b, t.c}

theorem Triangle.isClique (t : Triangle G) : G.IsClique t.vertices := by
  intro v hv w hw hne
  simp only [vertices, mem_insert_iff, mem_singleton_iff] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact t.ab | exact t.bc | exact t.ca |
      exact t.ab.symm | exact t.bc.symm | exact t.ca.symm

def EdgeArc.openImage {p q : PlanePoint} (arc : EdgeArc p q) : Set PlanePoint :=
  arc.image \ {p, q}

private theorem EdgeArc.image_coordinates_openImage {p q : PlanePoint} (arc : EdgeArc p q) :
    planeCoordinates '' arc.openImage =
      planeCoordinates '' arc.image \ {planeCoordinates p, planeCoordinates q} := by
  rw [openImage, Set.image_sdiff planeCoordinates.injective, Set.image_pair]

theorem EdgeArc.isConnected_openImage {p q : PlanePoint} (arc : EdgeArc p q) :
    IsConnected arc.openImage := by
  apply planeCoordinates.toHomeomorph.isConnected_image.1
  change IsConnected (planeCoordinates '' arc.openImage)
  rw [arc.image_coordinates_openImage]
  exact arc.image_coordinates_isArcBetween.isConnected_diff

theorem EdgeArc.image_subset_closure_openImage {p q : PlanePoint} (arc : EdgeArc p q) :
    arc.image ⊆ closure arc.openImage := by
  have endpoint (x : PlanePoint)
      (hx : planeCoordinates x ∈ closure (planeCoordinates '' arc.image \
        {planeCoordinates p, planeCoordinates q})) : x ∈ closure arc.openImage := by
    rw [← arc.image_coordinates_openImage] at hx
    change planeCoordinates.toHomeomorph x ∈ closure (planeCoordinates.toHomeomorph '' arc.openImage) at hx
    rw [← planeCoordinates.toHomeomorph.image_closure] at hx
    exact planeCoordinates.injective.mem_set_image.1 hx
  intro x hx
  by_cases hp : x = p
  · subst x
    exact endpoint p arc.image_coordinates_isArcBetween.left_mem_closure_diff
  by_cases hq : x = q
  · subst x
    exact endpoint q arc.image_coordinates_isArcBetween.right_mem_closure_diff
  exact subset_closure ⟨hx, by simp [hp, hq]⟩

namespace PlaneDrawing

variable (D : PlaneDrawing G)

def triangleDisk (t : Triangle G) : Set PlanePoint :=
  D.triangleInside t ∪ D.triangleBoundary t

theorem closure_triangleInside (t : Triangle G) : closure (D.triangleInside t) = D.triangleDisk t := by
  rw [closure_eq_self_union_frontier, (D.triangle_separates t).frontier_inside, triangleDisk]

theorem triangleOutside_eq_compl_disk (t : Triangle G) : D.triangleOutside t = (D.triangleDisk t)ᶜ := by
  ext x
  have h := D.triangleInside_union_triangleOutside t
  constructor
  · intro hx hxD
    rcases hxD with hxI | hxB
    · exact Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside t) hxI hx
    · exact hx.1 hxB
  · intro hx
    have hxB : x ∈ (D.triangleBoundary t)ᶜ := fun hB => hx (Or.inr hB)
    rw [← h] at hxB
    exact hxB.resolve_left (fun hI => hx (Or.inl hI))

theorem closure_triangleOutside (t : Triangle G) :
    closure (D.triangleOutside t) = (D.triangleInside t)ᶜ := by
  rw [closure_eq_self_union_frontier, (D.triangle_separates t).frontier_outside]
  ext x
  have h := D.triangleInside_union_triangleOutside t
  constructor
  · rintro (hx | hx) hI
    · exact Set.disjoint_left.1 (D.disjoint_triangleInside_triangleOutside t) hI hx
    · exact hI.1 hx
  · intro hx
    by_cases hxB : x ∈ D.triangleBoundary t
    · exact Or.inr hxB
    · have hxB' : x ∈ (D.triangleBoundary t)ᶜ := hxB
      rw [← h] at hxB'
      exact Or.inl (hxB'.resolve_left hx)

theorem interior_triangleDisk (t : Triangle G) :
    interior (D.triangleDisk t) = D.triangleInside t := by
  apply compl_injective
  rw [← closure_compl, ← D.triangleOutside_eq_compl_disk, D.closure_triangleOutside]

theorem triangleInside_subset_of_disk_subset {s t : Triangle G}
    (h : D.triangleDisk s ⊆ D.triangleDisk t) :
    D.triangleInside s ⊆ D.triangleInside t := by
  simpa only [D.interior_triangleDisk] using interior_mono h

theorem vertex_mem_triangleBoundary_iff (t : Triangle G) {x : V} :
    D.vertex x ∈ D.triangleBoundary t ↔ x ∈ t.vertices := by
  unfold triangleBoundary Triangle.vertices
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((hx | hx) | hx)
    · rcases D.vertex_on_edge t.a t.b t.ab x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (D.vertex_on_edge t.b t.c t.bc x hx)
    · rcases D.vertex_on_edge t.c t.a t.ca x hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl (D.edge _ _ t.ab).start_mem_image)
    · exact Or.inl (Or.inr (D.edge _ _ t.bc).start_mem_image)
    · exact Or.inr (D.edge _ _ t.ca).start_mem_image

theorem triangleBoundary_subset_support (t : Triangle G) : D.triangleBoundary t ⊆ D.support := by
  intro p hp
  rcases hp with (hp | hp) | hp
  · exact Or.inr ⟨t.a, t.b, t.ab, hp⟩
  · exact Or.inr ⟨t.b, t.c, t.bc, hp⟩
  · exact Or.inr ⟨t.c, t.a, t.ca, hp⟩

theorem edge_image_subset_triangleBoundary (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) : (D.edge x y hxy).image ⊆ D.triangleBoundary t := by
  simp only [Triangle.vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  intro p hp
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy.ne rfl).elim
  · exact Or.inl (Or.inl hp)
  · rw [D.reverse_image _ _ hxy] at hp
    exact Or.inr hp
  · rw [D.reverse_image _ _ hxy] at hp
    exact Or.inl (Or.inl hp)
  · exact (hxy.ne rfl).elim
  · exact Or.inl (Or.inr hp)
  · exact Or.inr hp
  · rw [D.reverse_image _ _ hxy] at hp
    exact Or.inl (Or.inr hp)
  · exact (hxy.ne rfl).elim

theorem open_edge_disjoint_triangleBoundary (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hoff : x ∉ t.vertices ∨ y ∉ t.vertices) :
    Disjoint (D.edge x y hxy).openImage (D.triangleBoundary t) := by
  refine Set.disjoint_left.2 fun p hp hT => ?_
  have no_meeting {u v : V} (huv : G.Adj u v) (hu : u ∈ t.vertices) (hv : v ∈ t.vertices)
      (hP : p ∈ (D.edge u v huv).image) : False := by
    have hne : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hoff.resolve_left (not_not.2 hu)) hv
      · exact (hoff.resolve_left (not_not.2 hv)) hu
    obtain ⟨w, hw, _, rfl⟩ := D.edge_intersection x y u v hxy huv hne p hp.1 hP
    rcases hw with rfl | rfl <;> exact hp.2 (by simp)
  rcases hT with (hT | hT) | hT
  · exact no_meeting t.ab (by simp [Triangle.vertices]) (by simp [Triangle.vertices]) hT
  · exact no_meeting t.bc (by simp [Triangle.vertices]) (by simp [Triangle.vertices]) hT
  · exact no_meeting t.ca (by simp [Triangle.vertices]) (by simp [Triangle.vertices]) hT

theorem preconnected_subset_triangle_side (t : Triangle G) {s : Set PlanePoint}
    (hconn : IsPreconnected s) (hsub : s ⊆ (D.triangleBoundary t)ᶜ) :
    s ⊆ D.triangleInside t ∨ s ⊆ D.triangleOutside t := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Or.inl (Set.empty_subset _)
  · have hP := hsub hp
    rw [← D.triangleInside_union_triangleOutside t] at hP
    have hcomp := hconn.subset_connectedComponentIn hp hsub
    rcases hP with hi | ho
    · exact Or.inl ((D.component_eq_triangleInside t hi) ▸ hcomp)
    · exact Or.inr ((D.component_eq_triangleOutside t ho) ▸ hcomp)

theorem edge_image_subsets_closed_side (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hoff : x ∉ t.vertices ∨ y ∉ t.vertices) :
    (D.edge x y hxy).image ⊆ D.triangleDisk t ∨
      (D.edge x y hxy).image ⊆ (D.triangleInside t)ᶜ := by
  let e := D.edge x y hxy
  have hsub : e.openImage ⊆ (D.triangleBoundary t)ᶜ :=
    fun _ hp => Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary t hxy hoff) hp
  rcases D.preconnected_subset_triangle_side t e.isConnected_openImage.isPreconnected hsub with hi | ho
  · exact Or.inl (e.image_subset_closure_openImage.trans ((closure_mono hi).trans_eq (D.closure_triangleInside t)))
  · exact Or.inr (e.image_subset_closure_openImage.trans ((closure_mono ho).trans_eq (D.closure_triangleOutside t)))

theorem edge_image_subset_triangleDisk (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hx : D.vertex x ∈ D.triangleDisk t) (hy : D.vertex y ∈ D.triangleDisk t) :
    (D.edge x y hxy).image ⊆ D.triangleDisk t := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hoff : x ∉ t.vertices := fun h => hx.1 ((D.vertex_mem_triangleBoundary_iff t).2 h)
    exact (D.edge_image_subsets_closed_side t hxy (Or.inl hoff)).resolve_right
      (fun h => h (D.edge _ _ hxy).start_mem_image hx)
  · have hoff : x ∉ t.vertices := fun h => hx.1 ((D.vertex_mem_triangleBoundary_iff t).2 h)
    exact (D.edge_image_subsets_closed_side t hxy (Or.inl hoff)).resolve_right
      (fun h => h (D.edge _ _ hxy).start_mem_image hx)
  · have hoff : y ∉ t.vertices := fun h => hy.1 ((D.vertex_mem_triangleBoundary_iff t).2 h)
    exact (D.edge_image_subsets_closed_side t hxy (Or.inr hoff)).resolve_right
      (fun h => h (D.edge _ _ hxy).finish_mem_image hy)
  · exact (D.edge_image_subset_triangleBoundary t hxy ((D.vertex_mem_triangleBoundary_iff t).1 hx)
      ((D.vertex_mem_triangleBoundary_iff t).1 hy)).trans Set.subset_union_right

theorem edge_image_avoids_triangleInside (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hx : D.vertex x ∉ D.triangleInside t) (hy : D.vertex y ∉ D.triangleInside t) :
    (D.edge x y hxy).image ⊆ (D.triangleInside t)ᶜ := by
  by_cases hxV : x ∈ t.vertices
  · by_cases hyV : y ∈ t.vertices
    · exact fun _ hp hpI => hpI.1 (D.edge_image_subset_triangleBoundary t hxy hxV hyV hp)
    · have hyD : D.vertex y ∉ D.triangleDisk t := by
        rintro (h | h)
        · exact hy h
        · exact hyV ((D.vertex_mem_triangleBoundary_iff t).1 h)
      exact (D.edge_image_subsets_closed_side t hxy (Or.inr hyV)).resolve_left
        (fun h => hyD (h (D.edge _ _ hxy).finish_mem_image))
  · have hxD : D.vertex x ∉ D.triangleDisk t := by
      rintro (h | h)
      · exact hx h
      · exact hxV ((D.vertex_mem_triangleBoundary_iff t).1 h)
    exact (D.edge_image_subsets_closed_side t hxy (Or.inl hxV)).resolve_left
      (fun h => hxD (h (D.edge _ _ hxy).start_mem_image))

theorem open_edge_inside_of_endpoint_inside (t : Triangle G) {x y : V} (hxy : G.Adj x y)
    (hEnd : D.vertex x ∈ D.triangleInside t ∨ D.vertex y ∈ D.triangleInside t) :
    (D.edge x y hxy).openImage ⊆ D.triangleInside t := by
  have off {v : V} (hv : D.vertex v ∈ D.triangleInside t) : v ∉ t.vertices :=
    fun h => hv.1 ((D.vertex_mem_triangleBoundary_iff t).2 h)
  let e := D.edge x y hxy
  have hd := D.open_edge_disjoint_triangleBoundary t hxy (hEnd.imp off off)
  have hsub : e.openImage ⊆ (D.triangleBoundary t)ᶜ :=
    fun _ hp => Set.disjoint_left.1 hd hp
  refine (D.preconnected_subset_triangle_side t e.isConnected_openImage.isPreconnected hsub).resolve_right ?_
  intro ho
  have h := e.image_subset_closure_openImage.trans ((closure_mono ho).trans_eq (D.closure_triangleOutside t))
  rcases hEnd with hx | hy
  · exact h e.start_mem_image hx
  · exact h e.finish_mem_image hy

theorem triangleDisk_subset_of_boundary_subset {s t : Triangle G}
    (h : D.triangleBoundary s ⊆ D.triangleDisk t) : D.triangleDisk s ⊆ D.triangleDisk t := by
  have ho : D.triangleOutside t ⊆ (D.triangleBoundary s)ᶜ := by
    rw [D.triangleOutside_eq_compl_disk]
    exact Set.compl_subset_compl.2 h
  have hs := D.preconnected_subset_triangle_side s (D.triangle_separates t).isConnected_outside.isPreconnected ho
  have hout := hs.resolve_left (fun hi => (D.triangle_separates t).not_isBounded_outside
    ((D.triangle_separates s).isBounded_inside.subset hi))
  rw [D.triangleOutside_eq_compl_disk t, D.triangleOutside_eq_compl_disk s] at hout
  exact Set.compl_subset_compl.1 hout

theorem triangleDisk_subset_of_vertices_in_disk {s t : Triangle G}
    (h : ∀ ⦃v⦄, v ∈ s.vertices → D.vertex v ∈ D.triangleDisk t) :
    D.triangleDisk s ⊆ D.triangleDisk t := by
  have ha := h (show s.a ∈ s.vertices by simp [Triangle.vertices])
  have hb := h (show s.b ∈ s.vertices by simp [Triangle.vertices])
  have hc := h (show s.c ∈ s.vertices by simp [Triangle.vertices])
  apply D.triangleDisk_subset_of_boundary_subset
  rintro p ((hp | hp) | hp)
  · exact D.edge_image_subset_triangleDisk t s.ab ha hb hp
  · exact D.edge_image_subset_triangleDisk t s.bc hb hc hp
  · exact D.edge_image_subset_triangleDisk t s.ca hc ha hp

theorem triangleDisk_subset_of_vertex_inside {s t : Triangle G} {x : V}
    (hx : x ∈ s.vertices) (hI : D.vertex x ∈ D.triangleInside t) :
    D.triangleDisk s ⊆ D.triangleDisk t := by
  apply D.triangleDisk_subset_of_vertices_in_disk
  intro y hy
  by_contra hOutside
  have ho : D.vertex y ∈ D.triangleOutside t := by rwa [D.triangleOutside_eq_compl_disk]
  have hne : x ≠ y := fun e => hOutside (Or.inl (e ▸ hI))
  exact D.not_adj_triangleInside_triangleOutside t hI ho (s.isClique hx hy hne)

/-- Closed triangle disks in a plane drawing are nested or have disjoint interiors. -/
theorem triangleDisks_laminar (s t : Triangle G) :
    D.triangleDisk s ⊆ D.triangleDisk t ∨ D.triangleDisk t ⊆ D.triangleDisk s ∨
      Disjoint (D.triangleInside s) (D.triangleInside t) := by
  by_cases h : ∃ x ∈ s.vertices, D.vertex x ∈ D.triangleInside t
  · obtain ⟨x, hx, hI⟩ := h
    exact Or.inl (D.triangleDisk_subset_of_vertex_inside hx hI)
  have hnot {x : V} (hx : x ∈ s.vertices) : D.vertex x ∉ D.triangleInside t :=
    fun hI => h ⟨x, hx, hI⟩
  have ha := hnot (show s.a ∈ s.vertices by simp [Triangle.vertices])
  have hb := hnot (show s.b ∈ s.vertices by simp [Triangle.vertices])
  have hc := hnot (show s.c ∈ s.vertices by simp [Triangle.vertices])
  have hside : D.triangleInside t ⊆ (D.triangleBoundary s)ᶜ := by
    intro p hp hB
    rcases hB with (hB | hB) | hB
    · exact D.edge_image_avoids_triangleInside t s.ab ha hb hB hp
    · exact D.edge_image_avoids_triangleInside t s.bc hb hc hB hp
    · exact D.edge_image_avoids_triangleInside t s.ca hc ha hB hp
  rcases D.preconnected_subset_triangle_side s (D.triangle_separates t).isConnected_inside.isPreconnected hside with hI | hO
  · exact Or.inr (Or.inl (by simpa only [D.closure_triangleInside] using closure_mono hI))
  · exact Or.inr (Or.inr ((D.disjoint_triangleInside_triangleOutside s).mono_right hO))

end PlaneDrawing
end NearTriangulations
