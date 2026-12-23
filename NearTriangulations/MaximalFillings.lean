module

public import NearTriangulations.StackDecomposition
public import NearTriangulations.Sufficiency
public import NearTriangulations.TriangleRestriction

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : PlaneDrawing G)

omit [Fintype V] [DecidableEq V] in
theorem disk_eq_of_vertices_eq {s t : Triangle G} (h : s.vertices = t.vertices) :
    D.triangleDisk s = D.triangleDisk t := by
  apply Subset.antisymm <;> apply D.triangleDisk_subset_of_vertices_in_disk
  · intro x hx
    exact Or.inr ((D.vertex_mem_triangleBoundary_iff t).2 (h ▸ hx))
  · intro x hx
    exact Or.inr ((D.vertex_mem_triangleBoundary_iff s).2 (h.symm ▸ hx))

omit [Fintype V] [DecidableEq V] in
theorem vertices_eq_of_disk_eq {s t : Triangle G} (h : D.triangleDisk s = D.triangleDisk t) :
    s.vertices = t.vertices := by
  have hI : D.triangleInside s = D.triangleInside t := by
    rw [← D.interior_triangleDisk, ← D.interior_triangleDisk, h]
  have hB : D.triangleBoundary s = D.triangleBoundary t := by
    rw [← (D.triangle_separates s).frontier_inside, ← (D.triangle_separates t).frontier_inside, hI]
  ext x
  rw [← D.vertex_mem_triangleBoundary_iff, ← D.vertex_mem_triangleBoundary_iff, hB]

def IsMaximalBase (t : Triangle G) : Prop :=
  D.HasApex t ∧
    ∀ s, D.HasApex s → D.triangleDisk t ⊆ D.triangleDisk s → D.triangleDisk s ⊆ D.triangleDisk t

def MaximalBase := {b : Finset V // ∃ t : Triangle G, t.vertexFinset = b ∧ D.IsMaximalBase t}

noncomputable def MaximalBase.triangle (b : D.MaximalBase) : Triangle G :=
  Classical.choose b.property

omit [Fintype V] in
theorem MaximalBase.vertexFinset_eq (b : D.MaximalBase) : (b.triangle D).vertexFinset = b.val :=
  (Classical.choose_spec b.property).1

omit [Fintype V] in
theorem MaximalBase.maximal (b : D.MaximalBase) : D.IsMaximalBase (b.triangle D) :=
  (Classical.choose_spec b.property).2

noncomputable instance : Fintype D.MaximalBase := by
  unfold MaximalBase
  exact Fintype.ofFinite _

theorem exists_maximalBase_cover {t : Triangle G} (ht : D.HasApex t) :
    ∃ b : D.MaximalBase, D.triangleDisk t ⊆ D.triangleDisk (b.triangle D) := by
  classical
  let candidates := {s : Triangle G | D.HasApex s ∧ D.triangleDisk t ⊆ D.triangleDisk s}
  let piece (s : Triangle G) := s.vertexFinset ∪ D.interiorFinset s
  letI : Finite (Triangle G) := finite_triangles
  obtain ⟨s, hs, hMax⟩ := Set.exists_max_image candidates (fun s => (piece s).card)
    (Set.toFinite candidates) ⟨t, ht, Subset.rfl⟩
  have hs' : D.HasApex s ∧ D.triangleDisk t ⊆ D.triangleDisk s := hs
  have hM : D.IsMaximalBase s := by
    refine ⟨hs'.1, ?_⟩
    intro r hr hsr
    have hsub : piece s ⊆ piece r := fun _ hx =>
      (D.mem_piece_iff r).2 (hsr ((D.mem_piece_iff s).1 hx))
    have heq : piece s = piece r := Finset.eq_of_subset_of_card_le hsub
      (hMax r ⟨hr, hs'.2.trans hsr⟩)
    apply D.triangleDisk_subset_of_vertices_in_disk
    intro x hx
    have hxB : x ∈ (r.vertexFinset : Set V) := by simpa using hx
    have hpiece : x ∈ piece r := Finset.mem_union_left _ hxB
    have hx' : x ∈ piece s := heq.symm ▸ hpiece
    exact (D.mem_piece_iff s).1 hx'
  let b : D.MaximalBase := ⟨s.vertexFinset, s, rfl, hM⟩
  have hb : (b.triangle D).vertices = s.vertices := by
    have h : (b.triangle D).vertexFinset = s.vertexFinset := b.vertexFinset_eq D
    simpa only [Triangle.coe_vertexFinset] using congrArg (fun q : Finset V => (q : Set V)) h
  exact ⟨b, (D.disk_eq_of_vertices_eq hb).symm ▸ hs'.2⟩

omit [Fintype V] in
theorem eq_maximalBase_of_disk_subset {a b : D.MaximalBase}
    (h : D.triangleDisk (a.triangle D) ⊆ D.triangleDisk (b.triangle D)) : a = b := by
  have heq := Subset.antisymm h ((a.maximal D).2 _ (b.maximal D).1 h)
  have hv := D.vertices_eq_of_disk_eq heq
  apply Subtype.ext
  rw [← a.vertexFinset_eq D, ← b.vertexFinset_eq D]
  apply Finset.coe_injective
  simpa using hv

theorem maximalBase_no_external_complete (b : D.MaximalBase) {z : V}
    (hz : z ∉ (b.triangle D).vertexFinset ∪ D.interiorFinset (b.triangle D)) :
    ¬∀ ⦃x⦄, x ∈ (b.triangle D).vertexFinset → G.Adj z x := by
  let t := b.triangle D
  intro hAdj
  have hzDisk : D.vertex z ∉ D.triangleDisk t := fun h => hz ((D.mem_piece_iff t).2 h)
  have hzOff : z ∉ t.vertices := fun h => hzDisk (Or.inr ((D.vertex_mem_triangleBoundary_iff t).2 h))
  let K := LabelledFourClique.withApex t z hzOff (fun x hx => hAdj (by
    change x ∈ (t.vertexFinset : Set V)
    simpa using hx))
  have htEq : K.oppositeTriangle 3 = t := LabelledFourClique.withApex_oppositeThree ..
  have hzEq : K.vertex 3 = z := rfl
  obtain ⟨i, hi⟩ := K.exists_apex D
  have hi3 : i ≠ 3 := by
    rintro rfl
    rw [htEq, hzEq] at hi
    exact hzDisk (Or.inl hi)
  let s := K.oppositeTriangle i
  have hs : D.HasApex s := by
    refine ⟨K.vertex i, hi, ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (K.mem_vertices_iff i).1 hx
    exact K.adj hj.symm
  have hsub : D.triangleDisk t ⊆ D.triangleDisk s := by
    apply D.triangleDisk_subset_of_vertex_inside (x := K.vertex i)
    · rw [← htEq]
      exact (K.vertex_mem_oppositeTriangle_iff 3 i).2 hi3
    · exact hi
  have hrev := (b.maximal D).2 s hs hsub
  have hzB := (K.vertex_mem_oppositeTriangle_iff i 3).2 hi3.symm
  rw [hzEq] at hzB
  exact hzDisk (hrev (Or.inr ((D.vertex_mem_triangleBoundary_iff s).2 hzB)))

noncomputable def coreFinset : Finset V :=
  Finset.univ \ Finset.univ.biUnion (fun b : D.MaximalBase => D.interiorFinset (b.triangle D))

@[simp] theorem mem_coreFinset {x : V} :
    x ∈ D.coreFinset ↔ ∀ b : D.MaximalBase, x ∉ D.insideVertices (b.triangle D) := by
  simp [coreFinset]

theorem maximalBase_boundary_in_core (b : D.MaximalBase) :
    (b.triangle D).vertexFinset ⊆ D.coreFinset := by
  intro x hx
  apply D.mem_coreFinset.2
  intro a hxa
  have hxB : x ∈ (b.triangle D).vertices := by
    simpa using (show x ∈ ((b.triangle D).vertexFinset : Set V) from hx)
  have hEq := D.eq_maximalBase_of_disk_subset (D.triangleDisk_subset_of_vertex_inside hxB hxa)
  subst a
  exact (show D.vertex x ∈ D.triangleInside (b.triangle D) from hxa).1
    ((D.vertex_mem_triangleBoundary_iff _).2 hxB)

omit [Fintype V] in
theorem maximalBase_interiors_disjoint {a b : D.MaximalBase} (hne : a ≠ b) :
    Disjoint (D.triangleInside (a.triangle D)) (D.triangleInside (b.triangle D)) := by
  rcases D.triangleDisks_laminar (a.triangle D) (b.triangle D) with h | h | h
  · exact (hne (D.eq_maximalBase_of_disk_subset h)).elim
  · exact (hne (D.eq_maximalBase_of_disk_subset h).symm).elim
  · exact h

/-- The vertices outside the maximal base interiors induce a four-clique-free graph. -/
theorem core_cliqueFree_four : (G.induce (D.coreFinset : Set V)).CliqueFree 4 := by
  classical
  intro s hs
  let e := Function.Embedding.subtype (fun x : V => x ∈ (D.coreFinset : Set V))
  let L : FourClique G := ⟨s.map e, ⟨by
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (show x ∈ s.map e from hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (show y ∈ s.map e from hy)
    exact hs.isClique ha hb (fun he => hne (congrArg e he)),
    by simpa using hs.card_eq⟩⟩
  let K := LabelledFourClique.ofFourClique L
  obtain ⟨i, hi⟩ := K.exists_apex D
  have hApex : D.HasApex (K.oppositeTriangle i) := by
    refine ⟨K.vertex i, hi, ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (K.mem_vertices_iff i).1 hx
    exact K.adj hj.symm
  obtain ⟨b, hb⟩ := D.exists_maximalBase_cover hApex
  have hiMap : K.vertex i ∈ s.map e := LabelledFourClique.ofFourClique_vertex_mem L i
  obtain ⟨x, _, hEq⟩ := Finset.mem_map.1 hiMap
  change (x : V) = K.vertex i at hEq
  exact D.mem_coreFinset.1 x.property b (hEq.symm ▸ D.triangleInside_subset_of_disk_subset hb hi)

/-- Lemma 4.3 supplies the structural inputs to the six-level orientation. -/
noncomputable def coreWithFillings (μ : DiagonalSystem G) (hD : D.IsNearTriangulation) :
    CoreWithFillings G (Fintype.card D.MaximalBase) := by
  classical
  let enum := (Fintype.equivFin D.MaximalBase).symm
  refine
    { core := D.coreFinset
      boundary := fun i => ((enum i).triangle D).vertexFinset
      interior := fun i => D.interiorFinset ((enum i).triangle D)
      boundary_subset := fun i => D.maximalBase_boundary_in_core (enum i)
      interior_disjoint_core := ?_
      interiors_disjoint := ?_
      boundaries_distinct := ?_
      cover := ?_
      stacked := fun i => D.stackedFilling_of_hasApex μ hD _ ((enum i).maximal D).1
      separated := ?_
      noExternalComplete := fun i _ hz => D.maximalBase_no_external_complete (enum i) hz }
  · intro i
    exact Finset.disjoint_left.2 (fun _ hx hxC =>
      D.mem_coreFinset.1 hxC (enum i) ((D.mem_interiorFinset _).1 hx))
  · intro i j hne
    apply Finset.disjoint_left.2
    intro x hx hy
    exact Set.disjoint_left.1 (D.maximalBase_interiors_disjoint (enum.injective.ne hne))
      ((D.mem_interiorFinset _).1 hx) ((D.mem_interiorFinset _).1 hy)
  · intro i j hne hEq
    apply hne
    apply enum.injective
    apply Subtype.ext
    rw [← (enum i).vertexFinset_eq D, ← (enum j).vertexFinset_eq D]
    exact hEq
  · intro x
    by_cases hx : x ∈ D.coreFinset
    · exact Or.inl hx
    · right
      obtain ⟨b, hb⟩ : ∃ b : D.MaximalBase, x ∈ D.insideVertices (b.triangle D) := by
        simpa using (show ¬∀ b : D.MaximalBase, x ∉ D.insideVertices (b.triangle D) from fun h =>
          hx (D.mem_coreFinset.2 h))
      obtain ⟨i, rfl⟩ := enum.surjective b
      exact ⟨i, (D.mem_interiorFinset _).2 hb⟩
  · intro i x y hx hy
    apply D.not_adj_triangleInside_triangleOutside _ ((D.mem_interiorFinset _).1 hx)
    rw [D.triangleOutside_eq_compl_disk]
    exact fun h => hy ((D.mem_piece_iff _).2 h)

end PlaneDrawing
end NearTriangulations
