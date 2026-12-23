module

public import NearTriangulations.PlanarCore
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set Bornology

variable {V : Type*} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G)

theorem exists_open_edge_on_bounded_face {p : PlanePoint} (hp : p ∉ D.support)
    (hBounded : IsBounded (D.faceAt p)) :
    ∃ (a b : V) (hab : G.Adj a b) (z : PlanePoint), z ∈ (D.edge a b hab).openImage ∧
      z ∈ frontier (D.faceAt p) := by
  have hF : frontier (D.faceAt p) ⊆ D.support := by
    intro z hz
    by_contra hOff
    have hz' : z ∈ closure (D.faceAt p) \ D.faceAt p := (D.isOpen_faceAt p).frontier_eq ▸ hz
    obtain ⟨q, hqz, hqp⟩ := mem_closure_iff.1 hz'.1 _ (D.isOpen_faceAt z) (mem_connectedComponentIn hOff)
    have hEq : D.faceAt p = D.faceAt z :=
      (connectedComponentIn_eq hqp).trans (connectedComponentIn_eq hqz).symm
    exact hz'.2 (hEq.symm ▸ mem_connectedComponentIn hOff)
  have hNot : ¬frontier (D.faceAt p) ⊆ range D.vertex := by
    intro hVertices
    have hRank : 1 < Module.rank ℝ PlanePoint := by
      change 1 < Module.rank ℝ (ℝ × ℝ)
      rw [rank_prod', Module.rank_self]
      norm_num
    let P := (range D.vertex)ᶜ
    have hP : IsConnected P :=
      (Set.finite_range D.vertex).countable.isConnected_compl_of_one_lt_rank hRank
    have hpP : p ∈ P := fun h => hp (Or.inl h)
    have hsub : P ⊆ (frontier (D.faceAt p))ᶜ := Set.compl_subset_compl.2 hVertices
    have hC := hP.isPreconnected.subset_connectedComponentIn hpP hsub
    rw [D.face_eq_component_compl_frontier hp rfl] at hC
    have hAll : IsBounded (P ∪ range D.vertex) :=
      (hBounded.subset hC).union (Set.finite_range D.vertex).isBounded
    exact NormedSpace.unbounded_univ ℝ PlanePoint ((Set.compl_union_self (range D.vertex)) ▸ hAll)
  obtain ⟨z, hzF, hzOff⟩ := Set.not_subset.1 hNot
  obtain hVertex | ⟨a, b, hab, hz⟩ := hF hzF
  · exact (hzOff hVertex).elim
  · exact ⟨a, b, hab, z, ⟨hz, by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => hzOff ⟨a, h.symm⟩, fun h => hzOff ⟨b, h.symm⟩⟩⟩, hzF⟩

/-- The bounded faces of a side of a cut, joined to the rest at at most one vertex,
are bounded triangular faces of the original drawing. -/
theorem isNearTriangulation_induce_of_subsingleton_boundary (hD : D.IsNearTriangulation)
    (s : Set V) (hCut : {x ∈ s | ∃ y ∉ s, G.Adj x y}.Subsingleton) :
    (D.induce s).IsNearTriangulation := by
  let E := D.induce s
  intro p hp hBounded
  obtain ⟨a, b, hab, z, hz, hzF⟩ := E.exists_open_edge_on_bounded_face hp hBounded
  have hab' : G.Adj (a : V) (b : V) := hab
  have hz' : z ∈ (D.edge _ _ hab').openImage := hz
  obtain ⟨U, hU, hzU, hLocal⟩ := D.open_edge_isolated_from_others hab' hz'
  have hzCl : z ∈ closure (E.faceAt p \ D.support) := by
    apply mem_closure_iff.2
    intro W hW hzW
    obtain ⟨q, hqWU, hqF⟩ :=
      mem_closure_iff.1 (frontier_subset_closure hzF) (W ∩ U) (hW.inter hU) ⟨hzW, hzU⟩
    refine ⟨q, hqWU.1, hqF, fun hDq => ?_⟩
    have hE : q ∈ E.support := Or.inr ⟨a, b, hab, hLocal ⟨hqWU.2, hDq⟩⟩
    exact connectedComponentIn_subset _ _ hqF hE
  let Candidates := {t : Triangle G // D.triangleInside t ⊆ E.faceAt p}
  letI : Finite (Triangle G) := finite_triangles
  have hCover : E.faceAt p \ D.support ⊆ ⋃ t : Candidates, D.triangleDisk t.val := by
    rintro q ⟨hqE, hqD⟩
    have hFsub : D.faceAt q ⊆ E.faceAt p := by
      have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hqD)
        (show D.faceAt q ⊆ E.supportᶜ from (connectedComponentIn_subset _ _).trans
          (Set.compl_subset_compl.2 (D.support_induce_subset s)))
      have heq : E.faceAt p = E.faceAt q := connectedComponentIn_eq hqE
      rwa [heq]
    have hqBounded := hBounded.subset hFsub
    obtain ⟨t, ht⟩ := D.bounded_face_has_triangle hD hqD hqBounded
    have hEq := D.face_eq_triangleInside_of_frontier hqD hqBounded t ht
    exact mem_iUnion.2 ⟨⟨t, hEq ▸ hFsub⟩, Or.inl (hEq ▸ mem_connectedComponentIn hqD)⟩
  have hClosed : IsClosed (⋃ t : Candidates, D.triangleDisk t.val) :=
    isClosed_iUnion_of_finite fun t => D.closure_triangleInside t.val ▸ isClosed_closure
  obtain ⟨⟨t, ht⟩, hzDisk⟩ := mem_iUnion.1 (closure_minimal hCover hClosed hzCl)
  have hzB := hzDisk.resolve_left fun hzI =>
    ((E.isOpen_faceAt p).frontier_eq ▸ hzF : z ∈ closure (E.faceAt p) \ E.faceAt p).2 (ht hzI)
  have haT : (a : V) ∈ t.vertices := by
    by_contra hn
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary t hab' (Or.inl hn)) hz' hzB
  have hbT : (b : V) ∈ t.vertices := by
    by_contra hn
    exact Set.disjoint_left.1 (D.open_edge_disjoint_triangleBoundary t hab' (Or.inr hn)) hz' hzB
  have hts : t.vertices ⊆ s := by
    intro x hx
    by_contra hn
    have hxa : x ≠ (a : V) := fun he => hn (he.symm ▸ a.property)
    have hxb : x ≠ (b : V) := fun he => hn (he.symm ▸ b.property)
    have hax := t.isClique haT hx hxa.symm
    have hbx := t.isClique hbT hx hxb.symm
    exact hab'.ne (hCut ⟨a.property, x, hn, hax⟩ ⟨b.property, x, hn, hbx⟩)
  let t' := t.induce s hts
  have hB : D.triangleBoundary t ⊆ E.support := E.triangleBoundary_subset_support t'
  obtain ⟨q, hq⟩ := (D.triangle_separates t).isConnected_inside.nonempty
  have hFree : E.faceAt p ⊆ (D.triangleBoundary t)ᶜ :=
    (connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hB)
  have heq : E.faceAt p = D.triangleInside t := by
    refine Set.Subset.antisymm ?_ ht
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn (ht hq) hFree
    rwa [D.component_eq_triangleInside t hq] at h
  have hF : frontier (E.faceAt p) = D.triangleBoundary t :=
    heq.symm ▸ (D.triangle_separates t).frontier_inside
  exact ⟨t'.a, t'.b, t'.c, t'.ab, t'.bc, t'.ca, hF⟩

end PlaneDrawing
end NearTriangulations
