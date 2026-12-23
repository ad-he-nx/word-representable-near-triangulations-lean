module

public import NearTriangulations.CycleDrawings
public import NearTriangulations.JordanDisks
public import NearTriangulations.WalkWeights
public import NearTriangulations.PlanarStacks

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace PlaneDrawing

open Set SimpleGraph

variable {V M : Type*} {G : SimpleGraph V} (D : PlaneDrawing G)

private def trianglesInside (C : Set PlanePoint) : Set (Triangle G) :=
  {t | D.triangleInside t ⊆ curveInside C}

private theorem trianglesInside_strict [Finite V] {C C' : Set PlanePoint}
    (hC : JordanRegion C) (hC' : JordanRegion C') (hsub : C' ⊆ curveDisk C)
    {t : Triangle G} (ht : D.triangleInside t ⊆ curveInside C)
    {z : PlanePoint} (hz : z ∈ C) (hz' : z ∉ C') (hzt : z ∈ D.triangleBoundary t) :
    (D.trianglesInside C').ncard < (D.trianglesInside C).ncard := by
  letI : Finite (Triangle G) := finite_triangles
  have hInside := hC.inside_subset_of_disk_subset hC' (hC.disk_subset_of_boundary_subset hC' hsub)
  apply Set.ncard_lt_ncard (ht := Set.toFinite _)
  refine Set.ssubset_iff_exists.2 ⟨fun _ hs => hs.trans hInside, t, ht, ?_⟩
  intro ht'
  have hzCl : z ∈ closure (D.triangleInside t) := by
    rw [D.closure_triangleInside]
    exact Or.inr hzt
  have hzDisk : z ∈ curveDisk C' := hC'.closure_inside ▸ closure_mono ht' hzCl
  exact hzDisk.elim (fun h => (hInside h).1 hz) hz'

private theorem exists_third_of_edge {t : Triangle G} {a b : V}
    (ha : a ∈ t.vertices) (hb : b ∈ t.vertices) (hab : G.Adj a b) :
    ∃ c ∈ t.vertices, c ≠ a ∧ c ≠ b ∧ G.Adj a c ∧ G.Adj c b := by
  classical
  have hCard : ({a, b} : Finset V).card < t.vertexFinset.card := by
    rw [Finset.card_pair hab.ne, t.isNClique.card_eq]
    decide
  obtain ⟨c, hc, hcOff⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  have hc' : c ∈ t.vertices := by simpa using (show c ∈ (t.vertexFinset : Set V) from hc)
  have hca : c ≠ a := fun h => hcOff (by simp [h])
  have hcb : c ≠ b := fun h => hcOff (by simp [h])
  exact ⟨c, hc', hca, hcb, t.isClique ha hc' hca.symm, t.isClique hc' hb hcb⟩

/-- If edge weights cancel on reverse edges and respect each triangle, the product on
every simple cycle of a near-triangulation is the identity. -/
theorem cycle_weight_eq_one [Finite V] [Monoid M] (hD : D.IsNearTriangulation) (w : V → V → M)
    (hInv : ∀ ⦃a b⦄, G.Adj a b → w a b * w b a = 1)
    (hTriangle : ∀ ⦃a b c⦄, G.Adj a b → G.Adj a c → G.Adj c b → w a b = w a c * w c b)
    {a : V} (p : G.Walk a a) (hp : p.IsCycle) : walkWeight w p = 1 := by
  classical
  have main (n : ℕ) : ∀ (a : V) (p : G.Walk a a), p.IsCycle →
      (D.trianglesInside (D.walkImage p)).ncard = n → walkWeight w p = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a p hp hCount
      cases p with
      | nil => rfl
      | @cons a b _ hab p =>
        let C := D.walkImage (p.cons hab)
        have hC := jordanRegion (D.image_walkImage_isJordanCurve hp)
        have hCeq : C = (D.edge a b hab).image ∪ D.walkImage p := D.walkImage_cons hab p
        have ⟨hPath, hNoEdge⟩ := (Walk.cons_isCycle_iff p hab).1 hp
        obtain ⟨z, hz⟩ := (D.edge a b hab).isConnected_openImage.nonempty
        have hzC : z ∈ C := by rw [hCeq]; exact Or.inl hz.1
        have he : (D.edge a b hab).image ⊆ C := by rw [hCeq]; exact subset_union_left
        obtain ⟨t, ha, hb, ht, hzt⟩ := D.exists_inside_face_at_open_edge hD hC
          (D.walkImage_subset_support _) hab he hz
        obtain ⟨c, hc, hca, hcb, hac, hcbAdj⟩ := exists_third_of_edge ha hb hab
        have hT : D.triangleBoundary t ⊆ curveDisk C := by
          rw [← hC.closure_inside]
          apply (show D.triangleBoundary t ⊆ closure (D.triangleInside t) from by
            rw [D.closure_triangleInside]
            exact subset_union_right).trans (closure_mono ht)
        have hAC : (D.edge a c hac).image ⊆ curveDisk C :=
          (D.edge_image_subset_triangleBoundary t hac ha hc).trans hT
        have hCB : (D.edge c b hcbAdj).image ⊆ curveDisk C :=
          (D.edge_image_subset_triangleBoundary t hcbAdj hc hb).trans hT
        have hTail : D.walkImage p ⊆ curveDisk C := by
          apply (show D.walkImage p ⊆ C by rw [hCeq]; exact subset_union_right).trans
          exact subset_union_right
        have hNotAC : s(a, b) ≠ s(a, c) := by
          rw [Ne, Sym2.eq, Sym2.rel_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hcb h.symm
          · exact hca h.symm
        have hNotCB : s(a, b) ≠ s(c, b) := by
          rw [Ne, Sym2.eq, Sym2.rel_iff]
          rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact hca h.symm
          · exact hcb h.symm
        have smaller {v : V} (q : G.Walk v v) (hq : q.tail.IsPath)
            (hImg : D.walkImage q ⊆ curveDisk C) (hMiss : s(a, b) ∉ q.edges) :
            walkWeight w q = 1 := by
          by_cases hLen : q.length < 3
          · exact walkWeight_eq_one_of_short w hInv q hLen
          have hCycle := Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨hq, by omega⟩
          have hJ := jordanRegion (D.image_walkImage_isJordanCurve hCycle)
          have hz' : z ∉ D.walkImage q := Set.disjoint_left.1 (D.open_edge_disjoint_walkImage hab hMiss) hz
          have hlt := D.trianglesInside_strict hC hJ hImg ht hzC hz' hzt
          exact ih _ (hCount ▸ hlt) v q hCycle rfl
        by_cases hcp : c ∈ p.support
        · let l := p.takeUntil c hcp
          let r := p.dropUntil c hcp
          have hSplit : l.append r = p := p.take_spec hcp
          have hl : l.edges ⊆ p.edges := by
            rw [← hSplit, Walk.edges_append]
            exact List.subset_append_left _ _
          have hr : r.edges ⊆ p.edges := by
            rw [← hSplit, Walk.edges_append]
            exact List.subset_append_right _ _
          have hLeft : walkWeight w (l.cons hcbAdj) = 1 := by
            apply smaller
            · simpa using hPath.takeUntil hcp
            · rw [D.walkImage_cons hcbAdj]
              exact union_subset hCB ((D.walkImage_mono_edges hl).trans hTail)
            · simp only [Walk.edges_cons, List.mem_cons, not_or]
              exact ⟨hNotCB, fun h => hNoEdge (hl h)⟩
          have hRight : walkWeight w (r.cons hac) = 1 := by
            apply smaller
            · simpa using hPath.dropUntil hcp
            · rw [D.walkImage_cons hac]
              exact union_subset hAC ((D.walkImage_mono_edges hr).trans hTail)
            · simp only [Walk.edges_cons, List.mem_cons, not_or]
              exact ⟨hNotAC, fun h => hNoEdge (hr h)⟩
          simp only [walkWeight_cons] at hLeft hRight ⊢
          rw [hTriangle hab hac hcbAdj, ← hSplit, walkWeight_append]
          calc
            (w a c * w c b) * (walkWeight w l * walkWeight w r) =
                w a c * ((w c b * walkWeight w l) * walkWeight w r) := by simp [mul_assoc]
            _ = 1 := by rw [hLeft, one_mul, hRight]
        · let q := (p.cons hcbAdj).cons hac
          have hNew : walkWeight w q = 1 := by
            apply smaller
            · simpa [q] using (hPath.cons hcp (h := hcbAdj))
            · simp only [q, D.walkImage_cons]
              exact union_subset hAC (union_subset hCB hTail)
            · simp only [q, Walk.edges_cons, List.mem_cons, not_or]
              exact ⟨hNotAC, hNotCB, hNoEdge⟩
          simpa only [q, walkWeight_cons, hTriangle hab hac hcbAdj, mul_assoc] using hNew
  exact main _ a p hp rfl

/-- Triangle relations suffice for all closed walks of a finite near-triangulation. -/
theorem closed_walk_weight_eq_one [Finite V] [Monoid M] (hD : D.IsNearTriangulation) (w : V → V → M)
    (hInv : ∀ ⦃a b⦄, G.Adj a b → w a b * w b a = 1)
    (hTriangle : ∀ ⦃a b c⦄, G.Adj a b → G.Adj a c → G.Adj c b → w a b = w a c * w c b)
    {a : V} (p : G.Walk a a) : walkWeight w p = 1 :=
  walkWeight_eq_one_of_cycles w hInv (fun {_} q hq => D.cycle_weight_eq_one hD w hInv hTriangle q hq) p

end PlaneDrawing
end NearTriangulations
