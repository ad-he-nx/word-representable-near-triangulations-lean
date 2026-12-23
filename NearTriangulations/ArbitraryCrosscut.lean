module

public import Schoenflies.JordanSchoenflies

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Set unitInterval Schoenflies

private theorem image_concatenate_half (f g : ℝ → Plane) :
    concatenate f g '' lowerHalf = f '' I := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨2 * t, double_mem_I ht, (concatenate_of_le ht.2).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : t / 2 ∈ lowerHalf := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨t / 2, ht', ?_⟩
    rw [concatenate_of_le ht'.2]
    congr 1
    ring

private theorem exists_loop_with_half {P A : Set Plane} {p q : Plane}
    (hP : IsArcBetween P p q) (hA : IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q) :
    ∃ f : ℝ → Plane, IsLoop f ∧ f '' I = P ∪ A ∧ f '' lowerHalf = P ∧ f 0 = p ∧ f (1/2) = q := by
  obtain ⟨f, hfc, hfi, hfP, hf0, hf1⟩ := hP
  obtain ⟨g, hgc, hgi, hgA, hg0, hg1⟩ := hA
  have hmid := hf1.trans hg0.symm
  have hclose := hg1.trans hf0.symm
  have hmeet' : ∀ z ∈ f '' I, z ∈ g '' I → z = f 0 ∨ z = f 1 := by
    rw [hfP, hgA, hf0, hf1]
    exact hmeet
  refine ⟨concatenate f g, IsLoop.concatenate hfc hfi hgc hgi hmid hclose hmeet',
    ?_, (image_concatenate_half f g).trans hfP, (concatenate_zero).trans hf0, ?_⟩
  · rw [image_concatenate hmid, hfP, hgA]
  · rw [concatenate_of_le le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact hf1

private theorem square_rest_arc :
    IsArcBetween (sideLeft ∪ (sideBottom ∪ sideRight)) cornerNW cornerNE := by
  apply isArcBetween_sideLeft.concatenate isArcBetween_lowerSides
  intro z hz hz'
  rw [mem_sideLeft] at hz
  rcases hz' with h | h
  · rw [mem_sideBottom] at h
    ext i
    fin_cases i
    · simpa [cornerSW] using hz.1
    · simpa [cornerSW] using h.1
  · rw [mem_sideRight] at h
    rw [hz.1] at h
    norm_num at h

private theorem square_top_meet_rest :
    ∀ z ∈ sideTop, z ∈ sideLeft ∪ (sideBottom ∪ sideRight) → z = cornerNE ∨ z = cornerNW := by
  rintro z hz (h | h | h)
  · exact Or.inr (sideTop_meet_sideLeft z hz h)
  · rw [mem_sideTop] at hz
    rw [mem_sideBottom] at h
    rw [hz.1] at h
    norm_num at h
  · rw [mem_sideTop] at hz
    rw [mem_sideRight] at h
    refine Or.inl ?_
    ext i
    fin_cases i
    · simpa [cornerNE] using h.1
    · simpa [cornerNE] using hz.1

/-- Straighten one of the two arcs making up a Jordan curve by an ambient homeomorphism. -/
theorem straighten_arc_with_return {P A : Set Plane} {p q : Plane}
    (hP : IsArcBetween P p q) (hA : IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q) :
    ∃ F : Plane ≃ₜ Plane, F '' P = segment ℝ (F p) (F q) := by
  obtain ⟨f, hf, _, hfP, hfp, hfq⟩ := exists_loop_with_half hP hA hmeet
  obtain ⟨g, hg, _, hgP, hgp, hgq⟩ :=
    exists_loop_with_half isArcBetween_sideTop square_rest_arc square_top_meet_rest
  obtain ⟨e, he⟩ := hf.exists_homeomorph hg
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ e
  have hparam (t : ℝ) (ht : t ∈ I) : F (f t) = g t :=
    (hF ⟨f t, mem_image_of_mem f ht⟩).trans (he t ht)
  have hp := hparam 0 zero_mem_I
  rw [hfp, hgp] at hp
  have hq := hparam (1 / 2) (lowerHalf_subset_I ⟨by norm_num, le_rfl⟩)
  rw [hfq, hgq] at hq
  refine ⟨F, ?_⟩
  rw [hp, hq, ← show sideTop = segment ℝ cornerNE cornerNW from rfl, ← hfP, ← hgP, Set.image_image]
  exact (show EqOn (F ∘ f) g lowerHalf from fun t ht => hparam t (lowerHalf_subset_I ht)).image_eq

private theorem at_most_two_components_of_arc {P A Ω : Set Plane} {p q : Plane}
    (hP : IsArcBetween P p q) (hA : IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q)
    (hOpen : IsOpen Ω) (hconn : IsPreconnected Ω) (hp : p ∉ Ω) (hq : q ∉ Ω)
    (hPΩ : P \ {p, q} ⊆ Ω) :
    ∃ x ∈ Ω \ P, ∃ y ∈ Ω \ P, ∀ z ∈ Ω \ P,
      z ∈ connectedComponentIn (Ω \ P) x ∨ z ∈ connectedComponentIn (Ω \ P) y := by
  obtain ⟨F, hF⟩ := straighten_arc_with_return hP hA hmeet
  have hne : p ≠ q := by
    obtain ⟨f, _, hi, _, h0, h1⟩ := hP
    intro heq
    have := hi zero_mem_I one_mem_I (h0.trans (heq.trans h1.symm))
    norm_num at this
  have hDiff : F '' (Ω \ P) = F '' Ω \ segment ℝ (F p) (F q) := by
    rw [Set.image_sdiff F.injective, hF]
  have hP' : segment ℝ (F p) (F q) \ {F p, F q} ⊆ F '' Ω := by
    rw [← hF, ← Set.image_pair, ← Set.image_sdiff F.injective]
    exact Set.image_mono hPΩ
  obtain ⟨x', hx', y', hy', hcover⟩ := segment_crosscut_at_most_two (F.injective.ne hne)
    (F.isOpenMap _ hOpen) (F.isPreconnected_image.2 hconn)
    (fun h => hp (F.injective.mem_set_image.1 h))
    (fun h => hq (F.injective.mem_set_image.1 h)) hP'
  rw [← hDiff] at hx' hy' hcover
  obtain ⟨x, hx, rfl⟩ := hx'
  obtain ⟨y, hy, rfl⟩ := hy'
  refine ⟨x, hx, y, hy, fun z hz => ?_⟩
  have h := hcover (F z) (mem_image_of_mem F hz)
  rw [← F.image_connectedComponentIn hx, ← F.image_connectedComponentIn hy] at h
  exact h.imp F.injective.mem_set_image.1 F.injective.mem_set_image.1

private theorem eq_union_of_two_components {S U V : Set Plane}
    (hU : U ⊆ S) (hV : V ⊆ S) (hne : U ≠ V)
    (hnU : U.Nonempty) (hnV : V.Nonempty)
    (hcU : ∀ x ∈ U, connectedComponentIn S x = U)
    (hcV : ∀ x ∈ V, connectedComponentIn S x = V)
    (cover : ∃ x ∈ S, ∃ y ∈ S, ∀ z ∈ S,
      z ∈ connectedComponentIn S x ∨ z ∈ connectedComponentIn S y) : S = U ∪ V := by
  obtain ⟨x, _, y, _, hcover⟩ := cover
  obtain ⟨u, hu⟩ := hnU
  obtain ⟨v, hv⟩ := hnV
  have hXU (h : u ∈ connectedComponentIn S x) : connectedComponentIn S x = U :=
    (connectedComponentIn_eq h).trans (hcU u hu)
  have hYU (h : u ∈ connectedComponentIn S y) : connectedComponentIn S y = U :=
    (connectedComponentIn_eq h).trans (hcU u hu)
  have hXV (h : v ∈ connectedComponentIn S x) : connectedComponentIn S x = V :=
    (connectedComponentIn_eq h).trans (hcV v hv)
  have hYV (h : v ∈ connectedComponentIn S y) : connectedComponentIn S y = V :=
    (connectedComponentIn_eq h).trans (hcV v hv)
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset hU hV)
  have h := hcover z hz
  rcases hcover u (hU hu) with hu' | hu' <;> rcases hcover v (hV hv) with hv' | hv'
  · exact (hne ((hXU hu').symm.trans (hXV hv'))).elim
  · simpa only [hXU hu', hYV hv', Set.mem_union] using h
  · exact (h.imp (fun hx => (hXV hv') ▸ hx) (fun hy => (hYU hu') ▸ hy)).symm
  · exact (hne ((hYU hu').symm.trans (hYV hv'))).elim

/-- A simple arc joining two boundary points cuts either side of a Jordan curve into the two
regions bounded by the arc and the respective boundary pieces. No polygonality is needed. -/
theorem arbitrary_crosscut_regions {C P A B Ω Ω' : Set Plane} {p q : Plane}
    (hC : IsJordanCurve C) (hcut : IsCutPair C p q A B) (hP : IsArcBetween P p q)
    (hΩ : IsRegionPair C Ω Ω') (hPΩ : P \ {p, q} ⊆ Ω) :
    ∃ U V, IsRegionOf (A ∪ P) U ∧ IsRegionOf (B ∪ P) V ∧
      Ω \ P = U ∪ V ∧ Disjoint U V ∧ closure U ∩ C = A ∧ closure V ∩ C = B := by
  have hCsep := jordan_curve_theorem hC
  have ends {x : Plane} (hxP : x ∈ P) (hxC : x ∈ C) : x = p ∨ x = q := by
    by_contra hnot
    exact hΩ.left.subset_compl (hPΩ ⟨hxP, fun h => hnot (by simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using h)⟩) hxC
  have hJA := jordan_curve_theorem (isJordanCurve_union hcut.fst hP
    (fun _ ha hp => ends hp (hcut.fst_subset ha)))
  have hJB := jordan_curve_theorem (isJordanCurve_union hcut.snd hP
    (fun _ hb hp => ends hp (hcut.snd_subset hb)))
  have hpC := hcut.fst_subset hcut.fst.left_mem
  have hqC := hcut.fst_subset hcut.fst.right_mem
  have hpO : p ∉ Ω := fun h => hΩ.left.subset_compl h hpC
  have hqO : q ∉ Ω := fun h => hΩ.left.subset_compl h hqC
  have hPfar : Disjoint Ω' P := by
    refine Set.disjoint_left.2 fun z hz hzP => ?_
    by_cases hzEnd : z ∈ ({p,q} : Set Plane)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzEnd
      rcases hzEnd with rfl | rfl
      · exact hΩ.right.subset_compl hz hpC
      · exact hΩ.right.subset_compl hz hqC
    · exact Set.disjoint_left.1 hΩ.disjoint (hPΩ ⟨hzP, hzEnd⟩) hz
  have hFar {S : Set Plane} (hS : S ⊆ C) : Disjoint Ω' (S ∪ P) := by
    refine Set.disjoint_left.2 fun z hz hzJ => ?_
    rcases hzJ with hs | hp
    · exact hΩ.right.subset_compl hz (hS hs)
    · exact Set.disjoint_left.1 hPfar hz hp
  obtain ⟨W₁, U, hWU, hW₁⟩ := hJA.exists_isRegionPair_subset
    (hΩ.right.isConnected hCsep).isPreconnected (hΩ.right.isConnected hCsep).nonempty (hFar hcut.fst_subset)
  obtain ⟨W₂, V, hWV, hW₂⟩ := hJB.exists_isRegionPair_subset
    (hΩ.right.isConnected hCsep).isPreconnected (hΩ.right.isConnected hCsep).nonempty (hFar hcut.snd_subset)
  have hPA : P ∩ C ⊆ A := by
    intro z hz
    rcases ends hz.1 hz.2 with rfl | rfl
    · exact hcut.fst.left_mem
    · exact hcut.fst.right_mem
  have hPB : P ∩ C ⊆ B := by
    intro z hz
    rcases ends hz.1 hz.2 with rfl | rfl
    · exact hcut.snd.left_mem
    · exact hcut.snd.right_mem
  obtain ⟨⟨hU, hcU⟩, ⟨hV, hcV⟩, hne, hcloseU, hcloseV⟩ :=
    crosscut_cells hCsep hJA hJB hcut.fst_subset hcut.snd_subset hPA hPB hcut.ne hΩ hWU hW₁ hWV hW₂
  have hcover := at_most_two_components_of_arc hP hcut.fst.reverse
    (fun _ hp ha => ends hp (hcut.fst_subset ha)) (hΩ.left.isOpen hCsep)
    (hΩ.left.isConnected hCsep).isPreconnected hpO hqO hPΩ
  have hEq := eq_union_of_two_components hU hV hne
    (hWU.right.isConnected hJA).nonempty (hWV.right.isConnected hJB).nonempty hcU hcV hcover
  exact ⟨U, V, hWU.right, hWV.right, hEq,
    Set.disjoint_left.2 (fun z hz hz' => hne ((hcU z hz).symm.trans (hcV z hz'))), hcloseU, hcloseV⟩

end NearTriangulations
