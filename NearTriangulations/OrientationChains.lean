module

public import NearTriangulations.Graph

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Relation

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

private theorem exists_chain_through {r : V → V → Prop} {a x y b : V}
    (hax : ReflTransGen r a x) (hxy : TransGen r x y) (hyb : ReflTransGen r y b) :
    ∃ l : List V, (a :: l).IsChain r ∧ (a :: l).getLast? = some b ∧ x ∈ a :: l ∧ y ∈ a :: l := by
  have hCenter :
      ∃ l : List V, (x :: l).IsChain r ∧ (x :: l).getLast? = some y ∧ y ∈ x :: l := by
    obtain ⟨l, hChain, hLast⟩ := List.exists_isChain_cons_of_relationReflTransGen hxy.to_reflTransGen
    have hLast' : (x :: l).getLast? = some y := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hLast]
    exact ⟨l, hChain, hLast', hLast ▸ List.getLast_mem (List.cons_ne_nil _ _)⟩
  obtain ⟨l, hChain, hLast, hx, hy⟩ :
      ∃ l : List V, (a :: l).IsChain r ∧ (a :: l).getLast? = some y ∧ x ∈ a :: l ∧ y ∈ a :: l := by
    refine ReflTransGen.head_induction_on hax ?_ ?_
    · obtain ⟨l, hl, hLast, hy⟩ := hCenter
      exact ⟨l, hl, hLast, List.mem_cons_self, hy⟩
    · intro c d hcd _ ih
      obtain ⟨l, hl, hLast, hx, hy⟩ := ih
      exact ⟨d :: l, .cons_cons hcd hl, by simpa using hLast,
        List.mem_cons_of_mem c hx, List.mem_cons_of_mem c hy⟩
  induction hyb with
  | refl => exact ⟨l, hChain, hLast, hx, hy⟩
  | @tail p q _ hpq ih =>
    obtain ⟨l', hl', hLast', hx', hy'⟩ := ih
    have hExt : ((a :: l') ++ [q]).IsChain r := by
      apply hl'.append (.singleton _)
      simpa [hLast'] using hpq
    have hLastExt : ((a :: l') ++ [q]).getLast? = some q := by
      rw [List.getLast?_append]
      rfl
    exact ⟨l' ++ [q], hExt, hLastExt,
      List.mem_append_left _ hx', List.mem_append_left _ hy'⟩

/-- With a shortcut, vertices on the directed path form a clique. This version
uses reachability to specify the two vertices on the path. -/
theorem Orientation.IsSemiTransitive.adj_of_reaches_between_shortcut (hO : O.IsSemiTransitive)
    {a b x y : V} (hab : O.arc a b) (hax : ReflTransGen O.arc a x)
    (hxy : TransGen O.arc x y) (hyb : ReflTransGen O.arc y b) : G.Adj x y := by
  have adj {v w : V} (h : O.arc v w) : G.Adj v w := (O.adj_iff _ _).2 (Or.inl h)
  have hne : x ≠ y := fun he => hO.1 x (he.symm ▸ hxy)
  obtain ⟨l, hChain, hLast, hx, hy⟩ := exists_chain_through hax hxy hyb
  by_cases hLen : 2 ≤ l.length
  · let p (i : Fin (l.length + 1)) := (a :: l)[i.val]'(by simpa using i.isLt)
    haveI : Trans (TransGen O.arc) (TransGen O.arc) (TransGen O.arc) :=
      ⟨TransGen.trans⟩
    have hPair : (a :: l).Pairwise (TransGen O.arc) :=
      List.isChain_iff_pairwise.1 (hChain.imp fun _ _ h => .single h)
    have hReach {i j : Fin (l.length + 1)} (hij : i < j) : TransGen O.arc (p i) (p j) :=
      List.pairwise_iff_getElem.1 hPair i.val j.val i.isLt j.isLt hij
    have hInj : Function.Injective p := by
      intro i j he
      rcases lt_trichotomy i j with hi | heq | hj
      · exact (hO.1 _ (he.symm ▸ hReach hi)).elim
      · exact heq
      · exact (hO.1 _ (he ▸ hReach hj)).elim
    have hStep (i : Fin l.length) : O.arc (p i.castSucc) (p i.succ) :=
      List.isChain_iff_getElem.1 hChain i.val (by simp)
    have hB : p (Fin.last l.length) = b := by
      have hl := Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil a l)).symm.trans hLast)
      simpa [p, List.getLast_eq_getElem] using hl
    have hEnd : O.arc (p 0) (p (Fin.last l.length)) := by
      rw [hB]
      exact hab
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.1 hy
    let i' : Fin (l.length + 1) := ⟨i, hi⟩
    let j' : Fin (l.length + 1) := ⟨j, hj⟩
    have hd : i' ≠ j' := fun he => hne (hxi.symm.trans ((congrArg p he).trans hyj))
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have h := adj (hO.2 _ p hLen hInj hStep hEnd i' j' hlt)
      exact hxi ▸ hyj ▸ h
    · have h := adj (hO.2 _ p hLen hInj hStep hEnd j' i' hgt)
      exact hxi ▸ hyj ▸ h.symm
  · cases l with
    | nil =>
      have hx' : x = a := by simpa using hx
      have hy' : y = a := by simpa using hy
      exact (hne (hx'.trans hy'.symm)).elim
    | cons c t =>
      have ht : t = [] := List.length_eq_zero_iff.1 (by
        change ¬2 ≤ t.length + 1 at hLen
        omega)
      subst t
      have hc : c = b := by simpa using hLast
      subst c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact adj hab
      · exact (adj hab).symm
      · exact (hne rfl).elim

end NearTriangulations
