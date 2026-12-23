module

public import NearTriangulations.Orientation

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations
namespace Orientation

open Relation Set

variable {V : Type*} {G : SimpleGraph V} {O : Orientation G}

def ArcOn (O : Orientation G) (s : Set V) (x y : V) : Prop :=
  x ∈ s ∧ y ∈ s ∧ O.arc x y

theorem arcOn_mono {s t : Set V} (hst : s ⊆ t) : O.ArcOn s ≤ O.ArcOn t :=
  fun _ _ h => ⟨hst h.1, hst h.2.1, h.2.2⟩

theorem mem_of_transGen_arcOn {s : Set V} {x y : V} (h : TransGen (O.ArcOn s) x y) :
    x ∈ s ∧ y ∈ s := by
  induction h with
  | single h => exact ⟨h.1, h.2.1⟩
  | tail _ h ih => exact ⟨ih.1, h.2.1⟩

theorem transGen_arc_of_arcOn {s : Set V} {x y : V} (h : TransGen (O.ArcOn s) x y) :
    TransGen O.arc x y :=
  TransGen.mono (fun _ _ (e : O.ArcOn s _ _) => e.2.2) x y h

private theorem strict_of_reaches_of_ne {R : V → V → Prop} {x y : V}
    (h : ReflTransGen R x y) (hne : x ≠ y) : TransGen R x y :=
  (reflTransGen_iff_eq_or_transGen.1 h).resolve_left hne.symm

/-- With a shortcut from `a` to `b`, any two points in order along an `a`–`b` chain have an arc. -/
def ShortcutClosedOn (O : Orientation G) (s : Set V) : Prop :=
  ∀ ⦃a b x y⦄, O.ArcOn s a b → ReflTransGen (O.ArcOn s) a x →
    TransGen (O.ArcOn s) x y → ReflTransGen (O.ArcOn s) y b → O.ArcOn s x y

theorem IsAcyclic.shortcutClosedOn_clique (h : O.IsAcyclic) {s : Set V}
    (hs : G.IsClique s) : O.ShortcutClosedOn s := by
  intro _ _ x y _ _ hxy _
  have ⟨hx, hy⟩ := mem_of_transGen_arcOn hxy
  have hr := transGen_arc_of_arcOn hxy
  exact ⟨hx, hy, h.arc_of_reaches hr (hs hx hy (h.ne_of_reaches hr))⟩

/-- A clique separator has no edge between its two exclusive sides. -/
structure CliqueSeparator (G : SimpleGraph V) (s t : Set V) : Prop where
  overlap : G.IsClique (s ∩ t)
  separated : ∀ ⦃x y⦄, x ∈ s → x ∉ t → y ∈ t → y ∉ s → ¬G.Adj x y

theorem CliqueSeparator.symm {s t : Set V} (h : CliqueSeparator G s t) : CliqueSeparator G t s :=
  ⟨inter_comm s t ▸ h.overlap, fun {_ _} hx hxt hy hys hxy => h.separated hy hys hx hxt hxy.symm⟩

/-- An edge of the common clique has compatible middle/end kinds on the two sides. -/
def CompatibleAcross (O : Orientation G) (s t : Set V) : Prop :=
  ∀ ⦃a b x y⦄, a ∈ s ∩ t → b ∈ s ∩ t → G.Adj a b →
    x ∈ s → x ∉ t → y ∈ t → y ∉ s →
    G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → (O.Middle a b x ↔ O.Middle a b y)

theorem CompatibleAcross.symm {s t : Set V} (h : O.CompatibleAcross s t) :
    O.CompatibleAcross t s := by
  intro a b x y ha hb hab hx hxs hy hyt hax hbx hay hby
  exact (h ⟨ha.2, ha.1⟩ ⟨hb.2, hb.1⟩ hab hy hyt hx hxs hay hby hax hbx).symm

def reverse (O : Orientation G) : Orientation G where
  arc x y := O.arc y x
  adj_iff x y := (O.adj_iff x y).trans or_comm
  asymmetric x y := O.asymmetric y x

@[simp] theorem middle_reverse (O : Orientation G) (a b x : V) :
    O.reverse.Middle a b x ↔ O.Middle a b x := by
  unfold Middle reverse
  exact or_comm.trans (or_congr and_comm and_comm)

private theorem arcOn_reverse {s : Set V} {x y : V} :
    O.reverse.ArcOn s x y ↔ O.ArcOn s y x := by
  unfold ArcOn reverse
  tauto

private theorem reflReach_reverse {s : Set V} {x y : V} :
    ReflTransGen (O.reverse.ArcOn s) x y ↔ ReflTransGen (O.ArcOn s) y x := by
  rw [show O.reverse.ArcOn s = Function.swap (O.ArcOn s) from
    funext fun _ => funext fun _ => propext arcOn_reverse, reflTransGen_swap]

private theorem reach_reverse {s : Set V} {x y : V} :
    TransGen (O.reverse.ArcOn s) x y ↔ TransGen (O.ArcOn s) y x := by
  rw [show O.reverse.ArcOn s = Function.swap (O.ArcOn s) from
    funext fun _ => funext fun _ => propext arcOn_reverse, transGen_swap]

theorem IsAcyclic.reverse (h : O.IsAcyclic) : O.reverse.IsAcyclic :=
  fun _ hcycle => h _ (transGen_swap.1 hcycle)

theorem ShortcutClosedOn.reverse {s : Set V} (h : O.ShortcutClosedOn s) :
    O.reverse.ShortcutClosedOn s := by
  intro _ _ _ _ hab hax hxy hyb
  exact arcOn_reverse.2 (h (arcOn_reverse.1 hab) (reflReach_reverse.1 hyb)
    (reach_reverse.1 hxy) (reflReach_reverse.1 hax))

theorem CompatibleAcross.reverse {s t : Set V} (h : O.CompatibleAcross s t) :
    O.reverse.CompatibleAcross s t := by
  intro a b x y ha hb hab hx hxt hy hys hax hbx hay hby
  simpa only [middle_reverse] using h ha hb hab hx hxt hy hys hax hbx hay hby

/-- Compress excursions into `t`, retaining the last departure when the endpoint is outside `s`. -/
private theorem splitReach {s t : Set V} (hO : O.IsAcyclic) (hsep : CliqueSeparator G s t)
    {a b : V} (ha : a ∈ s) (hr : ReflTransGen (O.ArcOn (s ∪ t)) a b) :
    (b ∈ s ∧ ReflTransGen (O.ArcOn s) a b) ∨
    (b ∈ t ∧ b ∉ s ∧ ∃ c ∈ s ∩ t,
      ReflTransGen (O.ArcOn s) a c ∧ TransGen (O.ArcOn t) c b) := by
  induction hr with
  | refl => exact Or.inl ⟨ha, .refl⟩
  | @tail p q _ hpq ih =>
    rcases ih with ⟨hp, hr⟩ | ⟨hpt, hps, c, hc, hac, hcp⟩
    · by_cases hq : q ∈ s
      · exact Or.inl ⟨hq, hr.tail ⟨hp, hq, hpq.2.2⟩⟩
      · have hqt := hpq.2.1.resolve_left hq
        have hpt : p ∈ t := by
          by_contra hpt
          exact hsep.separated hp hpt hqt hq (adj_of_arc hpq.2.2)
        exact Or.inr ⟨hqt, hq, p, ⟨hp, hpt⟩, hr, .single ⟨hpt, hqt, hpq.2.2⟩⟩
    · by_cases hq : q ∈ s
      · have hqt : q ∈ t := by
          by_contra hqt
          exact hsep.separated hq hqt hpt hps (adj_of_arc hpq.2.2).symm
        have hr := transGen_arc_of_arcOn (hcp.tail ⟨hpt, hqt, hpq.2.2⟩)
        have hcq := hO.arc_of_reaches hr (hsep.overlap hc ⟨hq, hqt⟩ (hO.ne_of_reaches hr))
        exact Or.inl ⟨hq, hac.tail ⟨hc.1, hq, hcq⟩⟩
      · have hqt := hpq.2.1.resolve_left hq
        exact Or.inr ⟨hqt, hq, c, hc, hac, hcp.tail ⟨hpt, hqt, hpq.2.2⟩⟩

private theorem compressReach {s t : Set V} (hO : O.IsAcyclic) (hsep : CliqueSeparator G s t)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hr : ReflTransGen (O.ArcOn (s ∪ t)) a b) :
    ReflTransGen (O.ArcOn s) a b := by
  rcases splitReach hO hsep ha hr with ⟨_, hr⟩ | ⟨_, hnot, _⟩
  · exact hr
  · exact (hnot hb).elim

private theorem reaches_exclusive {s t : Set V} (hO : O.IsAcyclic) (hsep : CliqueSeparator G s t)
    {a b : V} (ha : a ∈ s) (hb : b ∉ s) (hr : ReflTransGen (O.ArcOn (s ∪ t)) a b) :
    ∃ c ∈ s ∩ t, ReflTransGen (O.ArcOn s) a c ∧ TransGen (O.ArcOn t) c b := by
  rcases splitReach hO hsep ha hr with ⟨hb', _⟩ | ⟨_, _, h⟩
  · exact (hb hb').elim
  · exact h

/-- With a shortcut in `s`, a chain cannot visit an exclusive `s` vertex and then an exclusive
`t` vertex. The separator edge around the latter would have incompatible kinds. -/
private theorem no_mixed_chain {s t : Set V} (hO : O.IsAcyclic) (hsep : CliqueSeparator G s t)
    (hs : O.ShortcutClosedOn s) (ht : O.ShortcutClosedOn t) (hc : O.CompatibleAcross s t)
    {a b w z : V} (hab : O.ArcOn s a b) (hws : w ∈ s) (hwt : w ∉ t) (hzs : z ∉ s)
    (haw : ReflTransGen (O.ArcOn (s ∪ t)) a w)
    (hwz : ReflTransGen (O.ArcOn (s ∪ t)) w z)
    (hzb : ReflTransGen (O.ArcOn (s ∪ t)) z b) : False := by
  obtain ⟨p, hp, hwp, hpz⟩ := reaches_exclusive hO hsep hws hzs hwz
  obtain ⟨q, hq, hbq, hqz⟩ :=
    reaches_exclusive hO.reverse hsep hab.2.1 hzs (reflReach_reverse.2 hzb)
  have hqb := reflReach_reverse.1 hbq
  have hzq := reach_reverse.1 hqz
  have hpqReach := transGen_arc_of_arcOn (hpz.trans hzq)
  have hpqAdj := hsep.overlap hp hq (hO.ne_of_reaches hpqReach)
  have hpq := hO.arc_of_reaches hpqReach hpqAdj
  have hpqS : O.ArcOn s p q := ⟨hp.1, hq.1, hpq⟩
  have hpqT : O.ArcOn t p q := ⟨hp.2, hq.2, hpq⟩
  have hpzArc := (ht hpqT .refl hpz hzq.to_reflTransGen).2.2
  have hzqArc := (ht hpqT hpz.to_reflTransGen hzq .refl).2.2
  have hawS := compressReach hO hsep hab.1 hws haw
  have hwpStrict := strict_of_reaches_of_ne hwp (fun heq => hwt (heq.symm ▸ hp.2))
  have hwpArc := (hs hab hawS hwpStrict (hqb.head hpqS)).2.2
  have hwqArc := (hs hab hawS (TransGen.tail' hwp hpqS) hqb).2.2
  have hzT := (mem_of_transGen_arcOn hpz).2
  have hwMiddle : O.Middle p q w :=
    (hc hp hq hpqAdj hws hwt hzT hzs (adj_of_arc hwpArc).symm (adj_of_arc hwqArc).symm
      (adj_of_arc hpzArc) (adj_of_arc hzqArc).symm).2 (Or.inl ⟨hpzArc, hzqArc⟩)
  rcases hwMiddle with ⟨hpw, _⟩ | ⟨hqw, _⟩
  · exact O.asymmetric _ _ hwpArc hpw
  · exact O.asymmetric _ _ hwqArc hqw

private theorem close_shortcut_from_left {s t : Set V} (hO : O.IsAcyclic)
    (hsep : CliqueSeparator G s t) (hs : O.ShortcutClosedOn s) (ht : O.ShortcutClosedOn t)
    (hc : O.CompatibleAcross s t) {a b x y : V} (hab : O.ArcOn s a b)
    (hax : ReflTransGen (O.ArcOn (s ∪ t)) a x) (hxy : TransGen (O.ArcOn (s ∪ t)) x y)
    (hyb : ReflTransGen (O.ArcOn (s ∪ t)) y b) : O.ArcOn (s ∪ t) x y := by
  have hxyR := hxy.to_reflTransGen
  have hne := hO.ne_of_reaches (transGen_arc_of_arcOn hxy)
  let nodes : Set V := {a, x, y, b}
  have to_from (v : V) (hv : v ∈ nodes) :
      ReflTransGen (O.ArcOn (s ∪ t)) a v ∧ ReflTransGen (O.ArcOn (s ∪ t)) v b := by
    simp only [nodes, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨.refl, hax.trans (hxyR.trans hyb)⟩
    · exact ⟨hax, hxyR.trans hyb⟩
    · exact ⟨hax.trans hxyR, hyb⟩
    · exact ⟨hax.trans (hxyR.trans hyb), .refl⟩
  have comparable (w z : V) (hw : w ∈ nodes) (hz : z ∈ nodes) :
      ReflTransGen (O.ArcOn (s ∪ t)) w z ∨ ReflTransGen (O.ArcOn (s ∪ t)) z w := by
    have hay := hax.trans hxyR
    have hxb := hxyR.trans hyb
    have habR := hax.trans hxb
    simp only [nodes, mem_insert_iff, mem_singleton_iff] at hw hz
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl .refl | (left; assumption) | (right; assumption)
  have hcover : nodes ⊆ s ∪ t := by
    intro v hv
    simp only [nodes, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl hab.1
    · exact (mem_of_transGen_arcOn hxy).1
    · exact (mem_of_transGen_arcOn hxy).2
    · exact Or.inl hab.2.1
  by_cases hallS : nodes ⊆ s
  · have hx := hallS (by simp [nodes] : x ∈ nodes)
    have hy := hallS (by simp [nodes] : y ∈ nodes)
    exact arcOn_mono subset_union_left _ _
      (hs hab (compressReach hO hsep hab.1 hx hax)
        (strict_of_reaches_of_ne (compressReach hO hsep hx hy hxyR) hne)
        (compressReach hO hsep hy hab.2.1 hyb))
  by_cases hallT : nodes ⊆ t
  · have ha := hallT (by simp [nodes] : a ∈ nodes)
    have hb := hallT (by simp [nodes] : b ∈ nodes)
    have hx := hallT (by simp [nodes] : x ∈ nodes)
    have hy := hallT (by simp [nodes] : y ∈ nodes)
    rw [union_comm s t] at hax hxyR hyb
    exact arcOn_mono subset_union_right _ _
      (ht ⟨ha, hb, hab.2.2⟩ (compressReach hO hsep.symm ha hx hax)
        (strict_of_reaches_of_ne (compressReach hO hsep.symm hx hy hxyR) hne)
        (compressReach hO hsep.symm hy hb hyb))
  obtain ⟨w, hw, hwt⟩ := Set.not_subset.1 hallT
  obtain ⟨z, hz, hzs⟩ := Set.not_subset.1 hallS
  have hws := (hcover hw).resolve_right hwt
  rcases comparable w z hw hz with hwz | hzw
  · exact (no_mixed_chain hO hsep hs ht hc hab hws hwt hzs
      (to_from w hw).1 hwz (to_from z hz).2).elim
  · exact (no_mixed_chain hO.reverse hsep hs.reverse ht.reverse hc.reverse (arcOn_reverse.2 hab)
      hws hwt hzs (reflReach_reverse.2 (to_from w hw).2) (reflReach_reverse.2 hzw)
      (reflReach_reverse.2 (to_from z hz).1)).elim

/-- The sufficiency direction of clique-sum gluing, in reachability form. -/
theorem IsAcyclic.shortcutClosedOn_union (hO : O.IsAcyclic) {s t : Set V}
    (hsep : CliqueSeparator G s t) (hs : O.ShortcutClosedOn s) (ht : O.ShortcutClosedOn t)
    (hc : O.CompatibleAcross s t) : O.ShortcutClosedOn (s ∪ t) := by
  intro a b x y hab hax hxy hyb
  by_cases ha : a ∈ s ∧ b ∈ s
  · exact close_shortcut_from_left hO hsep hs ht hc ⟨ha.1, ha.2, hab.2.2⟩ hax hxy hyb
  have htEndpoints : a ∈ t ∧ b ∈ t := by
    rcases hab.1 with haS | haT <;> rcases hab.2.1 with hbS | hbT
    · exact (ha ⟨haS, hbS⟩).elim
    · have haT : a ∈ t := by
        by_contra haT
        exact hsep.separated haS haT hbT (fun hbS => ha ⟨haS, hbS⟩) (adj_of_arc hab.2.2)
      exact ⟨haT, hbT⟩
    · have hbT : b ∈ t := by
        by_contra hbT
        exact hsep.separated hbS hbT haT (fun haS => ha ⟨haS, hbS⟩) (adj_of_arc hab.2.2).symm
      exact ⟨haT, hbT⟩
    · exact ⟨haT, hbT⟩
  rw [union_comm s t] at hax hxy hyb ⊢
  exact close_shortcut_from_left hO hsep.symm ht hs hc.symm
    ⟨htEndpoints.1, htEndpoints.2, hab.2.2⟩ hax hxy hyb

theorem reaches_along_fin {R : V → V → Prop} {n : ℕ} {p : Fin (n + 1) → V}
    (h : ∀ i : Fin n, R (p i.castSucc) (p i.succ)) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ReflTransGen R (p i) (p j) := by
  have aux (m : ℕ) (hm : m < n + 1) (hi : i.val ≤ m) : ReflTransGen R (p i) (p ⟨m, hm⟩) := by
    induction m with
    | zero =>
      have heq : i = ⟨0, hm⟩ := Fin.ext (by change i.val = 0; omega)
      rw [← heq]
    | succ m ih =>
      by_cases heq : i.val = m + 1
      · have hi' : i = ⟨m + 1, hm⟩ := Fin.ext heq
        rw [← hi']
      · exact (ih (by omega) (by omega)).tail (h ⟨m, by omega⟩)
  exact aux j.val j.isLt hij

theorem IsAcyclic.isSemiTransitive_of_shortcutClosedOn_univ (hO : O.IsAcyclic)
    (h : O.ShortcutClosedOn (Set.univ : Set V)) : O.IsSemiTransitive := by
  refine ⟨hO, ?_⟩
  intro k path _ hinj hstep hend i j hij
  have step (u : Fin k) : O.ArcOn Set.univ (path u.castSucc) (path u.succ) :=
    ⟨Set.mem_univ _, Set.mem_univ _, hstep u⟩
  exact (h ⟨Set.mem_univ _, Set.mem_univ _, hend⟩ (reaches_along_fin step (Fin.zero_le i))
    (strict_of_reaches_of_ne (reaches_along_fin step hij.le) (hinj.ne hij.ne))
    (reaches_along_fin step (Fin.le_last j))).2.2

end Orientation
end NearTriangulations
