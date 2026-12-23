module

public import NearTriangulations.Graph

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Relation

variable {V : Type*} [DecidableEq V]

namespace Word

def pairFilter (x y : V) (w : List V) : List V :=
  w.filter fun v => decide (v = x ∨ v = y)

theorem pairFilter_comm (w : List V) (x y : V) :
    pairFilter x y w = pairFilter y x w := by
  simp [pairFilter, or_comm]

/-- The filtered word alternates, with its first letter required to be `x` if it is nonempty. -/
def StartsAlternating (w : List V) (x y : V) : Prop :=
  (y :: pairFilter x y w).IsChain (· ≠ ·)

private theorem starts_cons_left {w : List V} {x y : V} (hne : x ≠ y) :
    StartsAlternating (x :: w) x y ↔ StartsAlternating w y x := by
  simp [StartsAlternating, pairFilter, hne.symm, or_comm]

private theorem not_starts_cons_right (w : List V) (x y : V) :
    ¬StartsAlternating (y :: w) x y := by
  simp [StartsAlternating, pairFilter]

private theorem starts_cons_other {w : List V} {v x y : V} (hx : v ≠ x) (hy : v ≠ y) :
    StartsAlternating (v :: w) x y ↔ StartsAlternating w x y := by
  simp [StartsAlternating, pairFilter, hx, hy]

theorem alternates_iff_startsAlternating (w : List V) {x y : V} (hne : x ≠ y) :
    Alternates w x y ↔ StartsAlternating w x y ∨ StartsAlternating w y x := by
  change (pairFilter x y w).IsChain _ ↔ _
  unfold StartsAlternating
  rw [← pairFilter_comm w x y]
  cases h : pairFilter x y w with
  | nil => simp
  | cons v l =>
    have hv : v ∈ pairFilter x y w := by rw [h]; simp
    have hv' : v = x ∨ v = y := by simpa [pairFilter] using (List.mem_filter.1 hv).2
    rcases hv' with rfl | rfl <;> simp [hne, hne.symm]

def OrderedAlternates (w : List V) (x y : V) : Prop :=
  ∀ n : ℕ, (w.take n).count y ≤ (w.take n).count x ∧
    (w.take n).count x ≤ (w.take n).count y + 1

private theorem ordered_cons_left {w : List V} {x y : V} (hne : x ≠ y) :
    OrderedAlternates (x :: w) x y ↔ OrderedAlternates w y x := by
  constructor
  · intro h n
    have h' := h (n + 1)
    simp [hne] at h'
    omega
  · intro h n
    cases n with
    | zero => simp
    | succ n =>
      have h' := h n
      simp [hne]
      omega

private theorem not_ordered_cons_right {w : List V} {x y : V} (hne : x ≠ y) :
    ¬OrderedAlternates (y :: w) x y := by
  intro h
  have h' := h 1
  simp [hne.symm] at h'

private theorem ordered_cons_other {w : List V} {v x y : V} (hx : v ≠ x) (hy : v ≠ y) :
    OrderedAlternates (v :: w) x y ↔ OrderedAlternates w x y := by
  constructor
  · intro h n
    simpa [List.count_cons, hx, hy, hx.symm, hy.symm] using h (n + 1)
  · intro h n
    cases n with
    | zero => simp
    | succ n => simpa [List.count_cons, hx, hy, hx.symm, hy.symm] using h n

theorem orderedAlternates_iff_startsAlternating (w : List V) {x y : V} (hne : x ≠ y) :
    OrderedAlternates w x y ↔ StartsAlternating w x y := by
  induction w generalizing x y with
  | nil => simp [OrderedAlternates, StartsAlternating, pairFilter]
  | cons v w ih =>
    by_cases hvx : v = x
    · subst v
      rw [ordered_cons_left hne, starts_cons_left hne, ih hne.symm]
    by_cases hvy : v = y
    · subst v
      exact iff_of_false (not_ordered_cons_right hne) (not_starts_cons_right w x y)
    rw [ordered_cons_other hvx hvy, starts_cons_other hvx hvy, ih hne]

theorem alternates_iff_orderedAlternates (w : List V) {x y : V} (hne : x ≠ y) :
    Alternates w x y ↔ OrderedAlternates w x y ∨ OrderedAlternates w y x := by
  rw [alternates_iff_startsAlternating w hne, orderedAlternates_iff_startsAlternating w hne,
    orderedAlternates_iff_startsAlternating w hne.symm]

private theorem exists_prefix_count_ne {w : List V} {x y : V} (hne : x ≠ y) (hx : x ∈ w) :
    ∃ n, (w.take n).count x ≠ (w.take n).count y := by
  induction w with
  | nil => cases hx
  | cons v w ih =>
    by_cases hvx : v = x
    · subst v
      exact ⟨1, by simp [hne]⟩
    by_cases hvy : v = y
    · subst v
      exact ⟨1, by simp [hne.symm]⟩
    obtain ⟨n, hn⟩ := ih ((List.mem_cons.1 hx).resolve_left (Ne.symm hvx))
    exact ⟨n + 1, by simpa [List.count_cons, hvx, hvy, Ne.symm hvx, Ne.symm hvy] using hn⟩

private theorem prefix_count_strict {w : List V} {x y : V} (hne : x ≠ y) (hx : x ∈ w)
    (h : OrderedAlternates w x y) : ∃ n, (w.take n).count y < (w.take n).count x := by
  obtain ⟨n, hn⟩ := exists_prefix_count_ne hne hx
  exact ⟨n, lt_of_le_of_ne (h n).1 (Ne.symm hn)⟩

end Word

open Word

variable {G : SimpleGraph V}

/-- Orient an edge in the order of the first occurrences of its two letters. -/
def orientationOfWord (w : List V) (hMem : ∀ x, x ∈ w)
    (hWord : ∀ x y, x ≠ y → (Alternates w x y ↔ G.Adj x y)) : Orientation G where
  arc x y := G.Adj x y ∧ OrderedAlternates w x y
  adj_iff x y := by
    constructor
    · intro hxy
      exact ((alternates_iff_orderedAlternates w hxy.ne).1 ((hWord x y hxy.ne).2 hxy)).imp
        (fun h => ⟨hxy, h⟩) (fun h => ⟨hxy.symm, h⟩)
    · exact fun h => h.elim And.left (fun h => h.1.symm)
  asymmetric x y hxy hyx := by
    obtain ⟨n, hn⟩ := prefix_count_strict hxy.1.ne (hMem x) hxy.2
    exact (not_lt_of_ge (hyx.2 n).1) hn

private theorem count_le_along_path {w : List V} {k : ℕ} {p : Fin (k + 1) → V}
    (h : ∀ i : Fin k, OrderedAlternates w (p i.castSucc) (p i.succ))
    {i j : Fin (k + 1)} (hij : i ≤ j) (n : ℕ) :
    (w.take n).count (p j) ≤ (w.take n).count (p i) := by
  have main (m : ℕ) (hm : m < k + 1) (hi : i.val ≤ m) :
      (w.take n).count (p ⟨m, hm⟩) ≤ (w.take n).count (p i) := by
    induction m with
    | zero =>
      have heq : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      rw [← heq]
    | succ m ih =>
      by_cases heq : i.val = m + 1
      · have hi' : i = ⟨m + 1, hm⟩ := Fin.ext heq
        rw [← hi']
      · exact ((h ⟨m, by omega⟩ n).1).trans (ih (by omega) (by omega))
  exact main j.val j.isLt hij

/-- The prefix-count bounds propagate across every directed path with a shortcut. -/
theorem hasSemiTransitiveOrientation_of_wordRepresentable (h : WordRepresentable G) :
    HasSemiTransitiveOrientation G := by
  obtain ⟨w, hMem, hWord⟩ := h
  refine ⟨orientationOfWord w hMem hWord, ?_, ?_⟩
  · intro v hv
    have forward {x y : V} (hxy : TransGen (orientationOfWord w hMem hWord).arc x y) :
        (∀ n, (w.take n).count y ≤ (w.take n).count x) ∧
          ∃ n, (w.take n).count y < (w.take n).count x := by
      induction hxy with
      | single h =>
        exact ⟨fun n => (h.2 n).1, prefix_count_strict h.1.ne (hMem _) h.2⟩
      | tail _ h ih =>
        obtain ⟨hn, hnStrict⟩ := ih.2
        exact ⟨fun n => ((h.2 n).1).trans (ih.1 n), hn, ((h.2 hn).1).trans_lt hnStrict⟩
    obtain ⟨n, hn⟩ := (forward hv).2
    exact (Nat.lt_irrefl _) hn
  · intro k path _ hInj hStep hEnd i j hij
    have hOrder : OrderedAlternates w (path i) (path j) := by
      have steps (r : Fin k) := (hStep r).2
      intro n
      refine ⟨count_le_along_path steps hij.le n, ?_⟩
      have hi := count_le_along_path steps (Fin.zero_le i) n
      have hj := count_le_along_path steps (Fin.le_last j) n
      exact hi.trans ((hEnd.2 n).2.trans (Nat.add_le_add_right hj 1))
    have hNe := hInj.ne hij.ne
    exact ⟨(hWord _ _ hNe).1 ((alternates_iff_orderedAlternates w hNe).2 (Or.inl hOrder)), hOrder⟩

end NearTriangulations
