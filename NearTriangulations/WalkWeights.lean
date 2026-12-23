module

public import NearTriangulations.WalkCycles
public import Mathlib.Algebra.Group.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open SimpleGraph

variable {V M : Type*} {G : SimpleGraph V}

def walkWeight [Monoid M] (w : V → V → M) {a b : V} : G.Walk a b → M
  | .nil => 1
  | .cons (u := a) (v := c) _ p => w a c * walkWeight w p

@[simp] theorem walkWeight_nil [Monoid M] (w : V → V → M) (a : V) :
    walkWeight w (Walk.nil : G.Walk a a) = 1 := rfl

@[simp] theorem walkWeight_cons [Monoid M] (w : V → V → M) {a b c : V}
    (h : G.Adj a b) (p : G.Walk b c) :
    walkWeight w (p.cons h) = w a b * walkWeight w p := rfl

theorem walkWeight_append [Monoid M] (w : V → V → M) {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    walkWeight w (p.append q) = walkWeight w p * walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [Walk.cons_append, ih, mul_assoc]

theorem walkWeight_concat [Monoid M] (w : V → V → M) {a b c : V}
    (p : G.Walk a b) (h : G.Adj b c) :
    walkWeight w (p.concat h) = walkWeight w p * w b c := by
  simp [Walk.concat, walkWeight_append]

theorem walkWeight_reverse [Group M] (w : V → V → M)
    (hInv : ∀ ⦃a b⦄, G.Adj a b → w a b * w b a = 1) {a b : V} (p : G.Walk a b) :
    walkWeight w p.reverse = (walkWeight w p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one,
      walkWeight_cons, ih, mul_inv_rev]
    rw [inv_eq_of_mul_eq_one_right (hInv h)]

theorem walkWeight_eq_one_of_short [Monoid M] (w : V → V → M)
    (hInv : ∀ ⦃a b⦄, G.Adj a b → w a b * w b a = 1) {a : V} (p : G.Walk a a)
    (hLen : p.length < 3) : walkWeight w p = 1 := by
  cases p with
  | nil => rfl
  | cons h p =>
    cases p with
    | nil => exact (h.ne rfl).elim
    | cons e p =>
      have hp : p.Nil := Walk.length_eq_zero_iff.1 (by simp only [Walk.length_cons] at hLen; omega)
      cases hp
      simpa using hInv h

/-- Checking simple cycles suffices to check all closed walks for a product of edge weights. -/
theorem walkWeight_eq_one_of_cycles [Monoid M] (w : V → V → M)
    (hInv : ∀ ⦃a b⦄, G.Adj a b → w a b * w b a = 1)
    (hCycle : ∀ ⦃a⦄ (p : G.Walk a a), p.IsCycle → walkWeight w p = 1)
    {a : V} (p : G.Walk a a) : walkWeight w p = 1 := by
  have main (n : ℕ) : ∀ (a : V) (p : G.Walk a a), p.length = n → walkWeight w p = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a p hLen
      by_cases hp : p.length < 3
      · exact walkWeight_eq_one_of_short w hInv p hp
      by_cases hPath : p.tail.IsPath
      · exact hCycle p (Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨hPath, by omega⟩)
      obtain ⟨v, l, q, r, hSplit, hq, hlr⟩ := exists_shorter_closed_walks hPath
      have hq' := ih q.length (hLen ▸ hq) v q rfl
      have hlr' := ih (l.append r).length (hLen ▸ hlr) a (l.append r) rfl
      rw [hSplit, walkWeight_append, walkWeight_append, hq', one_mul, ← walkWeight_append]
      exact hlr'
  exact main p.length a p rfl

end NearTriangulations
