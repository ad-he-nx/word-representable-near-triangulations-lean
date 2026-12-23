module

public import NearTriangulations.CliqueSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace NearTriangulations

open Relation

variable {V : Type*} {G : SimpleGraph V}

def ProperColourOn {C : Type*} (G : SimpleGraph V) (s : Set V) (colour : V → C) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → colour x ≠ colour y

theorem ProperColourOn.mono {C : Type*} {s t : Set V} {colour : V → C}
    (h : ProperColourOn G t colour) (hst : s ⊆ t) : ProperColourOn G s colour :=
  fun {_ _} hx hy hxy => h (hst hx) (hst hy) hxy

namespace Orientation

variable {L : Type*} [LinearOrder L]

/-- Orient each edge from the smaller level to the larger one. -/
def ofLevels (G : SimpleGraph V) (level : V → L)
    (proper : ProperColourOn G Set.univ level) : Orientation G where
  arc x y := G.Adj x y ∧ level x < level y
  adj_iff x y := by
    constructor
    · intro hxy
      rcases lt_or_gt_of_ne (proper (Set.mem_univ _) (Set.mem_univ _) hxy) with h | h
      · exact Or.inl ⟨hxy, h⟩
      · exact Or.inr ⟨hxy.symm, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
  asymmetric _ _ hxy hyx := lt_asymm hxy.2 hyx.2

theorem ofLevels.strict_of_reaches {level : V → L} {proper : ProperColourOn G Set.univ level}
    {x y : V} (h : TransGen (ofLevels G level proper).arc x y) : level x < level y := by
  induction h with
  | single e => exact e.2
  | tail _ e ih => exact ih.trans e.2

theorem ofLevels.acyclic (level : V → L) (proper : ProperColourOn G Set.univ level) :
    (ofLevels G level proper).IsAcyclic :=
  fun _ h => lt_irrefl _ (strict_of_reaches h)

theorem ofLevels.path_card_le {n k : ℕ} {level : V → Fin n}
    {proper : ProperColourOn G Set.univ level} {p : Fin (k + 1) → V}
    (hinj : Function.Injective p) (hstep : ∀ i : Fin k,
      (ofLevels G level proper).arc (p i.castSucc) (p i.succ)) : k + 1 ≤ n := by
  have hmono : StrictMono (level ∘ p) := by
    intro i j hij
    change level (p i) < level (p j)
    have hr := reaches_along_fin hstep hij.le
    exact strict_of_reaches ((reflTransGen_iff_eq_or_transGen.1 hr).resolve_left
      (hinj.ne hij.ne.symm))
  simpa using Fintype.card_le_of_injective (level ∘ p) hmono.injective

end Orientation

def BetweenLevels (a b z : Fin 6) : Prop := a < z ∧ z < b ∨ b < z ∧ z < a

instance (a b z : Fin 6) : Decidable (BetweenLevels a b z) := by
  unfold BetweenLevels
  infer_instance

theorem Orientation.ofLevels.middle_iff {level : V → Fin 6}
    {proper : ProperColourOn G Set.univ level} {a b z : V}
    (haz : G.Adj a z) (hbz : G.Adj b z) :
    (ofLevels G level proper).Middle a b z ↔ BetweenLevels (level a) (level b) (level z) := by
  unfold Middle ofLevels BetweenLevels
  simp [haz, haz.symm, hbz, hbz.symm]

namespace Orientation

private theorem nat_lt_of_reaches {r : V → V → Prop} (rank : V → ℕ)
    (hstep : ∀ x y, r x y → rank x < rank y) {x y : V} (h : TransGen r x y) :
    rank x < rank y := by
  induction h with
  | single h => exact hstep _ _ h
  | tail _ h ih => exact ih.trans (hstep _ _ h)

private theorem arc_of_reaches_of_small_gap {r : V → V → Prop} (rank : V → ℕ)
    (hstep : ∀ x y, r x y → rank x < rank y) {x y : V} (h : TransGen r x y)
    (hgap : rank y ≤ rank x + 1) : r x y := by
  cases h with
  | single h => exact h
  | tail h₁ h₂ =>
    have := nat_lt_of_reaches rank hstep h₁
    have := hstep _ _ h₂
    omega

theorem shortcutClosedOn_of_threeRanks {O : Orientation G} {s : Set V} (rank : V → Fin 3)
    (hstep : ∀ x y, O.ArcOn s x y → rank x < rank y) : O.ShortcutClosedOn s := by
  intro a b x y hab hax hxy hyb
  have step (x y : V) (h : O.ArcOn s x y) : (rank x).val < (rank y).val := hstep x y h
  by_cases hx : x = a
  · by_cases hy : y = b
    · simpa [hx, hy] using hab
    · apply arc_of_reaches_of_small_gap (fun v => (rank v).val) step hxy
      have hyb' := (reflTransGen_iff_eq_or_transGen.1 hyb).resolve_left (fun e => hy e.symm)
      have := nat_lt_of_reaches (fun v => (rank v).val) step hyb'
      have := (rank b).isLt
      omega
  · apply arc_of_reaches_of_small_gap (fun v => (rank v).val) step hxy
    have hax' := (reflTransGen_iff_eq_or_transGen.1 hax).resolve_left hx
    have := nat_lt_of_reaches (fun v => (rank v).val) step hax'
    have := (rank y).isLt
    omega

end Orientation

/-- The core levels are the indices of 1, 2 and 3 in the ordered list of six levels. -/
def coreLevel (c : Fin 3) : Fin 6 := ![1, 3, 5] c

/-- The fourth colour goes at 5/2, 0 or 3/2 according to its partner. -/
def fillingLevel (r : Fin 3) (c : Fin 4) : Fin 6 :=
  (![![1, 3, 5, 4], ![1, 3, 5, 0], ![1, 3, 5, 2]] : Fin 3 → Fin 4 → Fin 6) r c

def fillingRank (r : Fin 3) (c : Fin 4) : Fin 4 :=
  (![![0, 1, 3, 2], ![1, 2, 3, 0], ![0, 2, 3, 1]] : Fin 3 → Fin 4 → Fin 4) r c

def ColourPaired (r : Fin 3) (a b : Fin 4) : Prop := fillingRank r a + 2 = fillingRank r b

instance (r : Fin 3) (a b : Fin 4) : Decidable (ColourPaired r a b) := by
  unfold ColourPaired
  infer_instance

theorem coreLevel_lt_iff : ∀ a b : Fin 3, coreLevel a < coreLevel b ↔ a < b := by decide

theorem coreLevel_strictMono : StrictMono coreLevel := fun _ _ h => (coreLevel_lt_iff _ _).2 h

theorem fillingLevel_on_core : ∀ (r c : Fin 3), fillingLevel r c.castSucc = coreLevel c := by decide

private theorem fillingLevel_ne : ∀ (r : Fin 3) (a b : Fin 4),
    a ≠ b → fillingLevel r a ≠ fillingLevel r b := by decide

theorem fillingLevel_injective (r : Fin 3) : Function.Injective (fillingLevel r) :=
  fun a b h => by
    by_contra hne
    exact fillingLevel_ne r a b hne h

theorem colourPaired_symm : ∀ (r : Fin 3) (a b : Fin 4),
    ColourPaired r a b → ColourPaired r b a := by decide

theorem colourPaired_unique : ∀ (r : Fin 3) (a b c : Fin 4),
    ColourPaired r a b → ColourPaired r a c → b = c := by decide

theorem exists_colourPaired : ∀ a b : Fin 4, a ≠ b → ∃ r : Fin 3, ColourPaired r a b := by decide

theorem colourPaired_other_pair : ∀ (r : Fin 3) (a b c d : Fin 4),
    ColourPaired r a b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
    ColourPaired r c d := by decide

theorem colourPaired_of_different_kinds : ∀ (r : Fin 3) (a b c d : Fin 4),
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
    ¬(BetweenLevels (fillingLevel r a) (fillingLevel r b) (fillingLevel r c) ↔
      BetweenLevels (fillingLevel r a) (fillingLevel r b) (fillingLevel r d)) →
    ColourPaired r a b := by decide

/-- For an unpaired boundary edge, every possible common-neighbour colour gives the core kind. -/
theorem filling_kind_of_unpaired : ∀ (r a b : Fin 3) (z : Fin 4),
    a ≠ b → z ≠ a.castSucc → z ≠ b.castSucc →
    ¬ColourPaired r a.castSucc b.castSucc →
    (BetweenLevels (coreLevel a) (coreLevel b) (fillingLevel r z) ↔
      (a.val + 1 < b.val ∨ b.val + 1 < a.val)) := by decide

theorem core_kind : ∀ a b z : Fin 3, a ≠ b → z ≠ a → z ≠ b →
    (BetweenLevels (coreLevel a) (coreLevel b) (coreLevel z) ↔
      (a.val + 1 < b.val ∨ b.val + 1 < a.val)) := by decide

end NearTriangulations
