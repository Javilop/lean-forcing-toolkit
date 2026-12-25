module

public import ForcingToolkit.BV.Collapse.Subtree
public import WeakBounds.Preparation
public import WeakBounds.Names
public import WeakBounds.Directed

/-!
# The collapse tree as a forcing frame of supercompact-galvin

This module connects `ForcingToolkit.BV.Collapse.Tree` and `.Subtree` (Mathlib only) to the
Boolean-valued forcing of `SerafimBatzoglou/supercompact-galvin@e1705c5` (namespace
`WeakBounds.Forcing`; `Points l` there is our `Coord l`, both `l.ord.ToType`).

* `frame m l`: `R(m,l)` as a `Frame`.
* `keepsRegular`, `chainBound`, `preserves_of_lt`: for Mahlo `l` (`MahloStat l`) and regular
  `m`, `R(m,l)` has the `l`-chain condition, keeps `l` regular and preserves every cardinal
  `≥ l` (paper, Lemma 4.2, the chain-condition clause).
* `directedBelow`, `closedBelow`, `distributes`, `preserves_of_le`: `R(m,l)` is `m`-directed
  closed, so it adds no new sequences of length `< m` and preserves cardinals `≤ m` (paper,
  Lemma 4.2, the closure clause).
* `pairFrame`, `projects_pair`: restriction below `t ≤ lab c` together with the subtree at a
  node `c` is a projection (`Projects`) of `R(m,l)` (paper, proof of Lemma 5.1).

## Search record (25 Dec 2026)

supercompact-galvin has the frame-level notions used here (`Frame`, `Anti`, `ChainBound`,
`KeepsRegular` with `keeps_regular`, `DirectedBelow` with `.closed`, `directed_distributes`,
`preserves_of_distributes`, `chain_preserves`, `Projects`); they are imported, not copied.
It has no tree of collapses (its `Col t L` is the plain Lévy collapse). PaperLib and
zfc-forcing-lean have no tree of collapses either; see `ForcingToolkit.BV.Collapse.Tree`.
-/

@[expose] public section

noncomputable section

open Cardinal Set

universe u

namespace ForcingToolkit.BV.Collapse

open WeakBounds (ClosedBelow)
open WeakBounds.Forcing (Frame Compatible Anti ChainBound KeepsRegular DirectedBelow Distributes
  Preserves Projects)

variable {m κ l : Cardinal.{u}}

/-- `R(m,l)` as a frame: the stronger condition is the smaller one. -/
def frame (m l : Cardinal.{u}) : Frame (Cond m l) where
  le q p := q ≤ p
  refl p := le_refl p
  trans h₁ h₂ := le_trans h₁ h₂

@[simp] theorem frame_le {p q : Cond m l} : (frame m l).le q p ↔ q ≤ p := Iff.rfl

theorem compatible_frame_iff {p q : Cond m l} : Compatible (frame m l) p q ↔ Cond.Compat p q :=
  Iff.rfl

theorem isAntichain_of_anti {s : Set (Cond m l)} (h : Anti (frame m l) s) :
    IsAntichain Cond.Compat s :=
  fun p hp q hq hne hc => hne (h p hp q hq hc)

/-! ### The chain condition -/

theorem card_lt_of_anti (hl : MahloStat l) (hm : m.IsRegular) {s : Set (Cond m l)}
    (h : Anti (frame m l) s) : #s < l :=
  Cond.card_antichain_lt hl (isAntichain_of_anti h) hm

theorem chainBound (hl : MahloStat l) (hm : m.IsRegular) : ChainBound (frame m l) l :=
  fun _ hs => (card_lt_of_anti hl hm hs).le

theorem keepsRegular (hl : MahloStat l) (hm : m.IsRegular) : KeepsRegular (frame m l) l :=
  WeakBounds.Forcing.keeps_regular hl.1.isRegular fun _ hs => card_lt_of_anti hl hm hs

/-- `R(m,l)` preserves every cardinal `b ≥ l`. -/
theorem preserves_of_lt (hl : MahloStat l) (hm : m.IsRegular) {b : Cardinal.{u}} (hb : l ≤ b) :
    Preserves (frame m l) b := by
  rcases hb.lt_or_eq with hb | rfl
  · exact WeakBounds.Forcing.chain_preserves (chainBound hl hm) hl.1.aleph0_lt.le hb
  · exact (keepsRegular hl hm).preserves

/-! ### Closure -/

theorem directedBelow (hm : m.IsRegular) : DirectedBelow m (Cond m l) := by
  intro I hI p hp
  have hdir : DirectedOn (· ≥ ·) (range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hp i j
    exact ⟨p k, ⟨k, rfl⟩, hk.1, hk.2⟩
  obtain ⟨q, hq⟩ := Cond.exists_lowerBound_directed hm hdir (mk_range_le.trans_lt hI)
  exact ⟨q, fun i => hq _ ⟨i, rfl⟩⟩

theorem closedBelow (hm : m.IsRegular) : ClosedBelow m (Cond m l) :=
  (directedBelow hm).closed

theorem distributes (hm : m.IsRegular) {J : Type u} (hJ : #J < m) :
    Distributes (frame m l) J := by
  refine WeakBounds.Forcing.directed_distributes ?_ hJ
  intro I hI p hp
  obtain ⟨q, hq⟩ := directedBelow (l := l) hm I hI (fun i => (p i).val) hp
  exact ⟨⟨q⟩, hq⟩

/-- `R(m,l)` preserves every cardinal `b ≤ m`. -/
theorem preserves_of_le (hm : m.IsRegular) {b : Cardinal.{u}} (hb : b ≤ m) :
    Preserves (frame m l) b :=
  WeakBounds.Forcing.preserves_of_distributes fun _ hI => distributes hm (hI.trans_le hb)

/-! ### The product projection -/

section Pair

variable {c : Node l} (hκ : κ.ord = lab m l c) (hc : ValidNode m l c)

/-- The order of `R(m,l)↾t × R(κ,l)` pulled back to `R(m,l)`, as a frame. -/
def pairFrame (t : Ordinal.{u}) : Frame (Cond m l) where
  le q p := Cond.PairLE hκ hc t q p
  refl p := Cond.pairLE_refl hκ hc t p
  trans h₁ h₂ := Cond.PairLE.trans hκ hc h₁ h₂

/-- **The product projection**: for `t ≤ lab c`, `p ↦ (p.restrict t, Cond.sub p)` is a
projection of `R(m,l)`. -/
theorem projects_pair (hm : m.IsRegular) {t : Ordinal.{u}} (ht : t ≤ lab m l c) :
    Projects (frame m l) (pairFrame hκ hc t) :=
  ⟨fun h => Cond.pairLE_of_le hκ hc h, fun h => Cond.exists_le_pairLE hm hκ hc ht h⟩

end Pair

end ForcingToolkit.BV.Collapse
