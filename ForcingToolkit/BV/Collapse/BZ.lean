module

public import ForcingToolkit.BV.Collapse.Subtree
public import ForcingToolkit.BV.Collapse.Root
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
* `exists_onto_root`, `not_preserves`, `forces_eq_succ`: `R(m,l)` keeps `m` and `l` cardinals and
  collapses every `b` with `m < b < l` onto `m`, i.e. it forces `l = m⁺` (paper, Lemma 4.2).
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

/-! ### Collapsing: `R(m,l)` forces `l = m⁺` -/

section Collapse

open Propagation (Points)
open WeakBounds.Forcing (MapName close)

/-- The generic function at the root positions `([], b, i, ξ)`, read through `G`, maps `m`
onto any `Y` that `G` covers with values below `b` (compare galvin's `collapse_onto`). -/
theorem exists_onto_root (hm : m.IsRegular) (hml : m ≤ l) {b i : Coord l}
    (hb : m.ord ≤ ord b) (hr : RegLabel (ord b)) (hi : ord i < m.ord) {Y : Type u}
    (G : Coord l → Y) (hG : ∀ y, ∃ v, ord v < ord b ∧ G v = y) (p : Cond m l) :
    ∃ f : MapName (frame m l) p (Points m) Y, f.Onto := by
  let X := rootPos hml b i hb hr hi
  let A (ξ : Points m) (y : Y) (q : Cond m l) : Prop := ∃ v, q.val (X ξ) = some v ∧ G v = y
  have hA {ξ : Points m} {y : Y} {q z : Cond m l} (hz : z ≤ q) (h : A ξ y q) : A ξ y z := by
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, hz _ _ hv, rfl⟩
  have holds {ξ : Points m} {y : Y} {q : Cond m l} (h : A ξ y q) :
      (close (frame m l) (A ξ y)).holds q :=
    fun z hz => ⟨z, le_refl z, hA hz h⟩
  have hv0 : ord i < ord b := hi.trans_le hb
  refine ⟨⟨fun ξ y => close (frame m l) (A ξ y), ?_, ?_⟩, ?_⟩
  · intro q _ ξ y y' a a'
    obtain ⟨r, hr', v, hv, rfl⟩ := a q (le_refl q)
    obtain ⟨s, hs, v', hv', rfl⟩ := a' r hr'
    have hsv : s.val (X ξ) = some v := hs _ _ hv
    rw [hsv] at hv'
    cases hv'
    rfl
  · intro ξ q _
    cases hq : q.val (X ξ) with
    | none =>
      obtain ⟨z, hz, hzv⟩ := Cond.exists_le_val_eq hm q hq (v := i) hv0
      exact ⟨z, hz, G i, holds ⟨i, hzv, rfl⟩⟩
    | some v => exact ⟨q, le_refl q, G v, holds ⟨v, hq, rfl⟩⟩
  · intro y q _
    obtain ⟨v, hv, rfl⟩ := hG y
    obtain ⟨ξ, hξ⟩ := Cond.exists_rootPos_free hml b i hb hr hi q
    obtain ⟨z, hz, hzv⟩ := Cond.exists_le_val_eq hm q hξ hv
    exact ⟨z, hz, ξ, holds ⟨v, hzv, rfl⟩⟩

/-- `R(m,l)` collapses every cardinal `b` with `m < b < l` onto `m`. -/
theorem not_preserves (hm : m.IsRegular) (hl : l.IsInaccessible) {b : Cardinal.{u}}
    (hmb : m < b) (hbl : b < l) : ¬ Preserves (frame m l) b := by
  intro h
  have hml : m ≤ l := (hmb.trans hbl).le
  have hb0 : ℵ₀ ≤ b := hm.aleph0_le.trans hmb.le
  have hsl : Order.succ b < l := hl.isStrongLimit.isSuccLimit.succ_lt hbl
  have h0m : (0 : Ordinal.{u}) < m.ord := by
    simpa using Cardinal.ord_lt_ord.mpr (aleph0_pos.trans_le hm.aleph0_le)
  have h0b : (0 : Ordinal.{u}) < b.ord := h0m.trans (Cardinal.ord_lt_ord.mpr hmb)
  have hbl' : b.ord < l.ord := Cardinal.ord_lt_ord.mpr hbl
  let b' : Coord l := toCoord (Order.succ b).ord (Cardinal.ord_lt_ord.mpr hsl)
  have hb' : ord b' = (Order.succ b).ord := ord_toCoord _ _
  let i : Coord l := toCoord 0 (h0m.trans_le (Cardinal.ord_le_ord.mpr hml))
  open Classical in
  let G (v : Coord l) : Points b := if h : ord v < b.ord then toCoord (ord v) h else toCoord 0 h0b
  have hG (y : Points b) : ∃ v, ord v < ord b' ∧ G v = y := by
    refine ⟨toCoord (ord y) ((ord_lt y).trans hbl'), ?_, ?_⟩
    · rw [ord_toCoord, hb']
      exact (ord_lt y).trans_le (Cardinal.ord_le_ord.mpr (Order.le_succ b))
    · have hy : ord (toCoord (o := l.ord) (ord y) ((ord_lt y).trans hbl')) < b.ord := by
        rw [ord_toCoord]
        exact ord_lt y
      simp only [G, hy, ↓reduceDIte]
      exact ord_injective (by simp)
  obtain ⟨f, hf⟩ := exists_onto_root hm hml (b := b') (i := i)
    (by rw [hb']; exact Cardinal.ord_le_ord.mpr (hmb.le.trans (Order.le_succ b)))
    (by rw [hb']; exact regLabel_ord (Cardinal.isRegular_succ hb0))
    (by simp only [i, ord_toCoord]; exact h0m) G hG (Cond.top hm.aleph0_le)
  exact h (Points m) (by rw [Cardinal.mk_ord_toType]; exact hmb) _ f hf

/-- **`R(m,l)` forces `l = m⁺`** (paper, Lemma 4.2): for regular `m < l` with `l` Mahlo, `m`
and `l` stay cardinals and every cardinal strictly between them is collapsed onto `m`. -/
theorem forces_eq_succ (hm : m.IsRegular) (hl : MahloStat l) :
    Preserves (frame m l) m ∧ Preserves (frame m l) l ∧
      ∀ b : Cardinal.{u}, m < b → b < l → ¬ Preserves (frame m l) b :=
  ⟨preserves_of_le hm le_rfl, preserves_of_lt hl hm le_rfl,
    fun _ hmb hbl => not_preserves hm hl.1 hmb hbl⟩

end Collapse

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
