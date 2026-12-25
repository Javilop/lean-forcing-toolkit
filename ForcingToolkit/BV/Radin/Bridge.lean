/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Prikry
public import ForcingToolkit.BV.Radin.Centered
public import ForcingToolkit.BV.LargeCardinal.Centered
public import WeakBounds.Fusion

/-!
# Bridges: BZ's Baire theorem and Boolean values, WP-A's centred forcings, and the Prikry
property of Radin forcing

The combinatorial modules of `ForcingToolkit.BV.Radin` need only Mathlib. This module connects
them to the bases of the BV package:

* SerafimBatzoglou/supercompact-galvin `e1705c5` (BZ): `WeakBounds.ClosedBelow` is literally
  `DirectClosedAt` on a direct cone, and BZ's transfinite Baire theorem `WeakBounds.refine_many`
  turns direct closure plus the Prikry property into decisiveness (`decisiveAt_of_directClosedAt`).
  This discharges the hypothesis `hBaire` of `Radin.Cond.prikryAt_of_top`.
* BZ's Boolean-valued forcing: a Mathlib preorder is a `WeakBounds.Forcing.Frame`
  (`frameOf`), and the Prikry property says that every regular open truth value
  `a : Truth (frameOf P)` is decided by a direct extension (`PrikryAt.decide_truth`).
* WP-A's `ForcingToolkit.BV.CenteredBy` and `CenteredBy.chainBound`: Radin forcing is centred by
  its stems, so its antichains have at most `#(range stem)` elements (`Cond.chainBound_stems`).

## Main results

* `Prikry.decisiveAt_of_directClosedAt`: Prikry property at the direct extensions of `p` plus
  `κ`-closure of the direct order below `p` gives decisiveness for `< κ` open sets (core of
  E, Cor. 6.7; paper #739 v2, §7 "Direct closure", last paragraph).
* `Radin.Cond.prikryAt_all_of_top`: the Prikry property of every `R_v` from the top-only case.
* `Radin.Cond.decisiveAt_of_prikry`: in `R_u`, every condition `p` is decisive below the least
  critical cardinal of its nontrivial points, hence adds no new subsets below it
  (`Prikry.DecisiveAt.mem_iInter_of_dense`, `Prikry.DecisiveAt.reduce_prod`).
* `Radin.Cond.distributes_of_prikry`: the same as BZ's `Distributes`, the input of BZ's
  preservation lemmas.

## Search record (25 Dec 2026)

BZ `WeakBounds/Fusion.lean`: `ClosedBelow`, `refine_many` (reused); `WeakBounds/Truth.lean`:
`Frame`, `Truth`, `Truth.neg`, `Truth.decide` (reused); no frame built from a Mathlib preorder
(GitHub code search "Frame" in the repository: structure fields only; `WeakBounds/Preparation.lean`
goes the other way, `Cond R` from a frame). WP-A `ForcingToolkit/BV/LargeCardinal/Centered.lean`:
`CenteredBy`, `chainBound` (reused). New here: the bridges themselves.
-/

@[expose] public section

namespace ForcingToolkit

universe u

open Cardinal WeakBounds WeakBounds.Forcing

namespace Prikry

variable {P : Type u} [Preorder P] [PrikryType P]

/-- `DirectClosedAt` is BZ's `ClosedBelow` on the direct cone. -/
theorem directClosedAt_iff_closedBelow {κ : Cardinal.{u}} {p : P} :
    DirectClosedAt κ p ↔ WeakBounds.ClosedBelow κ (DCone p) := Iff.rfl

/-- **Decisiveness from direct closure** (transfinite Baire argument, by BZ's `refine_many` on
the direct cone): if the direct order below `p` is `κ`-closed and every direct extension of `p`
has the Prikry property, then fewer than `κ` open sets are decided by one direct extension. -/
theorem decisiveAt_of_directClosedAt {κ : Cardinal.{u}} {p : P} (hcl : DirectClosedAt κ p)
    (hpr : ∀ q, q ≤* p → PrikryAt q) : DecisiveAt κ p := by
  intro I hI D hD
  have dense : ∀ (i : I) (q : DCone p), ∃ q' : DCone p, q' ≤ q ∧ Decides (D i) q'.val := by
    intro i q
    obtain ⟨r, hr, hdec⟩ := hpr q.val q.val_dle (D i) (hD i)
    exact ⟨⟨toDirect r, dle_trans' hr q.val_dle⟩, hr, hdec⟩
  have keep : ∀ (i : I) (q q' : DCone p), q' ≤ q → Decides (D i) q.val →
      Decides (D i) q'.val :=
    fun i q q' h hq => hq.of_le (hD i) (le_of_dle' h)
  obtain ⟨q, _, hq⟩ := WeakBounds.refine_many (P := DCone p) hcl hI
    (fun i q => Decides (D i) q.val) dense keep (DCone.top p)
  exact ⟨q.val, q.val_dle, hq⟩

/-- A Mathlib preorder as a BZ frame (smaller is stronger in both). -/
def frameOf (P : Type u) [Preorder P] : Frame P where
  le := (· ≤ ·)
  refl := le_refl
  trans h₁ h₂ := le_trans h₁ h₂

omit [PrikryType P] in
/-- The open set of a BZ truth value is a lower set. -/
theorem isLowerSet_holds (a : Truth (frameOf P)) : IsLowerSet {q | a.holds q} :=
  fun _ _ hba ha => a.down hba ha

/-- **The Prikry property for Boolean values**: every regular open truth value is decided by a
direct extension. -/
theorem PrikryAt.decide_truth {p : P} (h : PrikryAt p) (a : Truth (frameOf P)) :
    ∃ q, q ≤* p ∧ (a.holds q ∨ a.neg.holds q) := by
  obtain ⟨q, hq, hdec⟩ := h {q | a.holds q} (isLowerSet_holds a)
  refine ⟨q, hq, ?_⟩
  rcases hdec with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr => h r hr

/-- Decisiveness for Boolean values: fewer than `κ` truth values are decided by one direct
extension. -/
theorem DecisiveAt.decide_truths {κ : Cardinal.{u}} {p : P} (h : DecisiveAt κ p) {I : Type u}
    (hI : #I < κ) (a : I → Truth (frameOf P)) :
    ∃ q, q ≤* p ∧ ∀ i, (a i).holds q ∨ (a i).neg.holds q := by
  obtain ⟨q, hq, hdec⟩ := h hI (fun i => {q | (a i).holds q}) (fun i => isLowerSet_holds (a i))
  refine ⟨q, hq, fun i => ?_⟩
  rcases hdec i with h | h
  · exact Or.inl h
  · exact Or.inr fun r hr => h r hr

/-- **No new small subsets, in BZ's form**: if every condition is decisive below `κ`, the
forcing is `J`-distributive (`WeakBounds.Forcing.Distributes`) for every `#J < κ`. -/
theorem distributes_of_decisiveAt {κ : Cardinal.{u}} (h : ∀ p : P, DecisiveAt κ p) {J : Type u}
    (hJ : #J < κ) : Distributes (frameOf P) J := by
  intro D hd ho p
  obtain ⟨q, hq, hmem⟩ := DecisiveAt.mem_iInter_of_dense (h p) hJ (fun j => {q | D j q})
    (fun j _ _ hba ha => ho j _ _ hba ha) fun j r => hd j r
  exact ⟨q, le_of_dle' hq, fun j => Set.mem_iInter.mp hmem j⟩

end Prikry

namespace Radin

open MeasureSystem Prikry

variable {S : MeasureSystem.{u}}

namespace Cond

/-- **The Prikry property of Radin forcing, from the top-only case.** -/
theorem prikryAt_all_of_top
    (htop : ∀ v : S.Pt, (∀ w : S.Pt, S.crit w < S.crit v → ∀ β (p : Cond S w β), PrikryAt p) →
      ∀ β (q : Cond S v β), q.IsTop → PrikryAt q) :
    ∀ (v : S.Pt) (β : Ordinal.{u}) (p : Cond S v β), PrikryAt p :=
  prikryAt_of_top (fun _ _ _ _ hcl hpr => decisiveAt_of_directClosedAt hcl hpr) htop

variable {u : S.Pt} {lo : Ordinal.{u}}

/-- **Direct closure and the Prikry property give decisiveness** (E, Cor. 6.7, for `R_u`): if
`R_u` has the Prikry property, every condition `p` decides fewer than `κ` open sets by one direct
extension, where `κ` is at most the critical cardinal of every nontrivial point of `p`. -/
theorem decisiveAt_of_prikry (hpr : ∀ q : Cond S u lo, PrikryAt q) (p : Cond S u lo)
    {κ : Cardinal.{u}} (hκ : ∀ x ∈ p.pts, (S.meas x).Nonempty → κ ≤ (S.crit x).card) :
    DecisiveAt κ p :=
  decisiveAt_of_directClosedAt (p.directClosedAt hκ) fun q _ => hpr q

/-- **The forcing `R_u` above `lo` adds no subsets of small sets** (E, Cor. 6.7, in BZ's form):
if `R_u` has the Prikry property and `κ` is at most the critical cardinal of every nontrivial point
above `lo`, then conditions above `lo` form a `J`-distributive forcing for every `#J < κ`. -/
theorem distributes_of_prikry (hpr : ∀ q : Cond S u lo, PrikryAt q) {κ : Cardinal.{u}}
    (hκ : ∀ x : S.Pt, lo < S.crit x → (S.meas x).Nonempty → κ ≤ (S.crit x).card) {J : Type u}
    (hJ : #J < κ) : Distributes (frameOf (Cond S u lo)) J :=
  distributes_of_decisiveAt (fun p => decisiveAt_of_prikry hpr p fun x hx hne =>
    hκ x (p.crit_gt x hx) hne) hJ

/-- **`R_u` is centred by its stems**, in the sense of WP-A's `CenteredBy` on BZ frames. -/
theorem centeredBy_stems :
    ForcingToolkit.BV.CenteredBy (frameOf (Cond S u lo)) #(Set.range (stem : Cond S u lo → _)) := by
  refine ⟨Set.range (stem : Cond S u lo → _), fun c => {p | p.stem = c.1}, le_rfl,
    fun p => ⟨⟨p.stem, p, rfl⟩, rfl⟩, fun c t hne ht => ?_⟩
  obtain ⟨r, hr⟩ := exists_dle_of_stem_eq t hne fun p hp q hq =>
    (show p.stem = c.1 from ht hp).trans (show q.stem = c.1 from ht hq).symm
  exact ⟨r, fun q hq => le_of_dle' (hr q hq)⟩

/-- **Chain condition of `R_u`**: antichains have at most as many elements as there are stems. -/
theorem chainBound_stems :
    ChainBound (frameOf (Cond S u lo)) #(Set.range (stem : Cond S u lo → _)) :=
  centeredBy_stems.chainBound

end Cond

end Radin

end ForcingToolkit
