/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Max
public import ForcingToolkit.BV.Radin.System
public import ForcingToolkit.BV.Radin.PrikryType

/-!
# Radin forcing `R_u`: conditions, extension and direct extension

Fix a measure system `S`, a top point `u` and a lower bound `lo`. A condition of `R_u` above
`lo` is a finite increasing list of entries `(w₀, B₀), …, (w_{n-1}, B_{n-1}), (u, A)`, all points
with critical ordinal above `lo`, where each set is legal for its point and lies in the gap
between the previous point and its own point (Gitik, Handbook §5, Def. 5.4; Cummings, TAMS 329
(1992) §3). We store a condition as the finite set of its points together with a function
assigning each point its set; the order of the list is the order of the critical ordinals, which
are pairwise distinct.

`q ≤ p` (q is stronger) iff every point of `p` is a point of `q`, and every point `x` of `q`
lies in the gap of `p` closed by `nxt p x`, the least point of `p` at or above `x`: its set
shrinks into the set of `nxt p x`, and if `x` is new it is a member of that set. `q ≤* p` (direct
extension) iff moreover no point is added.

## Main definitions

* `Cond S u lo`, its `Preorder` and `PrikryType` instances.
* `Cond.nxt`: the point of `p` closing the gap of `x`.
* `Cond.top S u lo A`: the condition `⟨(u, A)⟩` with no points below `u`.

## Search record (25 Dec 2026)

No Radin forcing exists in any proof assistant (see `System.lean`; also Isabelle AFP, Mizar,
Coq, Agda, Metamath per `FORMAL-BASE-SEARCH.md` v0.2). The only Prikry-type poset formalised is
xccElephant `Erdos623/Prikry/Prikry.lean` (`prikryPoset`: a finite stem and one measure-one set,
inside a model `M ⊨ ZFC`), which is the special case of one measure and no stems below points.
Its representation (`opairM s A`, internal finite sets) cannot hold the gap structure, so this
module is new.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem

variable {S : MeasureSystem.{u}}

variable (S) in
/-- A condition of Radin forcing `R_u` with all points above `lo`. -/
@[ext]
structure Cond (u : S.Pt) (lo : Ordinal.{u}) where
  /-- The points of the condition, including the top point `u`. -/
  pts : Finset S.Pt
  /-- The set attached to each point (empty off `pts`). -/
  sets : S.Pt → Set S.Pt
  top_mem : u ∈ pts
  crit_gt : ∀ x ∈ pts, lo < S.crit x
  crit_le : ∀ x ∈ pts, S.crit x ≤ S.crit u
  inj : Set.InjOn S.crit pts
  legal : ∀ x ∈ pts, S.Legal x (sets x)
  gap : ∀ x ∈ pts, ∀ y ∈ sets x, lo < S.crit y ∧ S.crit y < S.crit x ∧
    ∀ z ∈ pts, S.crit z < S.crit x → S.crit z < S.crit y
  sets_out : ∀ x ∉ pts, sets x = ∅

namespace Cond

variable {u : S.Pt} {lo : Ordinal.{u}}

/-! ### The gap of a point -/

/-- `IsNxt p x z`: `z` is the least point of `p` with critical ordinal at least that of `x`. -/
def IsNxt (p : Cond S u lo) (x z : S.Pt) : Prop :=
  z ∈ p.pts ∧ S.crit x ≤ S.crit z ∧ ∀ z' ∈ p.pts, S.crit x ≤ S.crit z' → S.crit z ≤ S.crit z'

theorem exists_isNxt (p : Cond S u lo) {x : S.Pt} (hx : S.crit x ≤ S.crit u) :
    ∃ z, p.IsNxt x z := by
  classical
  have hne : (p.pts.filter fun z => S.crit x ≤ S.crit z).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨p.top_mem, hx⟩⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ S.crit hne
  obtain ⟨hzp, hxz⟩ := Finset.mem_filter.mp hz
  exact ⟨z, hzp, hxz, fun z' hz' hxz' => hmin z' (Finset.mem_filter.mpr ⟨hz', hxz'⟩)⟩

theorem IsNxt.unique {p : Cond S u lo} {x z z' : S.Pt} (h : p.IsNxt x z) (h' : p.IsNxt x z') :
    z = z' :=
  p.inj h.1 h'.1 (le_antisymm (h.2.2 z' h'.1 h'.2.1) (h'.2.2 z h.1 h.2.1))

open Classical in
/-- The point of `p` closing the gap that contains `x` (junk value `u` above `u`). -/
noncomputable def nxt (p : Cond S u lo) (x : S.Pt) : S.Pt :=
  if h : ∃ z, p.IsNxt x z then h.choose else u

theorem nxt_spec (p : Cond S u lo) {x : S.Pt} (hx : S.crit x ≤ S.crit u) :
    p.IsNxt x (p.nxt x) := by
  have h := p.exists_isNxt hx
  simp only [nxt, h, dite_true]; exact h.choose_spec

theorem nxt_eq (p : Cond S u lo) {x z : S.Pt} (h : p.IsNxt x z) : p.nxt x = z :=
  (p.nxt_spec (h.2.1.trans (p.crit_le z h.1))).unique h

theorem nxt_mem (p : Cond S u lo) {x : S.Pt} (hx : S.crit x ≤ S.crit u) : p.nxt x ∈ p.pts :=
  (p.nxt_spec hx).1

theorem crit_le_nxt (p : Cond S u lo) {x : S.Pt} (hx : S.crit x ≤ S.crit u) :
    S.crit x ≤ S.crit (p.nxt x) :=
  (p.nxt_spec hx).2.1

theorem isNxt_self (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) : p.IsNxt x x :=
  ⟨hx, le_rfl, fun _ _ h => h⟩

@[simp] theorem nxt_self (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) : p.nxt x = x :=
  p.nxt_eq (p.isNxt_self hx)

theorem nxt_top (p : Cond S u lo) : p.nxt u = u := p.nxt_self p.top_mem

/-- Gaps compose: if every point of `p` is a point of `q`, the gap of `p` containing the
`q`-gap-closer of `x` is the gap of `p` containing `x`. -/
theorem nxt_nxt {p q : Cond S u lo} (hpq : p.pts ⊆ q.pts) {x : S.Pt} (hx : S.crit x ≤ S.crit u) :
    p.nxt (q.nxt x) = p.nxt x := by
  have hq := q.nxt_spec hx
  have hp := p.nxt_spec hx
  apply p.nxt_eq
  refine ⟨hp.1, hq.2.2 _ (hpq hp.1) hp.2.1, fun z' hz' hle => hp.2.2 z' hz' (hq.2.1.trans hle)⟩

/-! ### The order -/

/-- `q ≤ p`: `q` is obtained from `p` by shrinking sets and adding points from them. -/
instance instLE : LE (Cond S u lo) where
  le q p := p.pts ⊆ q.pts ∧
    ∀ x ∈ q.pts, q.sets x ⊆ p.sets (p.nxt x) ∧ (x ∉ p.pts → x ∈ p.sets (p.nxt x))

theorem le_def {p q : Cond S u lo} : q ≤ p ↔ p.pts ⊆ q.pts ∧
    ∀ x ∈ q.pts, q.sets x ⊆ p.sets (p.nxt x) ∧ (x ∉ p.pts → x ∈ p.sets (p.nxt x)) := Iff.rfl

theorem le_refl' (p : Cond S u lo) : p ≤ p :=
  ⟨subset_rfl, fun x hx => ⟨by rw [p.nxt_self hx], fun h => absurd hx h⟩⟩

theorem le_trans' {p q r : Cond S u lo} (hrq : r ≤ q) (hqp : q ≤ p) : r ≤ p := by
  refine ⟨hqp.1.trans hrq.1, fun x hx => ?_⟩
  have hxu := r.crit_le x hx
  have hnn : p.nxt (q.nxt x) = p.nxt x := nxt_nxt hqp.1 hxu
  have hqx := q.nxt_mem hxu
  refine ⟨(hrq.2 x hx).1.trans (hnn ▸ (hqp.2 _ hqx).1), fun hxp => ?_⟩
  by_cases hxq : x ∈ q.pts
  · exact (hqp.2 x hxq).2 hxp
  · exact hnn ▸ (hqp.2 _ hqx).1 ((hrq.2 x hx).2 hxq)

instance instPreorder : Preorder (Cond S u lo) where
  le_refl := le_refl'
  le_trans _ _ _ h₁ h₂ := le_trans' h₁ h₂

/-- Sets of old points shrink. -/
theorem sets_subset_of_le {p q : Cond S u lo} (h : q ≤ p) {x : S.Pt} (hx : x ∈ p.pts) :
    q.sets x ⊆ p.sets x := by
  have := (h.2 x (h.1 hx)).1; rwa [p.nxt_self hx] at this

/-- The direct order: extension without new points. -/
instance instPrikryType : Prikry.PrikryType (Cond S u lo) where
  dle q p := q ≤ p ∧ q.pts = p.pts
  dle_refl p := ⟨le_refl' p, rfl⟩
  dle_trans h₁ h₂ := ⟨le_trans' h₁.1 h₂.1, h₁.2.trans h₂.2⟩
  le_of_dle h := h.1

open Prikry in
theorem dle_iff {p q : Cond S u lo} : q ≤* p ↔ q ≤ p ∧ q.pts = p.pts := Iff.rfl

open Prikry in
/-- Direct extension, concretely: same points, smaller sets. -/
theorem dle_iff_sets {p q : Cond S u lo} :
    q ≤* p ↔ q.pts = p.pts ∧ ∀ x ∈ p.pts, q.sets x ⊆ p.sets x := by
  constructor
  · rintro ⟨hle, heq⟩
    exact ⟨heq, fun x hx => sets_subset_of_le hle hx⟩
  · rintro ⟨heq, hsub⟩
    refine ⟨⟨heq.symm.subset, fun x hx => ?_⟩, heq⟩
    have hxp : x ∈ p.pts := heq ▸ hx
    exact ⟨by rw [p.nxt_self hxp]; exact hsub x hxp, fun h => absurd hxp h⟩

/-! ### Conditions with only the top point -/

/-- The condition `⟨(u, A)⟩`, for a legal set `A` of `u` above `lo`. -/
noncomputable def top (u : S.Pt) (lo : Ordinal.{u}) (hu : lo < S.crit u) (A : Set S.Pt)
    (hA : S.Legal u A) (hAgap : ∀ y ∈ A, lo < S.crit y ∧ S.crit y < S.crit u) : Cond S u lo := by
  classical
  exact
  { pts := {u}
    sets := fun x => if x = u then A else ∅
    top_mem := Finset.mem_singleton_self u
    crit_gt := fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hu
    crit_le := fun x hx => by rw [Finset.mem_singleton.mp hx]
    inj := fun x hx y hy _ => by
      rw [Finset.mem_coe, Finset.mem_singleton] at hx hy; rw [hx, hy]
    legal := fun x hx => by
      rw [Finset.mem_singleton.mp hx]; simpa using hA
    gap := fun x hx y hy => by
      rw [Finset.mem_singleton.mp hx] at hy ⊢
      simp only [ite_true] at hy
      refine ⟨(hAgap y hy).1, (hAgap y hy).2, fun z hz hzu => ?_⟩
      rw [Finset.mem_singleton.mp hz] at hzu; exact absurd hzu (lt_irrefl _)
    sets_out := fun x hx => by
      have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_singleton_self u)
      simp [hxu] }

/-- `p` has no points below the top. -/
def IsTop (p : Cond S u lo) : Prop := p.pts = {u}

end Cond

end ForcingToolkit.Radin
