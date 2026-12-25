/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Cond

/-!
# Direct closure of Radin forcing

Direct extensions add no points, so a `≤*`-decreasing sequence below `p` has the points of `p`
throughout, and a lower bound is obtained by intersecting, point by point, the attached sets.
The intersection stays measure-one by completeness of the measures of each nontrivial point.
Hence the direct order below `p` is `κ`-closed for every `κ` at most the critical cardinal of
every nontrivial point of `p` (Gitik, Handbook §5, Lemma 5.5; E, p. 24 and Cor. 6.7 for cones;
paper #739 v2, §7 "Direct closure", first two bullets, here without collapses).

## Main result

* `Cond.directClosedAt`: `DirectClosedAt κ p` whenever `κ ≤ crit x` for every nontrivial point
  `x` of `p`.

## Search record (25 Dec 2026)

SerafimBatzoglou/supercompact-galvin `e1705c5` `WeakBounds/Fusion.lean` has `ClosedBelow` and
`refine_many` (the target shape: `DirectClosedAt` is the body of `ClosedBelow` on `DCone p`), and
closure of `Col` and products; PaperLib `73c76b4` `SetTheory/Forcing/Closure.lean` has
`IsClosedBelow`; neither has Radin or Prikry closure. xccElephant `Erdos623/Prikry/Prikry.lean` proves no direct
closure (plain Prikry forcing over one measure only needs `κ`-completeness inline). New.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

variable {S : MeasureSystem.{u}} {u : S.Pt} {lo : Ordinal.{u}}

namespace Cond

/-- The pointwise intersection of a nonempty family of direct extensions of `p` indexed by a
type of small cardinality. -/
noncomputable def dInter (p : Cond S u lo) {I : Type u} (i₀ : I)
    (g : I → Cond S u lo) (hg : ∀ i, g i ≤* p)
    (hI : ∀ x ∈ p.pts, (S.meas x).Nonempty → #I < (S.crit x).card) : Cond S u lo where
  pts := p.pts
  sets x := ⋂ i, (g i).sets x
  top_mem := p.top_mem
  crit_gt := p.crit_gt
  crit_le := p.crit_le
  inj := p.inj
  legal x hx := by
    have hxi : ∀ i, x ∈ (g i).pts := fun i => ((dle_iff_sets.mp (hg i)).1).symm ▸ hx
    refine ⟨?_, fun h => ((g i₀).legal x (hxi i₀)).2 (h.mono (Set.iInter_subset _ i₀))⟩
    by_cases hne : (S.meas x).Nonempty
    · exact F_iInter (hI x hx hne) fun i => ((g i).legal x (hxi i)).1
    · exact mem_F_of_meas_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne) _
  gap x hx y hy := by
    have := (g i₀).gap x (((dle_iff_sets.mp (hg i₀)).1).symm ▸ hx) y (Set.mem_iInter.mp hy i₀)
    refine ⟨this.1, this.2.1, fun z hz => this.2.2 z ?_⟩
    exact ((dle_iff_sets.mp (hg i₀)).1).symm ▸ hz
  sets_out x hx := by
    have hx₀ : x ∉ (g i₀).pts := fun h => hx (((dle_iff_sets.mp (hg i₀)).1) ▸ h)
    exact Set.eq_empty_of_subset_empty ((g i₀).sets_out x hx₀ ▸ Set.iInter_subset _ i₀)

theorem dInter_dle (p : Cond S u lo) {I : Type u} (i₀ : I)
    (g : I → Cond S u lo) (hg : ∀ i, g i ≤* p)
    (hI : ∀ x ∈ p.pts, (S.meas x).Nonempty → #I < (S.crit x).card) (i : I) :
    p.dInter i₀ g hg hI ≤* g i := by
  refine dle_iff_sets.mpr ⟨((dle_iff_sets.mp (hg i)).1).symm, fun x _ => ?_⟩
  exact Set.iInter_subset (fun i => (g i).sets x) i

theorem dInter_dle_top (p : Cond S u lo) {I : Type u} (i₀ : I)
    (g : I → Cond S u lo) (hg : ∀ i, g i ≤* p)
    (hI : ∀ x ∈ p.pts, (S.meas x).Nonempty → #I < (S.crit x).card) :
    p.dInter i₀ g hg hI ≤* p :=
  dle_trans' (p.dInter_dle i₀ g hg hI i₀) (hg i₀)

/-- **Direct closure.** The direct order below `p` is `κ`-closed whenever `κ` is at most the
critical cardinal of every nontrivial point of `p`. (No antitonicity is needed: any family of
fewer than `κ` direct extensions of `p` has a common direct extension.) -/
theorem directClosedAt (p : Cond S u lo) {κ : Cardinal.{u}}
    (hκ : ∀ x ∈ p.pts, (S.meas x).Nonempty → κ ≤ (S.crit x).card) : DirectClosedAt κ p := by
  intro I _ _ hIκ f _
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨DCone.top p, fun i => (hI.false i).elim⟩
  have hI : ∀ x ∈ p.pts, (S.meas x).Nonempty → #I < (S.crit x).card :=
    fun x hx hne => hIκ.trans_le (hκ x hx hne)
  let g : I → Cond S u lo := fun i => (f i).val
  have hg : ∀ i, g i ≤* p := fun i => (f i).val_dle
  exact ⟨⟨toDirect (p.dInter i₀ g hg hI), p.dInter_dle_top i₀ g hg hI⟩,
    fun i => p.dInter_dle i₀ g hg hI i⟩

end Cond

end ForcingToolkit.Radin
