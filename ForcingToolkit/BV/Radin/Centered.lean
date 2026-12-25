/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
public import ForcingToolkit.BV.Radin.Cond

/-!
# The stems of Radin forcing

The *stem* of a condition of Radin forcing is: the points of a condition and the sets attached to the
points below the top. Conditions with one stem differ only in the top measure-one set, and
finitely many of them have a common *direct* extension, by intersecting their top sets (Gitik,
Handbook §5, Lemma 5.7: `R_u` is `κ⁺`-c.c.; E, Lemma 6.8 for cones; paper #739 v2, Lemma
`lower`, here without collapses and guiding functions).

So the conditions with one stem form a centred set, and `R_u` is centred by its stems; the
antichain bound is then WP-A's `ForcingToolkit.BV.CenteredBy.chainBound` (on BZ frames), applied
in `ForcingToolkit/BV/Radin/Bridge.lean`.

## Main results

* `ForcingToolkit.Radin.Cond.stem`, `Cond.stemMeet`, `Cond.exists_dle_of_stem_eq`.

## Search record (25 Dec 2026)

PaperLib `73c76b4` `SetTheory/Forcing/ChainCondition.lean`: `HasChainCondition`, `HasCCC`,
`IsKnaster`, no centred posets. TauCeti HEAD `a95df79` has `Set.IsCentered` on Lean
`v4.38.0-rc2` (not importable). The generic notion `CenteredBy` with its antichain bound already
exists in this toolkit (`ForcingToolkit/BV/LargeCardinal/Centered.lean`, WP-A, on BZ frames) and is
reused, not repeated. The stem computation for Radin forcing is new.
-/

@[expose] public section

namespace ForcingToolkit

universe u

open Cardinal

namespace Radin

open MeasureSystem Prikry

variable {S : MeasureSystem.{u}} {u : S.Pt} {lo : Ordinal.{u}}

namespace Cond

open Classical in
/-- The stem of a condition: its points and the sets attached to the points below the top. -/
noncomputable def stem (p : Cond S u lo) : Finset S.Pt × (S.Pt → Set S.Pt) :=
  (p.pts, fun x => if x = u then ∅ else p.sets x)

theorem pts_eq_of_stem_eq {p q : Cond S u lo} (h : p.stem = q.stem) : p.pts = q.pts :=
  congrArg Prod.fst h

theorem sets_eq_of_stem_eq {p q : Cond S u lo} (h : p.stem = q.stem) {x : S.Pt} (hx : x ≠ u) :
    p.sets x = q.sets x := by
  have := congrFun (congrArg Prod.snd h) x
  simpa [stem, hx] using this

open Classical in
/-- The common direct extension of a nonempty finite family of conditions with one stem: keep
the stem and intersect the top sets. -/
noncomputable def stemMeet (s : Finset (Cond S u lo)) (r₀ : Cond S u lo) (hr₀ : r₀ ∈ s)
    (hs : ∀ p ∈ s, p.stem = r₀.stem) : Cond S u lo where
  pts := r₀.pts
  sets x := if x = u then ⋂ p ∈ s, p.sets u else r₀.sets x
  top_mem := r₀.top_mem
  crit_gt := r₀.crit_gt
  crit_le := r₀.crit_le
  inj := r₀.inj
  legal x hx := by
    by_cases hxu : x = u
    · subst hxu
      simp only [ite_true]
      refine ⟨F_biInter_finset s fun p hp => (p.legal x ?_).1, fun h => ?_⟩
      · rw [pts_eq_of_stem_eq (hs p hp)]; exact r₀.top_mem
      · exact (r₀.legal x r₀.top_mem).2
          (h.mono (Set.iInter₂_subset (κ := fun p : Cond S x lo => p ∈ s)
            (s := fun p _ => p.sets x) r₀ hr₀))
    · simp only [hxu, ite_false]; exact r₀.legal x hx
  gap x hx y hy := by
    by_cases hxu : x = u
    · subst hxu
      simp only [ite_true] at hy
      exact r₀.gap x hx y (Set.mem_iInter₂.mp hy r₀ hr₀)
    · simp only [hxu, ite_false] at hy
      exact r₀.gap x hx y hy
  sets_out x hx := by
    have hxu : x ≠ u := fun h => hx (h ▸ r₀.top_mem)
    simp only [hxu, ite_false]; exact r₀.sets_out x hx

theorem stemMeet_dle (s : Finset (Cond S u lo)) (r₀ : Cond S u lo) (hr₀ : r₀ ∈ s)
    (hs : ∀ p ∈ s, p.stem = r₀.stem) {p : Cond S u lo} (hp : p ∈ s) :
    stemMeet s r₀ hr₀ hs ≤* p := by
  classical
  refine dle_iff_sets.mpr ⟨(pts_eq_of_stem_eq (hs p hp)).symm, fun x _ => ?_⟩
  by_cases hxu : x = u
  · subst hxu
    simp only [stemMeet, ite_true]
    exact Set.iInter₂_subset (κ := fun p : Cond S x lo => p ∈ s) (s := fun p _ => p.sets x) p hp
  · simp only [stemMeet, hxu, ite_false]
    rw [sets_eq_of_stem_eq (hs p hp) hxu]

/-- **Same stem, common direct extension.** Finitely many conditions with one stem have a
common direct extension. -/
theorem exists_dle_of_stem_eq (s : Finset (Cond S u lo)) (hne : s.Nonempty)
    (hs : ∀ p ∈ s, ∀ q ∈ s, p.stem = q.stem) : ∃ r, ∀ p ∈ s, r ≤* p := by
  obtain ⟨r₀, hr₀⟩ := hne
  exact ⟨stemMeet s r₀ hr₀ (fun p hp => hs p hp r₀ hr₀),
    fun p hp => stemMeet_dle s r₀ hr₀ _ hp⟩

end Cond

end Radin

end ForcingToolkit
