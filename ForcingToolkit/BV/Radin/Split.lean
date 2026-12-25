/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Cond

/-!
# Factorisation of Radin forcing at a point

For a point `x ≠ u` of a condition `p` of `R_u` above `lo`, the part of `p` at or below `x` is a
condition of `R_x` above `lo`, and the part strictly above `x` is a condition of `R_u` above
`crit x`. Conversely any such pair glues to a condition of `R_u` above `lo`. Gluing is monotone
for `≤` and `≤*`, and splitting a condition below a glued pair gives a pair below it, whose glue
is the condition again. So the cone below `p` is the product of the two cones (Gitik, Handbook
§5, Lemma 5.8; E, Lemma 6.3: "a cone splits at a displayed quadruple into the lower cone and the
remaining forcing starting at that point"; paper #739 v2, §7, "Facts used from E").

## Main definitions and results

* `Cond.low p x`, `Cond.up p x`, `Cond.glue s t`.
* `Cond.glue_mono`, `Cond.glue_dle`, `Cond.glue_low_up`, `Cond.low_le_of_le_glue`,
  `Cond.up_le_of_le_glue`.

## Search record (25 Dec 2026)

No factorisation of a Prikry-type poset exists in the bases (PaperLib `Forcing/Closure.lean` has
products and projections of filters to factors, no splitting of conditions; xccElephant's Prikry
forcing has no points to split at). New.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

variable {S : MeasureSystem.{u}} {u : S.Pt} {lo : Ordinal.{u}}

namespace Cond

open Classical

theorem ite_t {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem crit_lt_top (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) (hxu : x ≠ u) :
    S.crit x < S.crit u :=
  lt_of_le_of_ne (p.crit_le x hx) fun h => hxu (p.inj hx p.top_mem h)

theorem lo_lt_crit_top (p : Cond S u lo) : lo < S.crit u := p.crit_gt u p.top_mem

open Classical in
/-- The part of `p` at or below its point `x`, a condition of `R_x` above `lo`. -/
noncomputable def low (p : Cond S u lo) (x : S.Pt) (hx : x ∈ p.pts) : Cond S x lo where
  pts := p.pts.filter fun y => S.crit y ≤ S.crit x
  sets y := if S.crit y ≤ S.crit x then p.sets y else ∅
  top_mem := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  crit_gt y hy := p.crit_gt y (Finset.mem_filter.mp hy).1
  crit_le y hy := (Finset.mem_filter.mp hy).2
  inj := p.inj.mono (by intro y hy; exact (Finset.mem_filter.mp hy).1)
  legal y hy := by
    rw [ite_t (Finset.mem_filter.mp hy).2]
    exact p.legal y (Finset.mem_filter.mp hy).1
  gap y hy z hz := by
    obtain ⟨hyp, hyx⟩ := Finset.mem_filter.mp hy
    rw [ite_t hyx] at hz
    obtain ⟨h₁, h₂, h₃⟩ := p.gap y hyp z hz
    exact ⟨h₁, h₂, fun w hw hwy => h₃ w (Finset.mem_filter.mp hw).1 hwy⟩
  sets_out y hy := by
    by_cases h : S.crit y ≤ S.crit x
    · rw [ite_t h]
      exact p.sets_out y fun hyp => hy (Finset.mem_filter.mpr ⟨hyp, h⟩)
    · rw [ite_f h]

open Classical in
/-- The part of `p` strictly above its point `x ≠ u`, a condition of `R_u` above `crit x`. -/
noncomputable def up (p : Cond S u lo) (x : S.Pt) (hx : x ∈ p.pts) (hxu : x ≠ u) :
    Cond S u (S.crit x) where
  pts := p.pts.filter fun y => S.crit x < S.crit y
  sets y := if S.crit x < S.crit y then p.sets y else ∅
  top_mem := Finset.mem_filter.mpr ⟨p.top_mem, p.crit_lt_top hx hxu⟩
  crit_gt y hy := (Finset.mem_filter.mp hy).2
  crit_le y hy := p.crit_le y (Finset.mem_filter.mp hy).1
  inj := p.inj.mono (by intro y hy; exact (Finset.mem_filter.mp hy).1)
  legal y hy := by
    rw [ite_t (Finset.mem_filter.mp hy).2]
    exact p.legal y (Finset.mem_filter.mp hy).1
  gap y hy z hz := by
    obtain ⟨hyp, hxy⟩ := Finset.mem_filter.mp hy
    rw [ite_t hxy] at hz
    obtain ⟨_, h₂, h₃⟩ := p.gap y hyp z hz
    exact ⟨h₃ x hx hxy, h₂, fun w hw hwy => h₃ w (Finset.mem_filter.mp hw).1 hwy⟩
  sets_out y hy := by
    by_cases h : S.crit x < S.crit y
    · rw [ite_t h]
      exact p.sets_out y fun hyp => hy (Finset.mem_filter.mpr ⟨hyp, h⟩)
    · rw [ite_f h]

section Glue

variable {x : S.Pt}

theorem crit_le_of_mem_low (s : Cond S x lo) {y : S.Pt} (hy : y ∈ s.pts) : S.crit y ≤ S.crit x :=
  s.crit_le y hy

theorem lt_crit_of_mem_up (t : Cond S u (S.crit x)) {y : S.Pt} (hy : y ∈ t.pts) :
    S.crit x < S.crit y :=
  t.crit_gt y hy

theorem not_mem_up_of_mem_low (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hy : y ∈ s.pts) : y ∉ t.pts := fun h =>
  absurd (s.crit_le y hy) (not_le.mpr (t.crit_gt y h))

theorem not_mem_low_of_mem_up (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hy : y ∈ t.pts) : y ∉ s.pts := fun h => not_mem_up_of_mem_low s t h hy

open Classical in
/-- Gluing a condition of `R_x` above `lo` and a condition of `R_u` above `crit x`. -/
noncomputable def glue (s : Cond S x lo) (t : Cond S u (S.crit x)) : Cond S u lo where
  pts := s.pts ∪ t.pts
  sets y := s.sets y ∪ t.sets y
  top_mem := Finset.mem_union_right _ t.top_mem
  crit_gt y hy := by
    rcases Finset.mem_union.mp hy with hy | hy
    · exact s.crit_gt y hy
    · exact (s.lo_lt_crit_top).trans (t.crit_gt y hy)
  crit_le y hy := by
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (s.crit_le y hy).trans (t.lo_lt_crit_top).le
    · exact t.crit_le y hy
  inj := by
    intro y hy z hz hyz
    rcases Finset.mem_union.mp hy with hy | hy <;> rcases Finset.mem_union.mp hz with hz | hz
    · exact s.inj hy hz hyz
    · exact absurd (hyz ▸ s.crit_le y hy) (not_le.mpr (t.crit_gt z hz))
    · exact absurd (hyz ▸ t.crit_gt y hy) (not_lt.mpr (s.crit_le z hz))
    · exact t.inj hy hz hyz
  legal y hy := by
    rcases Finset.mem_union.mp hy with hy | hy
    · rw [t.sets_out y (not_mem_up_of_mem_low s t hy), Set.union_empty]; exact s.legal y hy
    · rw [s.sets_out y (not_mem_low_of_mem_up s t hy), Set.empty_union]; exact t.legal y hy
  gap y hy z hz := by
    rcases Finset.mem_union.mp hy with hy | hy
    · rw [t.sets_out y (not_mem_up_of_mem_low s t hy), Set.union_empty] at hz
      obtain ⟨h₁, h₂, h₃⟩ := s.gap y hy z hz
      refine ⟨h₁, h₂, fun w hw hwy => ?_⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · exact h₃ w hw hwy
      · exact absurd ((s.crit_le y hy).trans_lt (t.crit_gt w hw)) (not_lt.mpr hwy.le)
    · rw [s.sets_out y (not_mem_low_of_mem_up s t hy), Set.empty_union] at hz
      obtain ⟨h₁, h₂, h₃⟩ := t.gap y hy z hz
      refine ⟨s.lo_lt_crit_top.trans h₁, h₂, fun w hw hwy => ?_⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · exact (s.crit_le w hw).trans_lt h₁
      · exact h₃ w hw hwy
  sets_out y hy := by
    rw [Finset.mem_union, not_or] at hy
    rw [s.sets_out y hy.1, t.sets_out y hy.2, Set.union_empty]

theorem glue_pts (s : Cond S x lo) (t : Cond S u (S.crit x)) :
    (glue s t).pts = s.pts ∪ t.pts := rfl

theorem glue_sets (s : Cond S x lo) (t : Cond S u (S.crit x)) (y : S.Pt) :
    (glue s t).sets y = s.sets y ∪ t.sets y := rfl

theorem glue_sets_of_mem_low (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hy : y ∈ s.pts) : (glue s t).sets y = s.sets y := by
  rw [glue_sets, t.sets_out y (not_mem_up_of_mem_low s t hy), Set.union_empty]

theorem glue_sets_of_mem_up (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hy : y ∈ t.pts) : (glue s t).sets y = t.sets y := by
  rw [glue_sets, s.sets_out y (not_mem_low_of_mem_up s t hy), Set.empty_union]

theorem glue_nxt_low (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hy : S.crit y ≤ S.crit x) : (glue s t).nxt y = s.nxt y := by
  have hs := s.nxt_spec hy
  apply (glue s t).nxt_eq
  refine ⟨Finset.mem_union_left _ hs.1, hs.2.1, fun z hz hyz => ?_⟩
  rcases Finset.mem_union.mp hz with hz | hz
  · exact hs.2.2 z hz hyz
  · exact (s.crit_le _ hs.1).trans (t.crit_gt z hz).le

theorem glue_nxt_up (s : Cond S x lo) (t : Cond S u (S.crit x)) {y : S.Pt}
    (hxy : S.crit x < S.crit y) (hyu : S.crit y ≤ S.crit u) : (glue s t).nxt y = t.nxt y := by
  have ht := t.nxt_spec hyu
  apply (glue s t).nxt_eq
  refine ⟨Finset.mem_union_right _ ht.1, ht.2.1, fun z hz hyz => ?_⟩
  rcases Finset.mem_union.mp hz with hz | hz
  · exact absurd ((s.crit_le z hz).trans_lt hxy) (not_lt.mpr hyz)
  · exact ht.2.2 z hz hyz

/-- Gluing is monotone. -/
theorem glue_mono {s s' : Cond S x lo} {t t' : Cond S u (S.crit x)} (hs : s' ≤ s) (ht : t' ≤ t) :
    glue s' t' ≤ glue s t := by
  refine ⟨Finset.union_subset_union hs.1 ht.1, fun y hy => ?_⟩
  rcases Finset.mem_union.mp hy with hy | hy
  · have hyx := s'.crit_le y hy
    rw [glue_sets_of_mem_low s' t' hy, glue_nxt_low s t hyx,
      glue_sets_of_mem_low s t (s.nxt_mem hyx)]
    refine ⟨(hs.2 y hy).1, fun hny => ?_⟩
    exact (hs.2 y hy).2 fun h => hny (Finset.mem_union_left _ h)
  · have hxy := t'.crit_gt y hy
    have hyu := t'.crit_le y hy
    rw [glue_sets_of_mem_up s' t' hy, glue_nxt_up s t hxy hyu,
      glue_sets_of_mem_up s t (t.nxt_mem hyu)]
    refine ⟨(ht.2 y hy).1, fun hny => ?_⟩
    exact (ht.2 y hy).2 fun h => hny (Finset.mem_union_right _ h)

/-- Gluing preserves direct extension. -/
theorem glue_dle {s s' : Cond S x lo} {t t' : Cond S u (S.crit x)} (hs : s' ≤* s) (ht : t' ≤* t) :
    glue s' t' ≤* glue s t := by
  refine ⟨glue_mono hs.1 ht.1, ?_⟩
  rw [glue_pts, glue_pts, hs.2, ht.2]

end Glue

/-- Splitting at a point and gluing back gives the condition again. -/
theorem glue_low_up (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) (hxu : x ≠ u) :
    glue (p.low x hx) (p.up x hx hxu) = p := by
  classical
  ext y
  · simp only [glue_pts, low, up, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (S.crit y) (S.crit x) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · simp only [glue_sets, low, up]
    rcases le_or_gt (S.crit y) (S.crit x) with h' | h'
    · rw [ite_t h', ite_f (not_lt.mpr h'),
        Set.union_empty]
    · rw [ite_f (not_le.mpr h'), ite_t h',
        Set.empty_union]

theorem mem_of_le_glue {x : S.Pt} {s : Cond S x lo} {t : Cond S u (S.crit x)} {r : Cond S u lo}
    (hr : r ≤ glue s t) : x ∈ r.pts :=
  hr.1 (Finset.mem_union_left _ s.top_mem)

theorem ne_top_of_up {x : S.Pt} (t : Cond S u (S.crit x)) : x ≠ u := by
  intro h
  have := t.lo_lt_crit_top
  rw [h] at this
  exact lt_irrefl _ this

/-- The lower part of a condition below a glued pair lies below the lower factor. -/
theorem low_le_of_le_glue {x : S.Pt} {s : Cond S x lo} {t : Cond S u (S.crit x)}
    {r : Cond S u lo} (hr : r ≤ glue s t) : r.low x (mem_of_le_glue hr) ≤ s := by
  classical
  refine ⟨fun y hy => Finset.mem_filter.mpr ⟨hr.1 (Finset.mem_union_left _ hy), s.crit_le y hy⟩,
    fun y hy => ?_⟩
  obtain ⟨hyr, hyx⟩ := Finset.mem_filter.mp hy
  have h := hr.2 y hyr
  rw [glue_nxt_low s t hyx, glue_sets_of_mem_low s t (s.nxt_mem hyx)] at h
  have hlow : (r.low x (mem_of_le_glue hr)).sets y = r.sets y := by
    simp only [low]; rw [ite_t hyx]
  rw [hlow]
  refine ⟨h.1, fun hny => h.2 fun hg => ?_⟩
  rcases Finset.mem_union.mp hg with hg | hg
  · exact hny hg
  · exact absurd hyx (not_le.mpr (t.crit_gt y hg))

/-- The upper part of a condition below a glued pair lies below the upper factor. -/
theorem up_le_of_le_glue {x : S.Pt} {s : Cond S x lo} {t : Cond S u (S.crit x)}
    {r : Cond S u lo} (hr : r ≤ glue s t) :
    r.up x (mem_of_le_glue hr) (ne_top_of_up t) ≤ t := by
  classical
  refine ⟨fun y hy => Finset.mem_filter.mpr ⟨hr.1 (Finset.mem_union_right _ hy), t.crit_gt y hy⟩,
    fun y hy => ?_⟩
  obtain ⟨hyr, hxy⟩ := Finset.mem_filter.mp hy
  have hyu := r.crit_le y hyr
  have h := hr.2 y hyr
  rw [glue_nxt_up s t hxy hyu, glue_sets_of_mem_up s t (t.nxt_mem hyu)] at h
  have hup : (r.up x (mem_of_le_glue hr) (ne_top_of_up t)).sets y = r.sets y := by
    simp only [up]; rw [ite_t hxy]
  rw [hup]
  refine ⟨h.1, fun hny => h.2 fun hg => ?_⟩
  rcases Finset.mem_union.mp hg with hg | hg
  · exact absurd hxy (not_lt.mpr (s.crit_le y hg))
  · exact hny hg

/-! ### The Prikry property through the factorisation -/

open Classical in
/-- Splitting at `x`, totalised by the split of `p` itself off the conditions containing `x`. -/
noncomputable def split (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) (hxu : x ≠ u)
    (r : Cond S u lo) : Cond S x lo × Cond S u (S.crit x) :=
  if h : x ∈ r.pts then (r.low x h, r.up x h hxu) else (p.low x hx, p.up x hx hxu)

/-- **Prikry property through the factorisation.** If the lower part of `p` at `x` has the
Prikry property in `R_x`, and the upper part is decisive for families of `#(R_x)` open sets in
`R_u` above `crit x`, then `p` has the Prikry property. -/
theorem prikryAt_of_split (p : Cond S u lo) {x : S.Pt} (hx : x ∈ p.pts) (hxu : x ≠ u)
    {κ : Cardinal.{u}} (hQ : #(Cond S x lo) < κ) (hlow : PrikryAt (p.low x hx))
    (hup : DecisiveAt κ (p.up x hx hxu)) : PrikryAt p := by
  have hprod : PrikryAt (p.low x hx, p.up x hx hxu) := prikryAt_prod hQ hlow hup
  refine prikryAt_of_retract hprod (fun q => glue q.1 q.2) (p.split hx hxu) ?_ ?_ ?_ ?_
  · intro a b hab
    exact glue_mono (Prod.mk_le_mk.mp hab).1 (Prod.mk_le_mk.mp hab).2
  · intro q hq
    have := glue_dle hq.1 hq.2
    rwa [glue_low_up p hx hxu] at this
  · intro q r hr
    have hxr := mem_of_le_glue hr
    simp only [split, hxr, dite_true]
    exact Prod.mk_le_mk.mpr ⟨low_le_of_le_glue hr, up_le_of_le_glue hr⟩
  · intro q r hr
    have hxr := mem_of_le_glue hr
    simp only [split, hxr, dite_true]
    rw [glue_low_up r hxr hxu]

end Cond

end ForcingToolkit.Radin
