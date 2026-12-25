/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Prikry

/-!
# Operations on conditions of Radin forcing

The constructions used in the proof of the Prikry property for conditions with only the top
point (`ForcingToolkit/BV/Radin/Limit.lean`, `Top.lean`):

* `Cond.restrict`: intersect every set with a measure-one set of its point (a direct extension);
* `Cond.insert`: add a point `y` from the set of a point `x` into the gap below `x`
  (CFG arXiv:1601.03482, Lemmas 3.23 and 3.26: "interpolation");
* `Cond.cut`: keep the points below `w` and put a new set on the top point;
* `Cond.key`: the part of a condition strictly below a point, as data (`Key`), with few keys of
  each rank, for diagonal intersections over lower parts (CFG Lemma 3.30);
* `Cond.IsTop.le_of`, `IsTop.mem_of_le`: extension of a top-only condition.

## Search record (25 Dec 2026)

Searched before writing: the bases at the pins of `LEAN-PIECES-PLAN.md` have no Radin forcing (see
`Cond.lean`); these operations are specific to the representation of `Cond.lean`. New.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

variable {S : MeasureSystem.{u}} {u : S.Pt} {lo : Ordinal.{u}}

namespace Cond

open Classical

/-! ### Top-only conditions -/

theorem IsTop.nxt_eq {q : Cond S u lo} (hq : q.IsTop) {y : S.Pt} (hy : S.crit y ≤ S.crit u) :
    q.nxt y = u := by
  have h := q.nxt_mem hy
  unfold IsTop at hq; rw [hq] at h
  exact Finset.mem_singleton.mp h

theorem IsTop.mem_of_le {q r : Cond S u lo} (hq : q.IsTop) (hr : r ≤ q) {y : S.Pt}
    (hy : y ∈ r.pts) (hyu : y ≠ u) : y ∈ q.sets u := by
  have hyq : y ∉ q.pts := by unfold IsTop at hq; rw [hq]; simpa using hyu
  have h := (hr.2 y hy).2 hyq
  rwa [hq.nxt_eq (r.crit_le y hy)] at h

theorem IsTop.sets_subset_of_le {q r : Cond S u lo} (hq : q.IsTop) (hr : r ≤ q) {y : S.Pt}
    (hy : y ∈ r.pts) : r.sets y ⊆ q.sets u := by
  have h := (hr.2 y hy).1
  rwa [hq.nxt_eq (r.crit_le y hy)] at h

theorem IsTop.le_of {q r : Cond S u lo} (hq : q.IsTop)
    (hpts : ∀ y ∈ r.pts, y ≠ u → y ∈ q.sets u) (hsets : ∀ y ∈ r.pts, r.sets y ⊆ q.sets u) :
    r ≤ q := by
  refine ⟨?_, fun y hy => ?_⟩
  · unfold IsTop at hq; rw [hq]; exact Finset.singleton_subset_iff.mpr r.top_mem
  · rw [hq.nxt_eq (r.crit_le y hy)]
    exact ⟨hsets y hy, fun hny => hpts y hy fun h => hny (h ▸ q.top_mem)⟩

theorem crit_lt_of_mem_sets (p : Cond S u lo) {x y : S.Pt} (hx : x ∈ p.pts) (hy : y ∈ p.sets x) :
    S.crit y < S.crit x := (p.gap x hx y hy).2.1

/-! ### Shrinking the sets -/

/-- Intersect each set of `r` with a measure-one set of its point. -/
noncomputable def restrict (r : Cond S u lo) (T : S.Pt → Set S.Pt)
    (hT : ∀ x ∈ r.pts, T x ∈ S.F x) : Cond S u lo where
  pts := r.pts
  sets x := r.sets x ∩ T x
  top_mem := r.top_mem
  crit_gt := r.crit_gt
  crit_le := r.crit_le
  inj := r.inj
  legal x hx := (r.legal x hx).inter_F (hT x hx)
  gap x hx y hy := r.gap x hx y hy.1
  sets_out x hx := by rw [r.sets_out x hx, Set.empty_inter]

theorem restrict_pts (r : Cond S u lo) (T) (hT) : (r.restrict T hT).pts = r.pts := rfl

theorem restrict_sets (r : Cond S u lo) (T) (hT) (x : S.Pt) :
    (r.restrict T hT).sets x = r.sets x ∩ T x := rfl

theorem restrict_dle (r : Cond S u lo) (T) (hT) : r.restrict T hT ≤* r :=
  dle_iff_sets.mpr ⟨rfl, fun _ _ => Set.inter_subset_left⟩

theorem restrict_le (r : Cond S u lo) (T) (hT) : r.restrict T hT ≤ r :=
  le_of_dle' (r.restrict_dle T hT)

/-! ### Inserting a point into a gap -/

section Insert

variable (r : Cond S u lo) {x : S.Pt} (hx : x ∈ r.pts) {y : S.Pt} (hy : y ∈ r.sets x)

include hx hy in
theorem insert_gap : lo < S.crit y ∧ S.crit y < S.crit x ∧
    ∀ z ∈ r.pts, S.crit z < S.crit x → S.crit z < S.crit y := r.gap x hx y hy

include hx hy in
theorem insert_not_mem : y ∉ r.pts := fun h =>
  lt_irrefl _ ((r.insert_gap hx hy).2.2 y h (r.insert_gap hx hy).2.1)

include hx hy in
theorem insert_ne : y ≠ x := fun h => lt_irrefl (S.crit y) (h ▸ (r.insert_gap hx hy).2.1)

include hx hy in
/-- No point of `r` has critical ordinal in `[crit y, crit x)`. -/
theorem insert_no_between {z : S.Pt} (hz : z ∈ r.pts) (hyz : S.crit y ≤ S.crit z) :
    S.crit x ≤ S.crit z := by
  by_contra h
  exact absurd ((r.insert_gap hx hy).2.2 z hz (not_le.mp h)) (not_lt.mpr hyz)

/-- The new set of the inserted point. -/
noncomputable def insSet : Set S.Pt :=
  if (S.meas y).Nonempty then r.sets x ∩ S.below y else ∅

/-- Insert `y`, taken from the set of `x`, into the gap below `x`. -/
noncomputable def insert (hrefl : r.sets x ∩ S.below y ∈ S.F y) : Cond S u lo where
  pts := Insert.insert y r.pts
  sets z := if z = y then r.insSet (x := x) (y := y) else
    if z = x then r.sets x ∩ {w | S.crit y < S.crit w} else r.sets z
  top_mem := Finset.mem_insert_of_mem r.top_mem
  crit_gt z hz := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (r.insert_gap hx hy).1
    · exact r.crit_gt z hz
  crit_le z hz := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ((r.insert_gap hx hy).2.1.trans_le (r.crit_le x hx)).le
    · exact r.crit_le z hz
  inj := by
    have key : ∀ z ∈ r.pts, S.crit y ≠ S.crit z := fun z hz h => by
      rcases lt_or_ge (S.crit z) (S.crit x) with hzx | hzx
      · exact absurd ((r.insert_gap hx hy).2.2 z hz hzx) (by rw [h]; exact lt_irrefl _)
      · exact absurd ((r.insert_gap hx hy).2.1.trans_le hzx) (by rw [h]; exact lt_irrefl _)
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with ea | ha' <;> rcases Finset.mem_insert.mp hb with eb | hb'
    · exact ea.trans eb.symm
    · exact absurd (ea ▸ hab) (key b hb')
    · exact absurd (eb ▸ hab).symm (key a ha')
    · exact r.inj ha' hb' hab
  legal z hz := by
    by_cases hzy : z = y
    · subst hzy
      simp only [ite_true, insSet]
      by_cases hne : (S.meas z).Nonempty
      · simp only [hne, ite_true]; exact ⟨hrefl, fun _ => hne⟩
      · simp only [hne, ite_false]
        exact legal_empty_of_meas_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)
    · rw [ite_f hzy]
      have hz' : z ∈ r.pts := (Finset.mem_insert.mp hz).resolve_left hzy
      by_cases hzx : z = x
      · subst hzx; rw [ite_t rfl]
        exact (r.legal z hz').inter_above (r.insert_gap hz' hy).2.1
      · rw [ite_f hzx]; exact r.legal z hz'
  gap z hz w hw := by
    have g := r.insert_gap hx hy
    by_cases hzy : z = y
    · subst hzy
      simp only [ite_true, insSet] at hw
      by_cases hne : (S.meas z).Nonempty
      · simp only [hne, ite_true] at hw
        obtain ⟨hw₁, hw₂⟩ := hw
        have gw := r.gap x hx w hw₁
        refine ⟨gw.1, hw₂, fun z' hz' hz'y => ?_⟩
        rcases Finset.mem_insert.mp hz' with rfl | hz'
        · exact absurd hz'y (lt_irrefl _)
        · exact gw.2.2 z' hz' (hz'y.trans g.2.1)
      · simp only [hne, ite_false] at hw; exact absurd hw (Set.notMem_empty w)
    · rw [ite_f hzy] at hw
      have hz' : z ∈ r.pts := (Finset.mem_insert.mp hz).resolve_left hzy
      by_cases hzx : z = x
      · subst hzx; rw [ite_t rfl] at hw
        obtain ⟨hw₁, hw₂⟩ := hw
        have gw := r.gap z hz' w hw₁
        refine ⟨gw.1, gw.2.1, fun z' hz' hz'x => ?_⟩
        rcases Finset.mem_insert.mp hz' with rfl | hz'
        · exact hw₂
        · exact gw.2.2 z' hz' hz'x
      · rw [ite_f hzx] at hw
        have gw := r.gap z hz' w hw
        refine ⟨gw.1, gw.2.1, fun z' hz'' hz'z => ?_⟩
        rcases Finset.mem_insert.mp hz'' with rfl | hz''
        · -- the new point `z' = y` lies below `z`
          rcases lt_or_gt_of_ne (fun h : S.crit z = S.crit x => hzx (r.inj hz' hx h)) with h | h
          · exact absurd (g.2.2 z hz' h) (not_lt.mpr hz'z.le)
          · exact g.2.1.trans (gw.2.2 x hx h)
        · exact gw.2.2 z' hz'' hz'z
  sets_out z hz := by
    have hzy : z ≠ y := fun h => hz (h ▸ Finset.mem_insert_self _ _)
    have hz' : z ∉ r.pts := fun h => hz (Finset.mem_insert_of_mem h)
    have hzx : z ≠ x := fun h => hz' (h ▸ hx)
    rw [ite_f hzy, ite_f hzx, r.sets_out z hz']

variable (hrefl : r.sets x ∩ S.below y ∈ S.F y)

theorem insert_pts : (r.insert hx hy hrefl).pts = Insert.insert y r.pts := rfl

theorem insert_sets (z : S.Pt) : (r.insert hx hy hrefl).sets z = if z = y then
    r.insSet (x := x) (y := y) else
    if z = x then r.sets x ∩ {w | S.crit y < S.crit w} else r.sets z := rfl

theorem insert_sets_self : (r.insert hx hy hrefl).sets y ⊆ r.sets x := by
  rw [insert_sets, ite_t rfl]; unfold insSet
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.empty_subset _

theorem insert_sets_of_ne {z : S.Pt} (hzy : z ≠ y) (hzx : z ≠ x) :
    (r.insert hx hy hrefl).sets z = r.sets z := by
  rw [insert_sets, ite_f hzy, ite_f hzx]

theorem insert_sets_x : (r.insert hx hy hrefl).sets x = r.sets x ∩ {w | S.crit y < S.crit w} := by
  rw [insert_sets, ite_f (r.insert_ne hx hy).symm, ite_t rfl]

theorem insert_sets_y (hne : (S.meas y).Nonempty) :
    (r.insert hx hy hrefl).sets y = r.sets x ∩ S.below y := by
  rw [insert_sets, ite_t rfl]; unfold insSet; rw [ite_t hne]

include hx hy in
theorem nxt_insert : r.nxt y = x :=
  r.nxt_eq ⟨hx, (r.insert_gap hx hy).2.1.le, fun _ hz hyz => r.insert_no_between hx hy hz hyz⟩

/-- Inserting a point is an extension. -/
theorem insert_le : r.insert hx hy hrefl ≤ r := by
  refine ⟨fun z hz => Finset.mem_insert_of_mem hz, fun z hz => ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · rw [r.nxt_insert hx hy]
    exact ⟨r.insert_sets_self hx hy hrefl, fun _ => hy⟩
  · rw [r.nxt_self hz']
    refine ⟨?_, fun h => absurd hz' h⟩
    by_cases hzx : z = x
    · subst hzx; rw [r.insert_sets_x hx hy hrefl]; exact Set.inter_subset_left
    · rw [r.insert_sets_of_ne hx hy hrefl (fun h => r.insert_not_mem hx hy (h ▸ hz')) hzx]

end Insert

/-! ### Top-only conditions with a given set -/

theorem top_pts (u : S.Pt) (lo : Ordinal.{u}) (hu) (A : Set S.Pt) (hA) (hg) :
    (top u lo hu A hA hg).pts = {u} := rfl

theorem top_isTop (u : S.Pt) (lo : Ordinal.{u}) (hu) (A : Set S.Pt) (hA) (hg) :
    (top u lo hu A hA hg).IsTop := rfl

theorem top_sets_self (u : S.Pt) (lo : Ordinal.{u}) (hu) (A : Set S.Pt) (hA) (hg) :
    (top u lo hu A hA hg).sets u = A := by
  simp [top]

/-- A top-only condition is `top` of its set. -/
theorem IsTop.eq_top {c : Cond S u lo} (hc : c.IsTop) {A : Set S.Pt} (hA : c.sets u = A) (hu)
    (hA') (hg) : c = top u lo hu A hA' hg := by
  refine Cond.ext hc (funext fun z => ?_)
  by_cases hz : z = u
  · subst hz; rw [top_sets_self, hA]
  · have hz' : z ∉ c.pts := by unfold IsTop at hc; rw [hc]; simpa using hz
    rw [c.sets_out z hz', (top u lo hu A hA' hg).sets_out z (by rw [top_pts]; simpa using hz)]

/-- The top-only condition with set `C ∩ (lo, crit v)`, for a measure-one set `C` of a nontrivial
point `v`. -/
noncomputable def topF (v : S.Pt) (lo : Ordinal.{u}) (hlo : lo < S.crit v)
    (hv : (S.meas v).Nonempty) (C : Set S.Pt) (hC : C ∈ S.F v) : Cond S v lo :=
  top v lo hlo (C ∩ {y | lo < S.crit y ∧ S.crit y < S.crit v})
    ⟨F_inter hC (between_mem_F hlo), fun _ => hv⟩ fun _ hy => hy.2

section TopF

variable {v : S.Pt} {hlo : lo < S.crit v} {hv : (S.meas v).Nonempty}

theorem topF_isTop (C : Set S.Pt) (hC : C ∈ S.F v) : (topF v lo hlo hv C hC).IsTop := rfl

theorem topF_sets (C : Set S.Pt) (hC : C ∈ S.F v) :
    (topF v lo hlo hv C hC).sets v = C ∩ {y | lo < S.crit y ∧ S.crit y < S.crit v} :=
  top_sets_self _ _ _ _ _ _

theorem topF_dle {C C' : Set S.Pt} (hC : C ∈ S.F v) (hC' : C' ∈ S.F v)
    (h : ∀ y ∈ C', lo < S.crit y → y ∈ C) :
    topF v lo hlo hv C' hC' ≤* topF v lo hlo hv C hC := by
  refine dle_iff_sets.mpr ⟨rfl, fun x hx => ?_⟩
  rw [show x = v from Finset.mem_singleton.mp hx, topF_sets, topF_sets]
  exact fun y hy => ⟨h y hy.1 hy.2.1, hy.2⟩

/-- `topF C` lies directly below a top-only condition whose set contains `C ∩ (lo, crit v)`. -/
theorem topF_dle_of_isTop {c : Cond S v lo} (hc : c.IsTop) {C : Set S.Pt} (hC : C ∈ S.F v)
    (h : ∀ y ∈ C, lo < S.crit y → S.crit y < S.crit v → y ∈ c.sets v) :
    topF v lo hlo hv C hC ≤* c := by
  refine dle_iff_sets.mpr ⟨hc.symm, fun x hx => ?_⟩
  rw [show x = v by unfold IsTop at hc; rw [hc] at hx; exact Finset.mem_singleton.mp hx, topF_sets]
  exact fun y hy => h y hy.1 hy.2.1 hy.2.2

/-- A top-only condition with set inside `C` lies directly below `topF C`. -/
theorem dle_topF {c : Cond S v lo} (hc : c.IsTop) {C : Set S.Pt} (hC : C ∈ S.F v)
    (h : c.sets v ⊆ C) : c ≤* topF v lo hlo hv C hC := by
  refine dle_iff_sets.mpr ⟨hc, fun x hx => ?_⟩
  rw [show x = v from Finset.mem_singleton.mp hx, topF_sets]
  intro y hy
  exact ⟨h hy, (c.gap v c.top_mem y hy).1, (c.gap v c.top_mem y hy).2.1⟩

end TopF

/-! ### Gluing is associative -/

theorem card_glue {x : S.Pt} (s : Cond S x lo) (t : Cond S u (S.crit x)) :
    (glue s t).pts.card = s.pts.card + t.pts.card :=
  Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ hz => not_mem_up_of_mem_low s t hz)

theorem IsTop.card {c : Cond S u lo} (hc : c.IsTop) : c.pts.card = 1 := by
  unfold IsTop at hc; rw [hc]; rfl

theorem glue_assoc {x w : S.Pt} (a : Cond S x lo) (b : Cond S w (S.crit x))
    (c : Cond S u (S.crit w)) : glue (glue a b) c = glue a (glue b c) := by
  refine Cond.ext ?_ (funext fun y => ?_)
  · simp only [glue_pts, Finset.union_assoc]
  · simp only [glue_sets, Set.union_assoc]

end Cond

/-! ### Lower parts -/

variable (S) in
/-- A lower part for conditions above `β`: nothing, or a condition of some `R_x` above `β`. -/
abbrev Low (β : Ordinal.{u}) : Type u := Option (Σ x : S.Pt, Cond S x β)

namespace Low

open Classical

variable {β : Ordinal.{u}}

/-- The lower bound for the conditions glued above a lower part. -/
def lb : Low S β → Ordinal.{u}
  | none => β
  | some p => S.crit p.1

/-- The points of a lower part. -/
def pts : Low S β → Finset S.Pt
  | none => ∅
  | some p => p.2.pts

/-- The sets of a lower part. -/
def sets : Low S β → S.Pt → Set S.Pt
  | none => fun _ => ∅
  | some p => p.2.sets

open Cond in
/-- Glue a lower part below a condition. -/
noncomputable def gl : (ℓ : Low S β) → {w : S.Pt} → Cond S w ℓ.lb → Cond S w β
  | none, _, c => c
  | some p, _, c => glue p.2 c

variable {w : S.Pt}

open Cond

theorem gl_mono {ℓ : Low S β} {t t' : Cond S w ℓ.lb} (h : t' ≤ t) : ℓ.gl t' ≤ ℓ.gl t := by
  cases ℓ with
  | none => exact h
  | some p => exact glue_mono le_rfl h

theorem gl_dle {ℓ : Low S β} {t t' : Cond S w ℓ.lb} (h : t' ≤* t) : ℓ.gl t' ≤* ℓ.gl t := by
  cases ℓ with
  | none => exact h
  | some p => exact glue_dle (dle_refl' _) h

theorem gl_pts (ℓ : Low S β) (t : Cond S w ℓ.lb) : (ℓ.gl t).pts = ℓ.pts ∪ t.pts := by
  cases ℓ with
  | none => simp [gl, pts]
  | some p => rfl

theorem gl_sets_of_mem {ℓ : Low S β} (t : Cond S w ℓ.lb) {z : S.Pt} (hz : z ∈ ℓ.pts) :
    (ℓ.gl t).sets z = ℓ.sets z := by
  cases ℓ with
  | none => exact absurd hz (Finset.notMem_empty z)
  | some p => exact glue_sets_of_mem_low p.2 t hz

theorem card_gl (ℓ : Low S β) (t : Cond S w ℓ.lb) :
    (ℓ.gl t).pts.card = ℓ.pts.card + t.pts.card := by
  cases ℓ with
  | none => simp [gl, pts]
  | some p => exact card_glue p.2 t

theorem gl_sets_of_mem_top {ℓ : Low S β} (t : Cond S w ℓ.lb) {z : S.Pt} (hz : z ∈ t.pts) :
    (ℓ.gl t).sets z = t.sets z := by
  cases ℓ with
  | none => rfl
  | some p => exact glue_sets_of_mem_up p.2 t hz

/-- The lower bound of a lower part is at least `β`. -/
theorem le_lb (ℓ : Low S β) : β ≤ ℓ.lb := by
  cases ℓ with
  | none => exact le_rfl
  | some p => exact p.2.lo_lt_crit_top.le

theorem gl_glue (ℓ : Low S β) {y v : S.Pt} (a : Cond S y ℓ.lb) (c : Cond S v (S.crit y)) :
    ℓ.gl (glue a c) = glue (ℓ.gl a) c := by
  cases ℓ with
  | none => rfl
  | some p => exact (glue_assoc p.2 a c).symm

/-- Density below a glued condition is checked above the lower part. -/
theorem denseBelow_gl {ℓ : Low S β} {E : Set (Cond S w β)} (hE : IsLowerSet E)
    {t : Cond S w ℓ.lb} (h : ∀ t' ≤ t, ∃ t'' ≤ t', ℓ.gl t'' ∈ E) : DenseBelow E (ℓ.gl t) := by
  cases ℓ with
  | none => exact h
  | some p =>
    intro r hr
    obtain ⟨t'', ht'', hE''⟩ := h _ (up_le_of_le_glue hr)
    refine ⟨glue (r.low p.1 (mem_of_le_glue hr)) t'', ?_, hE (glue_mono (low_le_of_le_glue hr)
      le_rfl) hE''⟩
    calc glue (r.low p.1 (mem_of_le_glue hr)) t''
        ≤ glue (r.low p.1 (mem_of_le_glue hr)) (r.up p.1 (mem_of_le_glue hr) (ne_top_of_up t)) :=
          glue_mono le_rfl ht''
      _ = r := glue_low_up r _ _

/-- Every condition of `R_w` is a lower part glued below a top-only condition with the set of
`w`. -/
theorem decomp (c : Cond S w β) : ∃ ℓ : Low S β, ∃ hlb : ℓ.lb < S.crit w, ∃ hA hg,
    c = ℓ.gl (top w ℓ.lb hlb (c.sets w) hA hg) := by
  by_cases hc : c.IsTop
  · exact ⟨none, c.lo_lt_crit_top, c.legal w c.top_mem,
      fun y hy => ⟨(c.gap w c.top_mem y hy).1, (c.gap w c.top_mem y hy).2.1⟩,
      hc.eq_top rfl c.lo_lt_crit_top (c.legal w c.top_mem)
        fun y hy => ⟨(c.gap w c.top_mem y hy).1, (c.gap w c.top_mem y hy).2.1⟩⟩
  · obtain ⟨x, hx, hxw, hup⟩ := c.exists_pred hc
    have hlb : S.crit x < S.crit w := c.crit_lt_top hx hxw
    refine ⟨some ⟨x, c.low x hx⟩, hlb, c.legal w c.top_mem,
      fun y hy => ⟨(c.gap w c.top_mem y hy).2.2 x hx hlb, (c.gap w c.top_mem y hy).2.1⟩, ?_⟩
    have hsets : (c.up x hx hxw).sets w = c.sets w := by
      simp only [up]; rw [ite_t hlb]
    conv_lhs => rw [← glue_low_up c hx hxw, hup.eq_top hsets hlb (c.legal w c.top_mem)
      fun y hy => ⟨(c.gap w c.top_mem y hy).2.2 x hx hlb, (c.gap w c.top_mem y hy).2.1⟩]
    rfl

/-! ### Few lower parts of each rank -/

theorem pow_lt {v : S.Pt} (hv : (S.meas v).Nonempty) {ξ : Ordinal.{u}} (hξ : ξ < S.crit v) :
    (2 : Cardinal) ^ (#{y // S.crit y ≤ ξ} + #{y // S.crit y ≤ ξ} * #{y // S.crit y ≤ ξ}) <
      (S.crit v).card := by
  set N := #{y // S.crit y ≤ ξ}
  rcases lt_or_ge N ℵ₀ with hN | hN
  · exact (Cardinal.power_lt_aleph0 Cardinal.ofNat_lt_aleph0
      (Cardinal.add_lt_aleph0 hN (Cardinal.mul_lt_aleph0 hN hN))).trans (S.infinite v hv)
  · rw [Cardinal.mul_eq_self hN, Cardinal.add_eq_self hN]
    exact S.small v hv _ hξ

/-- Fewer than `crit v` lower parts have lower bound at most `ξ < crit v`. -/
theorem card_lt {v : S.Pt} (hv : (S.meas v).Nonempty) {ξ : Ordinal.{u}} (hξ : ξ < S.crit v) :
    #{ℓ : Low S β // ℓ.lb ≤ ξ} < (S.crit v).card := by
  set T := {y // S.crit y ≤ ξ}
  set K : Cardinal.{u} := (2 : Cardinal) ^ (#T + #T * #T)
  set M : Cardinal.{u} := max ℵ₀ K
  have hM : M < (S.crit v).card := max_lt (S.infinite v hv) (pow_lt hv hξ)
  have hTM : #T ≤ M := ((Cardinal.cantor _).le.trans
    (Cardinal.power_le_power_left two_ne_zero (self_le_add_right _ _))).trans (le_max_right _ _)
  have hcond : ∀ x : T, #(Cond S x.1 β) ≤ M := fun x => by
    refine (Cond.card_le x.1 β).trans ((Cardinal.power_le_power_left two_ne_zero ?_).trans
      (le_max_right _ _))
    have hmono : #{y // S.crit y ≤ S.crit x.1} ≤ #T :=
      Cardinal.mk_le_mk_of_subset (s := {y | S.crit y ≤ S.crit x.1}) (t := {y | S.crit y ≤ ξ})
        fun y hy => le_trans hy x.2
    exact add_le_add hmono (mul_le_mul' hmono hmono)
  let φ : {ℓ : Low S β // ℓ.lb ≤ ξ} → Option (Σ x : T, Cond S x.1 β) := fun ℓ =>
    match ℓ with
    | ⟨none, _⟩ => none
    | ⟨some p, h⟩ => some ⟨⟨p.1, h⟩, p.2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_ | ⟨x, d⟩, h⟩ ⟨_ | ⟨x', d'⟩, h'⟩ he
    · rfl
    · exact absurd he (by simp [φ])
    · exact absurd he (by simp [φ])
    · simp only [φ, Option.some.injEq] at he
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp he
      have hxx : x = x' := congrArg Subtype.val h1
      subst hxx
      rw [heq_eq_eq] at h2; subst h2; rfl
  refine (Cardinal.mk_le_of_injective hφ).trans_lt (lt_of_le_of_lt ?_ hM)
  rw [Cardinal.mk_option, Cardinal.mk_sigma]
  have hsum : Cardinal.sum (fun x : T => #(Cond S x.1 β)) ≤ M := by
    refine (Cardinal.sum_le_sum _ (fun _ => M) hcond).trans ?_
    rw [Cardinal.sum_const', ]
    exact (mul_le_mul' hTM le_rfl).trans (Cardinal.mul_eq_self (le_max_left _ _)).le
  exact (add_le_add hsum (Cardinal.one_le_aleph0.trans (le_max_left _ _))).trans
    (Cardinal.add_eq_self (le_max_left _ _)).le

end Low

end ForcingToolkit.Radin
