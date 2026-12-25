/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Ops

/-!
# The limit lemma

The combinatorial heart of the Prikry property of Radin forcing (Cummings–Friedman–Golshani,
arXiv:1601.03482, Lemma 3.32, the construction of `A₃` in its proof).

Let `v` be nontrivial, `A₂` a measure-one set of `v` above `γ`, `U` a measure of `v`, `dom ∈ U`
inside `A₂`, and for `y ∈ dom` let `f y` be a legal set of `y` such that
`(y, f y) ⌢ (v, A₂ ∩ (crit y, crit v))` lies in the open set `G`. Then there is a measure-one
`A₃ ⊆ A₂` such that `G` is dense below `(v, A₃)`.

With `Y(v') = {x ∈ dom | v' ∈ f x ∧ f x ∩ V_{v'} ∈ F v'}`, `X = {v' ∈ A₂ | Y(v') ∈ U}`,
`Y = dom ∩ Δ_{v' ∈ X} Y(v')` and `Z = {z ∈ A₂ | Y ∩ V_z is z-large}`, take `A₃ = A₂ ∩ (X ∪ Y ∪ Z)`.
It is measure-one by the trichotomy of the measures of `v` (`belowM_or_belowM`): `Y ∈ U`;
`X ∈ U'` for `U'` below `U` (the `limit` axiom); `Z ∈ U'` for `U'` above `U`. Below `(v, A₃)`,
either some point of `Y` has all smaller points in `X` (then shrink the sets below it by `f y`),
or a point of `Y` can be inserted (into the top gap, or below the first point outside `X`, which
lies in `Z`).

## Search record (25 Dec 2026)

No formalised Radin or Magidor forcing exists (see `System.lean`); this is new.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

variable {S : MeasureSystem.{u}}

namespace Cond

open Classical

section Limit

variable {v : S.Pt} {γ : Ordinal.{u}} (hγ : γ < S.crit v) (hv : (S.meas v).Nonempty)
  {G : Set (Cond S v γ)} (hG : IsLowerSet G)
  {A₂ : Set S.Pt} (hA₂ : A₂ ∈ S.F v) (hA₂g : ∀ y ∈ A₂, γ < S.crit y ∧ S.crit y < S.crit v)
  {dom : Set S.Pt} (hdom : dom ⊆ A₂) {f : S.Pt → Set S.Pt} (hf : ∀ y ∈ dom, S.Legal y (f y))
  (hfg : ∀ y ∈ dom, ∀ z ∈ f y, γ < S.crit z ∧ S.crit z < S.crit y)
  (hfG : ∀ y (hy : y ∈ dom), glue (top y γ (hA₂g y (hdom hy)).1 (f y) (hf y hy) (hfg y hy))
    (topF v (S.crit y) (hA₂g y (hdom hy)).2 hv A₂ hA₂) ∈ G)

include hG hfG in
/-- **Case one**: a point `y ∈ dom` of `r` all of whose smaller points `z` lie in `f y` with
`f y` measure-one for `z`; shrinking the sets at and below `y` by `f y` lands in `G`. -/
theorem limit_case_one {A₃ : Set S.Pt} (hA₃ : A₃ ∈ S.F v) (hA₃₂ : A₃ ⊆ A₂)
    {r : Cond S v γ} (hr : r ≤ topF v γ hγ hv A₃ hA₃) {y : S.Pt} (hyr : y ∈ r.pts) (hyv : y ≠ v)
    (hyd : y ∈ dom) (hX : ∀ z ∈ r.pts, S.crit z < S.crit y → z ∈ f y ∧ f y ∩ S.below z ∈ S.F z) :
    ∃ r' ≤ r, r' ∈ G := by
  let T : S.Pt → Set S.Pt := fun z => if S.crit z ≤ S.crit y then f y else Set.univ
  have hT : ∀ z ∈ r.pts, T z ∈ S.F z := fun z hz => by
    by_cases h : S.crit z ≤ S.crit y
    · simp only [T, ite_t h]
      rcases h.lt_or_eq with h | h
      · exact F_mono (hX z hz h).2 Set.inter_subset_left
      · rw [r.inj hz hyr h]; exact (hf y hyd).1
    · simp only [T, ite_f h]; exact univ_mem_F z
  refine ⟨r.restrict T hT, r.restrict_le T hT, hG ?_ (hfG y hyd)⟩
  have hy' : y ∈ (r.restrict T hT).pts := hyr
  have hTop := topF_isTop (lo := γ) (hlo := hγ) (hv := hv) A₃ hA₃
  have hmem : ∀ z ∈ r.pts, z ≠ v → z ∈ A₃ ∧ γ < S.crit z ∧ S.crit z < S.crit v := fun z hz hzv => by
    have := hTop.mem_of_le hr hz hzv; rwa [topF_sets] at this
  have hsub : ∀ z ∈ r.pts, ∀ w ∈ r.sets z, w ∈ A₃ ∧ γ < S.crit w ∧ S.crit w < S.crit v :=
    fun z hz w hw => by have := hTop.sets_subset_of_le hr hz hw; rwa [topF_sets] at this
  rw [← glue_low_up (r.restrict T hT) hy' hyv]
  refine glue_mono ?_ ?_
  · refine (top_isTop _ _ _ _ _ _).le_of (fun z hz hzy => ?_) (fun z hz => ?_)
    · obtain ⟨hzr, hzy'⟩ := Finset.mem_filter.mp hz
      rw [top_sets_self]
      exact (hX z hzr (lt_of_le_of_ne hzy' fun h => hzy (r.inj hzr hyr h))).1
    · obtain ⟨hzr, hzy'⟩ := Finset.mem_filter.mp hz
      rw [top_sets_self]
      simp only [low, restrict_sets, T, ite_t hzy']
      exact Set.inter_subset_right
  · refine (topF_isTop _ _).le_of (fun z hz hzv => ?_) (fun z hz => ?_)
    · obtain ⟨hzr, hyz⟩ := Finset.mem_filter.mp hz
      rw [topF_sets]
      exact ⟨hA₃₂ (hmem z hzr hzv).1, hyz, (hmem z hzr hzv).2.2⟩
    · obtain ⟨hzr, hyz⟩ := Finset.mem_filter.mp hz
      rw [topF_sets]
      simp only [up, restrict_sets, ite_t hyz]
      intro w hw
      exact ⟨hA₃₂ (hsub z hzr w hw.1).1, (r.gap z hzr w hw.1).2.2 y hyr hyz,
        (hsub z hzr w hw.1).2.2⟩

include hG hfG in
/-- **The limit lemma.** -/
theorem limit_lemma {U : Ultrafilter S.Pt} (hU : U ∈ S.meas v) (hdomU : dom ∈ U) :
    ∃ A₃, ∃ hA₃ : A₃ ∈ S.F v, A₃ ⊆ A₂ ∧ ∀ r ≤ topF v γ hγ hv A₃ hA₃, ∃ r' ≤ r, r' ∈ G := by
  let Yv : S.Pt → Set S.Pt := fun v' =>
    {x | x ∈ dom ∧ S.crit v' < S.crit x ∧ v' ∈ f x ∧ f x ∩ S.below v' ∈ S.F v'}
  let X : Set S.Pt := {v' | v' ∈ A₂ ∧ Yv v' ∈ U}
  let Y : Set S.Pt := {y | y ∈ dom ∧ ∀ v' ∈ X, S.crit v' < S.crit y → y ∈ Yv v'}
  let Z : Set S.Pt := {z | z ∈ A₂ ∧ S.Large z (Y ∩ S.below z)}
  have hYU : Y ∈ U := by
    have hd := diag_pt_mem hU (fun v' => if v' ∈ X then Yv v' else Set.univ) fun v' _ => by
      by_cases h : v' ∈ X
      · simp only [ite_t h]; exact h.2
      · simp only [ite_f h]; exact Filter.univ_mem
    filter_upwards [hd, hdomU] with x hx hxd
    refine ⟨hxd, fun v' hv' hlt => ?_⟩
    have := hx v' hlt; rwa [ite_t hv'] at this
  have hA₃ : A₂ ∩ (X ∪ Y ∪ Z) ∈ S.F v := by
    intro U' hU'
    refine Filter.inter_mem (hA₂ U' hU') ?_
    by_cases hUU : U = U'
    · subst hUU; exact Filter.mem_of_superset hYU fun x hx => Or.inl (Or.inr hx)
    · rcases belowM_or_belowM hU hU' hUU with h | h
      · exact Filter.mem_of_superset (Filter.inter_mem (h Y hYU) (hA₂ U' hU'))
          fun x hx => Or.inr ⟨hx.2, hx.1⟩
      · have hL := limit_mem hU hU' h (f := f)
          (Filter.mem_of_superset hdomU fun x hx => (hf x hx).1)
        filter_upwards [hL, hA₂ U' hU'] with y hyL hyA
        refine Or.inl (Or.inl ⟨hyA, ?_⟩)
        filter_upwards [hyL, hdomU, S.conc v U hU (S.crit y) (hA₂g y hyA).2] with x hx hxd hxc
        exact ⟨hxd, hxc.1, hx.1, hx.2⟩
  refine ⟨A₂ ∩ (X ∪ Y ∪ Z), hA₃, Set.inter_subset_left, fun r hr => ?_⟩
  have hTop := topF_isTop (lo := γ) (hlo := hγ) (hv := hv) _ hA₃
  have hrA : ∀ z ∈ r.pts, z ≠ v → z ∈ A₂ ∩ (X ∪ Y ∪ Z) := fun z hz hzv => by
    have := hTop.mem_of_le hr hz hzv; rw [topF_sets] at this; exact this.1
  have caseY : ∀ r' ≤ r, ∀ y ∈ r'.pts, y ≠ v → y ∈ Y →
      (∀ z ∈ r'.pts, S.crit z < S.crit y → z ∈ X) → ∃ r'' ≤ r', r'' ∈ G :=
    fun r' hr' y hy hyv hyY hlow =>
      limit_case_one hγ hv hG hA₂ hA₂g hdom hf hfg hfG hA₃ Set.inter_subset_left (hr'.trans hr)
        hy hyv hyY.1 fun z hz hlt => by
          have := hyY.2 z (hlow z hz hlt) hlt
          exact ⟨this.2.2.1, this.2.2.2⟩
  have hcritv : ∀ z ∈ r.pts, S.crit z ≤ S.crit v := r.crit_le
  -- insert a point of `Y` into the gap below `x`, all of whose points below are in `X`
  have insertY : ∀ x (hx : x ∈ r.pts) y (hy : y ∈ r.sets x) (hrefl : r.sets x ∩ S.below y ∈ S.F y),
      y ∈ Y → (∀ z ∈ r.pts, S.crit z < S.crit x → z ∈ X) → ∃ r'' ≤ r, r'' ∈ G := by
    intro x hx y hy hrefl hyY hlow
    have hyx := (r.gap x hx y hy).2.1
    obtain ⟨r'', h₁, h₂⟩ := caseY (r.insert hx hy hrefl) (r.insert_le hx hy hrefl) y
      (Finset.mem_insert_self _ _) (fun h => absurd (h ▸ hyx.trans_le (hcritv x hx)) (lt_irrefl _))
      hyY fun z hz hlt => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact absurd hlt (lt_irrefl _)
        · exact hlow z hz (hlt.trans hyx)
    exact ⟨r'', h₁.trans (r.insert_le hx hy hrefl), h₂⟩
  -- a point of `Y` among the reflection points of a large set
  have pick : ∀ x (hx : x ∈ r.pts) (V : Ultrafilter S.Pt), V ∈ S.meas x → Y ∈ V →
      ∃ y, ∃ hy : y ∈ r.sets x, r.sets x ∩ S.below y ∈ S.F y ∧ y ∈ Y := by
    intro x hx V hV hYV
    obtain ⟨y, ⟨hyY, hys⟩, hyrefl⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem
      (Filter.inter_mem hYV ((r.legal x hx).1 V hV)) (S.reflect x _ (r.legal x hx).1 V hV))
    exact ⟨y, hys, hyrefl, hyY⟩
  let Bad := r.pts.filter fun z => z ≠ v ∧ z ∉ X
  by_cases hB : Bad.Nonempty
  · obtain ⟨y₀, hy₀B, hmin⟩ := Bad.exists_min_image S.crit hB
    obtain ⟨hy₀, hy₀v, hy₀X⟩ := Finset.mem_filter.mp hy₀B
    have hbelow : ∀ z ∈ r.pts, S.crit z < S.crit y₀ → z ∈ X := fun z hz hlt => by
      by_contra hzX
      have hzv : z ≠ v := fun h => absurd (h ▸ hlt.trans_le (hcritv y₀ hy₀)) (lt_irrefl _)
      exact absurd (hmin z (Finset.mem_filter.mpr ⟨hz, hzv, hzX⟩)) (not_le.mpr hlt)
    rcases (hrA y₀ hy₀ hy₀v).2 with (hX | hY) | hZ
    · exact absurd hX hy₀X
    · exact caseY r le_rfl y₀ hy₀ hy₀v hY hbelow
    · obtain ⟨V, hV, hYV⟩ := hZ.2
      obtain ⟨y, hy, hrefl, hyY⟩ := pick y₀ hy₀ V hV (Filter.mem_of_superset hYV
        Set.inter_subset_left)
      exact insertY y₀ hy₀ y hy hrefl hyY hbelow
  · have hall : ∀ z ∈ r.pts, z ≠ v → z ∈ X := fun z hz hzv => by
      by_contra hzX
      exact hB ⟨z, Finset.mem_filter.mpr ⟨hz, hzv, hzX⟩⟩
    obtain ⟨y, hy, hrefl, hyY⟩ := pick v r.top_mem U hU hYU
    exact insertY v r.top_mem y hy hrefl hyY fun z hz hlt =>
      hall z hz fun h => absurd (h ▸ hlt) (lt_irrefl _)

end Limit

end Cond

end ForcingToolkit.Radin
