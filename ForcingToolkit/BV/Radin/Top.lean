/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Limit

/-!
# The Prikry property for top-only conditions of Radin forcing

`Cond.prikryAt_top`: every condition `⟨(v, A)⟩` of `R_v` above `β` has the Prikry property
(Cummings–Friedman–Golshani, arXiv:1601.03482, Lemma 3.32, specialised to Radin forcing).

Fix an open `D`, and let `E⁺` (conditions forcing a meeting with `D`) and `E⁻` (conditions with no
extension in `D`); both are open and regular, and their union is dense.

1. *Diagonalisation* (`exists_diag`): shrink `A` to `A₁` so that whenever a lower part `ℓ`
   followed by `(v, C)` lies in `E`, so does `ℓ ⌢ (v, A₁)`; the lower parts of each rank are few
   (`Low.card_lt`) and the measures are normal.
2. *The union trick* (`exists_large_of_diag`): shrink to `A₂` so that a point `w ∈ A₂` such that
   `ℓ ⌢ (w, B) ⌢ (v, A₁)` lies in `E` for some `B` certifies that the set `Wit E ℓ` of such `w`
   lies in some measure `U` of `v`.
3. *Minimal counterexample*: if `(v, A₂)` decides nothing, take `r ≤ (v, A₂)` in `E⁺ ∪ E⁻` with
   fewest points. If `r` is top-only, diagonalisation puts `(v, A₂)` in `E`. Otherwise write
   `r = ℓ ⌢ (w, B) ⌢ (v, C)`; then `w ∈ Wit E ℓ`, so `Wit E ℓ ∈ U`, and the limit lemma
   (`limit_lemma`) yields `A₃` with `E` dense below `ℓ ⌢ (v, A₃)`: a condition below `(v, A₂)` in
   `E` with fewer points than `r`.

## Search record (25 Dec 2026)

No formalised Radin or Magidor forcing exists (see `System.lean`); this is new.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

/-! ### Regular open sets -/

section Regular

variable {P : Type*} [Preorder P]

theorem isLowerSet_denseBelow (D : Set P) : IsLowerSet {r | DenseBelow D r} :=
  fun _ _ hba ha => DenseBelow.of_le ha hba

theorem denseBelow_regular (D : Set P) {r : P} (h : DenseBelow {r | DenseBelow D r} r) :
    DenseBelow D r := fun r' hr' => by
  obtain ⟨s, hs, hsD⟩ := h r' hr'
  obtain ⟨t, ht, htD⟩ := hsD s le_rfl
  exact ⟨t, ht.trans hs, htD⟩

theorem notD_regular {D : Set P} (hD : IsLowerSet D) {r : P} (h : DenseBelow (NotD D) r) :
    r ∈ NotD D := fun r' hr' hr'D => by
  obtain ⟨s, hs, hsN⟩ := h r' hr'
  exact hsN s le_rfl (hD hs hr'D)

theorem exists_le_mem_or (D : Set P) (hD : IsLowerSet D) (r : P) :
    ∃ r' ≤ r, DenseBelow D r' ∨ r' ∈ NotD D := by
  by_cases h : ∃ s ≤ r, s ∈ D
  · obtain ⟨s, hs, hsD⟩ := h
    exact ⟨s, hs, Or.inl (DenseBelow.of_mem hD hsD)⟩
  · exact ⟨r, le_rfl, Or.inr fun s hs hsD => h ⟨s, hs, hsD⟩⟩

end Regular

variable {S : MeasureSystem.{u}}

namespace Cond

open Classical

section Top

variable {v : S.Pt} {β : Ordinal.{u}} (hβ : β < S.crit v) (hv : (S.meas v).Nonempty)

/-- `A₁` diagonalises `E`: a lower part followed by `(v, C)` in `E` stays in `E` with `A₁`. -/
def Diag (E : Set (Cond S v β)) (A₁ : Set S.Pt) (hA₁ : A₁ ∈ S.F v) : Prop :=
  ∀ (ℓ : Low S β) (hℓ : ℓ.lb < S.crit v) (C : Set S.Pt) (hC : C ∈ S.F v),
    ℓ.gl (topF v ℓ.lb hℓ hv C hC) ∈ E → ℓ.gl (topF v ℓ.lb hℓ hv A₁ hA₁) ∈ E

theorem Diag.mono {E : Set (Cond S v β)} (hE : IsLowerSet E) {A₁ A₁' : Set S.Pt}
    {hA₁ : A₁ ∈ S.F v} {hA₁' : A₁' ∈ S.F v} (hd : Diag hv E A₁ hA₁) (h : A₁' ⊆ A₁) :
    Diag hv E A₁' hA₁' := fun ℓ hℓ C hC hEC =>
  hE (le_of_dle' (Low.gl_dle (topF_dle hA₁ hA₁' fun _ hy _ => h hy))) (hd ℓ hℓ C hC hEC)

/-- **Diagonalisation** over all lower parts. -/
theorem exists_diag (E : Set (Cond S v β)) (hE : IsLowerSet E) {A : Set S.Pt}
    (hA : A ∈ S.F v) : ∃ A₁, ∃ hA₁ : A₁ ∈ S.F v, A₁ ⊆ A ∧ Diag hv E A₁ hA₁ := by
  have hchoice : ∀ ℓ : Low S β, ∃ C ∈ S.F v, ∀ hℓ : ℓ.lb < S.crit v,
      (∃ C' : Set S.Pt, ∃ hC' : C' ∈ S.F v, ℓ.gl (topF v ℓ.lb hℓ hv C' hC') ∈ E) →
        ∀ hC : C ∈ S.F v, ℓ.gl (topF v ℓ.lb hℓ hv C hC) ∈ E := fun ℓ => by
    by_cases h : ∃ hℓ : ℓ.lb < S.crit v, ∃ C' : Set S.Pt, ∃ hC' : C' ∈ S.F v,
        ℓ.gl (topF v ℓ.lb hℓ hv C' hC') ∈ E
    · obtain ⟨_, C', hC', hE'⟩ := h
      exact ⟨C', hC', fun _ _ _ => hE'⟩
    · exact ⟨Set.univ, univ_mem_F v, fun hℓ hex => absurd ⟨hℓ, hex⟩ h⟩
  choose Cf hCf hCE using hchoice
  have hA₁ : A ∩ {x | ∀ ℓ : Low S β, ℓ.lb < S.crit x → x ∈ Cf ℓ} ∈ S.F v := fun U hU =>
    Filter.inter_mem (hA U hU)
      (diag_mem hU Low.lb (fun _ hξ => Low.card_lt hv hξ) Cf fun ℓ _ => hCf ℓ U hU)
  refine ⟨_, hA₁, Set.inter_subset_left, fun ℓ hℓ C hC hEC => ?_⟩
  exact hE (le_of_dle' (Low.gl_dle (topF_dle (hCf ℓ) hA₁ fun y hy hly => hy.2 ℓ hly)))
    (hCE ℓ hℓ ⟨C, hC, hEC⟩ (hCf ℓ))

/-- The points `w` such that `ℓ ⌢ (w, B) ⌢ (v, A₁)` lies in `E` for some `B`. -/
def Wit (E : Set (Cond S v β)) (A₁ : Set S.Pt) (hA₁ : A₁ ∈ S.F v) (ℓ : Low S β) : Set S.Pt :=
  {w | ∃ (hlb : ℓ.lb < S.crit w) (hwv : S.crit w < S.crit v) (B : Set S.Pt) (hB : S.Legal w B)
    (hg : ∀ z ∈ B, ℓ.lb < S.crit z ∧ S.crit z < S.crit w),
    glue (ℓ.gl (top w ℓ.lb hlb B hB hg)) (topF v (S.crit w) hwv hv A₁ hA₁) ∈ E}

include hβ in
/-- A top-only condition below `(v, A₂)` in `E` puts `(v, A₂)` in `E`. -/
theorem mem_of_isTop {E : Set (Cond S v β)} (hE : IsLowerSet E) {A₁ A₂ : Set S.Pt}
    {hA₁ : A₁ ∈ S.F v} (hd : Diag hv E A₁ hA₁) (hA₂ : A₂ ∈ S.F v) (h₂₁ : A₂ ⊆ A₁)
    {r : Cond S v β} (hrE : r ∈ E) (hrt : r.IsTop) : topF v β hβ hv A₂ hA₂ ∈ E := by
  have hrs : r.sets v ∈ S.F v := (r.legal v r.top_mem).1
  have h₁ : topF v β hβ hv (r.sets v) hrs ∈ E :=
    hE (le_of_dle' (topF_dle_of_isTop hrt hrs fun y hy _ _ => hy)) hrE
  have h₂ := hd none hβ (r.sets v) hrs h₁
  exact hE (le_of_dle' (topF_dle hA₁ hA₂ fun y hy _ => h₂₁ hy)) h₂

include hβ in
/-- **The step**: a condition below `(v, A₂)` in a regular open `E`, not top-only, can be
replaced by one with fewer points. -/
theorem exists_fewer {E : Set (Cond S v β)} (hE : IsLowerSet E)
    (hreg : ∀ r, DenseBelow E r → r ∈ E) {A₁ A₂ : Set S.Pt} {hA₁ : A₁ ∈ S.F v}
    (hd : Diag hv E A₁ hA₁) (hA₂ : A₂ ∈ S.F v) (h₂₁ : A₂ ⊆ A₁)
    (hpart : ∀ x ∈ A₂, ∀ ℓ : Low S β, ℓ.lb < S.crit x → x ∈ Wit hv E A₁ hA₁ ℓ →
      ∃ U ∈ S.meas v, Wit hv E A₁ hA₁ ℓ ∈ U)
    {r : Cond S v β} (hr : r ≤ topF v β hβ hv A₂ hA₂) (hrE : r ∈ E) (hrt : ¬ r.IsTop) :
    ∃ r' ≤ topF v β hβ hv A₂ hA₂, r' ∈ E ∧ r'.pts.card < r.pts.card := by
  have hTop := topF_isTop (lo := β) (hlo := hβ) (hv := hv) A₂ hA₂
  obtain ⟨w, hw, hwv, hup⟩ := r.exists_pred hrt
  obtain ⟨ℓ, hlb, hB, hg, hdec⟩ := Low.decomp (r.low w hw)
  set B := (r.low w hw).sets w
  have hwc : S.crit w < S.crit v := r.crit_lt_top hw hwv
  have hrs : r.sets v ∈ S.F v := (r.legal v r.top_mem).1
  -- `ℓ ⌢ (w, B) ⌢ (v, r.sets v) ≤* r`, so it lies in `E`
  have h₁ : glue (r.low w hw) (topF v (S.crit w) hwc hv (r.sets v) hrs) ≤* r := by
    conv_rhs => rw [← glue_low_up r hw hwv]
    refine glue_dle (dle_refl' _) (topF_dle_of_isTop hup hrs fun y hy hwy _ => ?_)
    simp only [up]; rw [ite_t hwc]; exact hy
  rw [hdec] at h₁
  have hr₁ := hE (le_of_dle' h₁) hrE
  have hr₂ := hd (some ⟨w, ℓ.gl (top w ℓ.lb hlb B hB hg)⟩) hwc (r.sets v) hrs hr₁
  have hwW : w ∈ Wit hv E A₁ hA₁ ℓ := ⟨hlb, hwc, B, hB, hg, hr₂⟩
  have hwA : w ∈ A₂ := by
    have := hTop.mem_of_le hr hw hwv; rw [topF_sets] at this; exact this.1
  obtain ⟨U, hU, hWU⟩ := hpart w hwA ℓ hlb hwW
  -- the limit lemma above `ℓ`
  have hγ : ℓ.lb < S.crit v := hlb.trans hwc
  set A₂' := A₂ ∩ {y | ℓ.lb < S.crit y ∧ S.crit y < S.crit v}
  have hA₂' : A₂' ∈ S.F v := F_inter hA₂ (between_mem_F hγ)
  have hW : ∀ y, ∃ B' : Set S.Pt, y ∈ Wit hv E A₁ hA₁ ℓ →
      ∃ (hlb : ℓ.lb < S.crit y) (hwv : S.crit y < S.crit v) (hB : S.Legal y B')
        (hg : ∀ z ∈ B', ℓ.lb < S.crit z ∧ S.crit z < S.crit y),
        glue (ℓ.gl (top y ℓ.lb hlb B' hB hg)) (topF v (S.crit y) hwv hv A₁ hA₁) ∈ E := by
    intro y
    by_cases hy : y ∈ Wit hv E A₁ hA₁ ℓ
    · obtain ⟨hlb, hwv, B', hB, hg, hE'⟩ := hy
      exact ⟨B', fun _ => ⟨hlb, hwv, hB, hg, hE'⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose f hf using hW
  set dom := Wit hv E A₁ hA₁ ℓ ∩ A₂'
  have hfL : ∀ y ∈ dom, S.Legal y (f y) := fun y hy => by
    obtain ⟨_, _, hB, _, _⟩ := hf y hy.1; exact hB
  have hfg : ∀ y ∈ dom, ∀ z ∈ f y, ℓ.lb < S.crit z ∧ S.crit z < S.crit y := fun y hy => by
    obtain ⟨_, _, _, hg, _⟩ := hf y hy.1; exact hg
  have hA₂'g : ∀ y ∈ A₂', ℓ.lb < S.crit y ∧ S.crit y < S.crit v := fun y hy => hy.2
  have hG : IsLowerSet {t : Cond S v ℓ.lb | ℓ.gl t ∈ E} :=
    fun _ _ hba ha => hE (Low.gl_mono hba) ha
  have hfG : ∀ y (hy : y ∈ dom), glue (top y ℓ.lb (hA₂'g y (Set.inter_subset_right hy)).1 (f y)
      (hfL y hy) (hfg y hy)) (topF v (S.crit y) (hA₂'g y (Set.inter_subset_right hy)).2 hv A₂'
      hA₂') ∈ {t : Cond S v ℓ.lb | ℓ.gl t ∈ E} := fun y hy => by
    obtain ⟨_, _, _, _, hE'⟩ := hf y hy.1
    show ℓ.gl _ ∈ E
    rw [Low.gl_glue]
    exact hE (le_of_dle' (glue_dle (dle_refl' _) (topF_dle hA₁ hA₂'
      fun z hz _ => h₂₁ hz.1))) hE'
  obtain ⟨A₃, hA₃, hA₃₂, hdense⟩ := limit_lemma hγ hv hG hA₂' hA₂'g Set.inter_subset_right hfL
    hfg hfG hU (Filter.inter_mem hWU (hA₂' U hU))
  refine ⟨ℓ.gl (topF v ℓ.lb hγ hv A₃ hA₃), ?_, hreg _ (Low.denseBelow_gl hE hdense), ?_⟩
  · -- below `(v, A₂)`
    have hℓr : ∀ z ∈ ℓ.pts, z ∈ r.pts ∧ ℓ.sets z = r.sets z ∧ z ≠ v := fun z hz => by
      have hzl : z ∈ (r.low w hw).pts := by rw [hdec, Low.gl_pts]; exact Finset.mem_union_left _ hz
      obtain ⟨hzr, hzw⟩ := Finset.mem_filter.mp hzl
      refine ⟨hzr, ?_, fun h => absurd (h ▸ hzw) (not_le.mpr hwc)⟩
      have := congrArg (fun c : Cond S w β => c.sets z) hdec
      rw [Low.gl_sets_of_mem _ hz] at this
      rw [← this]; simp only [low]; rw [ite_t hzw]
    refine hTop.le_of (fun z hz hzv => ?_) (fun z hz => ?_)
    · rw [Low.gl_pts] at hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hTop.mem_of_le hr (hℓr z hz).1 hzv
      · exact absurd (Finset.mem_singleton.mp hz) hzv
    · rw [Low.gl_pts] at hz
      rcases Finset.mem_union.mp hz with hz' | hz'
      · rw [Low.gl_sets_of_mem _ hz', (hℓr z hz').2.1]
        exact hTop.sets_subset_of_le hr (hℓr z hz').1
      · rw [Low.gl_sets_of_mem_top _ hz', Finset.mem_singleton.mp hz', topF_sets, topF_sets]
        intro y hy
        exact ⟨(hA₃₂ hy.1).1, (Low.le_lb ℓ).trans_lt hy.2.1, hy.2.2⟩
  · -- fewer points
    have hcard : r.pts.card = ℓ.pts.card + 1 + 1 := by
      conv_lhs => rw [← glue_low_up r hw hwv]
      rw [card_glue, hdec, Low.card_gl, (top_isTop _ _ _ _ _ _).card, hup.card]
    rw [Low.card_gl, (topF_isTop _ _).card, hcard]
    omega

include hv in
/-- **The Prikry property for top-only conditions of a nontrivial point.** -/
theorem prikryAt_top {q : Cond S v β} (hq : q.IsTop) : PrikryAt q := by
  intro D hD
  let Ep : Set (Cond S v β) := {r | DenseBelow D r}
  let Em : Set (Cond S v β) := NotD D
  have hEp : IsLowerSet Ep := isLowerSet_denseBelow D
  have hEm : IsLowerSet Em := isLowerSet_notD D
  have hβ : β < S.crit v := q.lo_lt_crit_top
  have hA : q.sets v ∈ S.F v := (q.legal v q.top_mem).1
  obtain ⟨A₁', hA₁', hA₁'A, hdp'⟩ := exists_diag hv Ep hEp hA
  obtain ⟨A₁, hA₁, hA₁A, hdm⟩ := exists_diag hv Em hEm hA₁'
  have hdp : Diag hv Ep A₁ hA₁ := hdp'.mono hv hEp hA₁A
  obtain ⟨Bp, hBp, hpartp⟩ :=
    exists_large_of_diag Low.lb (fun _ hξ => Low.card_lt (β := β) hv hξ) (Wit hv Ep A₁ hA₁)
  obtain ⟨Bm, hBm, hpartm⟩ :=
    exists_large_of_diag Low.lb (fun _ hξ => Low.card_lt (β := β) hv hξ) (Wit hv Em A₁ hA₁)
  set A₂ := A₁ ∩ Bp ∩ Bm
  have hA₂ : A₂ ∈ S.F v := F_inter (F_inter hA₁ hBp) hBm
  have h₂₁ : A₂ ⊆ A₁ := fun _ hx => hx.1.1
  refine ⟨topF v β hβ hv A₂ hA₂, topF_dle_of_isTop hq hA₂ fun y hy _ _ => hA₁'A (hA₁A hy.1.1),
    ?_⟩
  suffices h : topF v β hβ hv A₂ hA₂ ∈ Ep ∨ topF v β hβ hv A₂ hA₂ ∈ Em by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  by_contra hno
  have hex : ∃ n, ∃ r ≤ topF v β hβ hv A₂ hA₂, (r ∈ Ep ∨ r ∈ Em) ∧ r.pts.card = n := by
    obtain ⟨r, hr, hrE⟩ := exists_le_mem_or D hD (topF v β hβ hv A₂ hA₂)
    exact ⟨_, r, hr, hrE, rfl⟩
  obtain ⟨r, hr, hrE, hrn⟩ := Nat.find_spec hex
  by_cases hrt : r.IsTop
  · rcases hrE with h | h
    · exact hno (Or.inl (mem_of_isTop hβ hv hEp hdp hA₂ h₂₁ h hrt))
    · exact hno (Or.inr (mem_of_isTop hβ hv hEm hdm hA₂ h₂₁ h hrt))
  · rcases hrE with h | h
    · obtain ⟨r', hr', hr'E, hlt⟩ := exists_fewer hβ hv hEp (fun r => denseBelow_regular D)
        hdp hA₂ h₂₁ (fun x hx => hpartp x hx.1.2) hr h hrt
      exact Nat.find_min hex (hrn ▸ hlt) ⟨r', hr', Or.inl hr'E, rfl⟩
    · obtain ⟨r', hr', hr'E, hlt⟩ := exists_fewer hβ hv hEm (fun r => notD_regular hD)
        hdm hA₂ h₂₁ (fun x hx => hpartm x hx.2) hr h hrt
      exact Nat.find_min hex (hrn ▸ hlt) ⟨r', hr', Or.inr hr'E, rfl⟩

end Top

/-- **The Prikry property for all top-only conditions** (trivial top points are trivial). -/
theorem prikryAt_of_isTop {v : S.Pt} {β : Ordinal.{u}} {q : Cond S v β} (hq : q.IsTop) :
    PrikryAt q := by
  by_cases hv : (S.meas v).Nonempty
  · exact prikryAt_top hv hq
  · exact DecisiveAt.prikryAt one_lt_two
      (decisiveAt_of_meas_eq_empty hq (Set.not_nonempty_iff_eq_empty.mp hv) 2)

end Cond

end ForcingToolkit.Radin
