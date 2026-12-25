/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForcingToolkit.BV.Radin.Split
public import ForcingToolkit.BV.Radin.DirectClosure

/-!
# The Prikry property of Radin forcing, reduced to conditions with only the top point

The Prikry property of `R_u` is proved by induction on `crit u` (Cummings, TAMS 329 (1992) §3;
Gitik, Handbook §5, Thm. 5.12; E, Thm. 6.5). For a condition with a point `x` below the top,
factor at the last such point: the lower factor is a condition of `R_x`, which has the Prikry
property by induction, and the upper factor has only the top point. The upper factor is decisive
for families of `#(R_x)` open sets, by the Prikry property of top-only conditions and the direct
closure (`Cond.directClosedAt`) through the transfinite Baire argument; and `#(R_x) < crit u` by
the strong-limit field `small`. The product lemma (`Prikry.prikryAt_prod`) then gives the Prikry
property at the condition.

The remaining case, conditions `⟨(u, A)⟩` with only the top point, is the combinatorial heart
(diagonalisation over lower parts plus the coherence argument). It is the hypothesis `htop`
below, assumed with the induction hypothesis available. The Baire argument is the hypothesis
`hBaire`, discharged from PaperLib's `Forcing.IsClosedBelow.isDistributiveBelow` in
`ForcingToolkit/BV/Radin/Closure.lean`, so that this file needs only Mathlib.

## Main results

* `Cond.card_lt`: `#(R_x above lo) < crit u` for a nontrivial `u` above `x`.
* `Cond.exists_pred`: a condition with points below the top has a last one, and its upper part
  has only the top point.
* `Cond.decisiveAt_of_meas_eq_empty`: below a trivial top point the forcing is trivial.
* `Cond.prikryAt_of_top`: **the reduction**: the Prikry property for top-only conditions (with
  the induction hypothesis) gives the Prikry property for every condition of every `R_v`.

## Search record (25 Dec 2026)

No Prikry property of Radin forcing (or Magidor forcing) exists in any proof assistant; see
`System.lean`. xccElephant's `prikry_lemma` (plain Prikry forcing, inside `M ⊨ ZFC`) is a
one-measure Rowbottom argument with no factorisation. New.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal MeasureSystem Prikry

variable {S : MeasureSystem.{u}}

namespace Cond

/-! ### Counting conditions -/

/-- A condition of `R_x` is determined by its points and its sets, all of which lie at or below
`x`. -/
theorem card_le (x : S.Pt) (lo : Ordinal.{u}) :
    #(Cond S x lo) ≤ (2 : Cardinal) ^ (#{y // S.crit y ≤ S.crit x} +
      #{y // S.crit y ≤ S.crit x} * #{y // S.crit y ≤ S.crit x}) := by
  set T := {y // S.crit y ≤ S.crit x}
  let Φ : Cond S x lo → Set T × (T → Set T) := fun c =>
    (Subtype.val ⁻¹' (c.pts : Set S.Pt), fun y => Subtype.val ⁻¹' c.sets y.1)
  have hinj : Function.Injective Φ := by
    intro c c' h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hpts : c.pts = c'.pts := by
      ext y
      constructor
      · intro hy
        have : (⟨y, c.crit_le y hy⟩ : T) ∈ Subtype.val ⁻¹' (c.pts : Set S.Pt) := hy
        rw [show Subtype.val ⁻¹' (c.pts : Set S.Pt) = Subtype.val ⁻¹' (c'.pts : Set S.Pt)
          from h₁] at this
        exact this
      · intro hy
        have : (⟨y, c'.crit_le y hy⟩ : T) ∈ Subtype.val ⁻¹' (c'.pts : Set S.Pt) := hy
        rw [show Subtype.val ⁻¹' (c'.pts : Set S.Pt) = Subtype.val ⁻¹' (c.pts : Set S.Pt)
          from h₁.symm] at this
        exact this
    refine Cond.ext hpts (funext fun y => ?_)
    by_cases hy : y ∈ c.pts
    · have hyT : S.crit y ≤ S.crit x := c.crit_le y hy
      have hpre := congrFun h₂ ⟨y, hyT⟩
      ext z
      constructor
      · intro hz
        have hzT : S.crit z ≤ S.crit x := ((c.gap y hy z hz).2.1.trans_le hyT).le
        have : (⟨z, hzT⟩ : T) ∈ Subtype.val ⁻¹' c.sets y := hz
        rw [show Subtype.val ⁻¹' c.sets y = Subtype.val ⁻¹' c'.sets y from hpre] at this
        exact this
      · intro hz
        have hy' : y ∈ c'.pts := hpts ▸ hy
        have hzT : S.crit z ≤ S.crit x := ((c'.gap y hy' z hz).2.1.trans_le hyT).le
        have : (⟨z, hzT⟩ : T) ∈ Subtype.val ⁻¹' c'.sets y := hz
        rw [show Subtype.val ⁻¹' c'.sets y = Subtype.val ⁻¹' c.sets y from hpre.symm] at this
        exact this
    · rw [c.sets_out y hy, c'.sets_out y (hpts ▸ hy)]
  have h := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_prod, Cardinal.mk_arrow, Cardinal.mk_set] at h
  simp only [Cardinal.lift_id] at h
  rwa [Cardinal.power_add, Cardinal.power_mul]

/-- **Few conditions below a nontrivial point**: `#(R_x above lo) < crit u` whenever `u` is
nontrivial and `crit x < crit u`. -/
theorem card_lt {x u : S.Pt} (lo : Ordinal.{u}) (hu : (S.meas u).Nonempty)
    (hxu : S.crit x < S.crit u) : #(Cond S x lo) < (S.crit u).card := by
  refine (card_le x lo).trans_lt ?_
  set N := #{y // S.crit y ≤ S.crit x}
  rcases lt_or_ge N ℵ₀ with hN | hN
  · exact (Cardinal.power_lt_aleph0 Cardinal.ofNat_lt_aleph0
      (Cardinal.add_lt_aleph0 hN (Cardinal.mul_lt_aleph0 hN hN))).trans (S.infinite u hu)
  · rw [Cardinal.mul_eq_self hN, Cardinal.add_eq_self hN]
    exact S.small u hu _ hxu

/-! ### The last point below the top -/

variable {u : S.Pt} {lo : Ordinal.{u}}

/-- A condition with points below the top has a last one; the part above it is top-only. -/
theorem exists_pred (p : Cond S u lo) (hp : ¬ p.IsTop) :
    ∃ x, ∃ hx : x ∈ p.pts, ∃ hxu : x ≠ u, (p.up x hx hxu).IsTop := by
  classical
  have hne : (p.pts.erase u).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
    rcases h with h | h
    · exact absurd (h ▸ p.top_mem) (Finset.notMem_empty u)
    · exact hp h
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ S.crit hne
  obtain ⟨hxu, hxp⟩ := Finset.mem_erase.mp hx
  refine ⟨x, hxp, hxu, ?_⟩
  ext y
  simp only [up, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hyp, hxy⟩
    by_contra hyu
    exact absurd (hmax y (Finset.mem_erase.mpr ⟨hyu, hyp⟩)) (not_le.mpr hxy)
  · rintro rfl
    exact ⟨p.top_mem, p.crit_lt_top hxp hxu⟩

theorem IsTop.of_dle {p q : Cond S u lo} (hp : p.IsTop) (hq : q ≤* p) : q.IsTop := by
  unfold IsTop; rw [hq.2]; exact hp

/-- Below a top-only condition of a trivial top point there is nothing but itself. -/
theorem eq_of_le_of_meas_eq_empty {p r : Cond S u lo} (hp : p.IsTop) (hu : S.meas u = ∅)
    (hr : r ≤ p) : r = p := by
  have hpu : p.sets u = ∅ := (p.legal u p.top_mem).eq_empty_of_meas_eq_empty hu
  have hnxt : ∀ y ∈ r.pts, p.nxt y = u := fun y hy => by
    have := p.nxt_mem (r.crit_le y hy)
    unfold IsTop at hp; rw [hp] at this; exact Finset.mem_singleton.mp this
  have hpts : r.pts = p.pts := by
    apply le_antisymm _ hr.1
    intro y hy
    by_contra hyp
    have := (hr.2 y hy).2 hyp
    rw [hnxt y hy, hpu] at this
    exact this
  refine Cond.ext hpts (funext fun y => ?_)
  by_cases hy : y ∈ r.pts
  · have := (hr.2 y hy).1
    rw [hnxt y hy, hpu] at this
    rw [Set.subset_empty_iff.mp this]
    have hyu : y = u := by
      have h' := hy; rw [hpts] at h'; unfold IsTop at hp; rw [hp] at h'
      exact Finset.mem_singleton.mp h'
    rw [hyu, hpu]
  · rw [r.sets_out y hy, p.sets_out y (hpts ▸ hy)]

/-- Below a top-only condition of a trivial top point the forcing is trivial, so the condition
decides every family of open sets. -/
theorem decisiveAt_of_meas_eq_empty {p : Cond S u lo} (hp : p.IsTop) (hu : S.meas u = ∅)
    (κ : Cardinal.{u}) : DecisiveAt κ p := by
  intro I _ D _
  refine ⟨p, dle_refl' p, fun i => ?_⟩
  by_cases h : p ∈ D i
  · exact Or.inl fun r hr => ⟨r, le_rfl, eq_of_le_of_meas_eq_empty hp hu hr ▸ h⟩
  · exact Or.inr fun r hr hrD => h (eq_of_le_of_meas_eq_empty hp hu hr ▸ hrD)

/-! ### The reduction -/

/-- **Reduction of the Prikry property of Radin forcing to top-only conditions.**

Assume (`hBaire`) that direct closure below `q` and the Prikry property at the direct extensions
of `q` make `q` decisive (the transfinite Baire argument; PaperLib), and (`htop`) that for every
point `v`, if all `R_w` with `crit w < crit v` have the Prikry property, then so does every
top-only condition of `R_v`. Then every condition of every `R_v` has the Prikry property. -/
theorem prikryAt_of_top
    (hBaire : ∀ (v : S.Pt) (β : Ordinal.{u}) (q : Cond S v β) (κ : Cardinal.{u}),
      DirectClosedAt κ q → (∀ q', q' ≤* q → PrikryAt q') → DecisiveAt κ q)
    (htop : ∀ v : S.Pt, (∀ w : S.Pt, S.crit w < S.crit v → ∀ β (p : Cond S w β), PrikryAt p) →
      ∀ β (q : Cond S v β), q.IsTop → PrikryAt q) :
    ∀ (v : S.Pt) (β : Ordinal.{u}) (p : Cond S v β), PrikryAt p := by
  have key : ∀ o : Ordinal.{u}, ∀ v : S.Pt, S.crit v = o → ∀ β (p : Cond S v β), PrikryAt p := by
    intro o
    induction o using WellFoundedLT.induction with
    | _ o ih =>
      intro v hv β p
      have IH : ∀ w : S.Pt, S.crit w < S.crit v → ∀ β (p : Cond S w β), PrikryAt p :=
        fun w hw => ih _ (hv ▸ hw) w rfl
      by_cases hp : p.IsTop
      · exact htop v IH β p hp
      · obtain ⟨x, hx, hxu, hup⟩ := p.exists_pred hp
        have hxv : S.crit x < S.crit v := p.crit_lt_top hx hxu
        have hlow : PrikryAt (p.low x hx) := IH x hxv β _
        have hdir : ∀ q', q' ≤* p.up x hx hxu → PrikryAt q' :=
          fun q' hq' => htop v IH _ q' (hup.of_dle hq')
        by_cases hv' : (S.meas v).Nonempty
        · refine p.prikryAt_of_split hx hxu (card_lt β hv' hxv) hlow ?_
          refine hBaire v _ _ _ ?_ hdir
          refine (p.up x hx hxu).directClosedAt fun y hy _ => ?_
          unfold IsTop at hup; rw [hup] at hy
          rw [Finset.mem_singleton.mp hy]
        · exact p.prikryAt_of_split hx hxu (Order.lt_succ _) hlow
            (decisiveAt_of_meas_eq_empty hup (Set.not_nonempty_iff_eq_empty.mp hv') _)
  exact fun v => key _ v rfl

end Cond

end ForcingToolkit.Radin
