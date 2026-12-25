/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Łoś-type facts for almost-huge towers (WP-A item T2, shared infrastructure)

The tower embedding `j : V → M` of `Tower κ l` is not available as an object; facts about
`M` are read off representatives at stages. This module proves the basic correspondences
that the remaining items of T2 use (the reflection of paper §6, `j(R(m,κ)) = R(m,λ)` and the
closure arguments of Eskew 2.9; Erdős #739 paper v2,
Javilop/erdos-739-chromatic-interpolation@fc32105):

* `Tower.press`: a point chosen from each sample is constant almost everywhere (normality,
  the measure form of "every choice function on `j '' δ` is `j(y)`").
* `Tower.ordRep`: an ordinal below the order type of the sample is the position of a fixed
  point `y < δ` (ordinals below `δ` are represented, `[x ↦ ot (x ∩ y)] = y`).
* `Tower.ordRep_eq`: distinct points give a.e. distinct positions.
* `Tower.setRep`, `Tower.setRep_unique`: a subset of the sample chosen at each sample is
  `x ∩ s` for a unique `s ⊆ δ` (every subset of `j '' δ` in `M` is `j '' s`).
* `Tower.boundedRep`: a function into `κ` at stage `γ` is, at some later stage, the position
  of a fixed point (`j κ ≤ l`).
* `Tower.type_congr`: order isomorphisms between subsets of `δ` restrict to almost every
  sample (`j(e) ↾ j '' A = j ∘ e`).
* `Tower.cofinalFull_reflect`, `Tower.cofinalFull_of_ae`: `typein b` has no shorter cofinal
  subset iff almost every `ot (x ∩ b)` has none (regular cardinals below `λ` correspond to
  regular cardinals at the samples; used for the labels of `R(m,κ)` versus `R(m,λ)`).

## Search record (25 Dec 2026, before writing)
* BZ (SerafimBatzoglou/supercompact-galvin@e1705c5) `Sample.diag`, `restrict`, `Target`:
  diagonal intersections for one sample family; no representation lemmas.
* Mathlib fc4f59e: `Ordinal.enum`, `Ordinal.typein_enum`, `Ordinal.type_eq`,
  `RelIso.ordinalType_congr` (used); `Order.cof`, `Ordinal.cof` (`CofinalFull` is the
  order-type form used here, which avoids cardinal arithmetic inside the samples); no
  ultrapowers by normal measures.
* `gh search code --language lean`: "normal measure" pressing down 0, "Los theorem"
  ultrapower (Flypitch-style first-order Łoś for ultraproducts of structures, not normal
  measures on sets of ordinals).
-/
module

public import ForcingToolkit.BV.LargeCardinal.TowerLift

@[expose] public section
noncomputable section

open Cardinal Set Filter

universe u

namespace ForcingToolkit.BV

open Propagation

variable {κ l : Cardinal.{u}}

namespace Tower

variable (𝒯 : Tower κ l)

/-- Pressing down: a point chosen from each sample is constant almost everywhere. -/
theorem press {δ : Points l} {g : Set (Points l) → Points l}
    (hg : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), g x ∈ x) :
    ∃ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), g x = y := by
  by_contra hn
  have h : ∀ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), g x ≠ y :=
    fun y hy => Ultrafilter.eventually_not.2 fun e => hn ⟨y, hy, e⟩
  obtain ⟨x, hx, hd⟩ := (hg.and (𝒯.diagonal δ _ h)).exists
  exact hd _ hx rfl

/-- Ordinals below the order type of the sample are positions of a fixed point. -/
theorem ordRep {δ : Points l} {ζ : Set (Points l) → Ordinal.{u}}
    (hζ : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ζ x < Ordinal.type (α := ↥(x : Set (Points l))) (· < ·)) :
    ∃ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ∃ hy : y ∈ x, ζ x = Ordinal.typein (α := ↥(x : Set (Points l))) (· < ·) ⟨y, hy⟩ := by
  classical
  let g (x : Set (Points l)) : Points l :=
    if h : ζ x < Ordinal.type (α := ↥(x : Set (Points l))) (· < ·) then
      (Ordinal.enum (α := ↥(x : Set (Points l))) (· < ·) ⟨ζ x, h⟩).1
    else δ
  have hg (x : Set (Points l)) (h : ζ x < Ordinal.type (α := ↥(x : Set (Points l))) (· < ·)) :
      g x = (Ordinal.enum (α := ↥(x : Set (Points l))) (· < ·) ⟨ζ x, h⟩).1 := by
    simp only [g, h, ↓reduceDIte]
  obtain ⟨y, hy, he⟩ := 𝒯.press (g := g) (hζ.mono fun x h => by rw [hg x h]; exact Subtype.prop _)
  refine ⟨y, hy, (hζ.and he).mono fun x ⟨h, e⟩ => ?_⟩
  rw [hg x h] at e
  subst e
  exact ⟨Subtype.prop _, (Ordinal.typein_enum _ h).symm⟩

theorem type_lt_of_mem {s : Set (Points l)} {y : Points l} (hy : y ∈ s) :
    Ordinal.type (α := ↥(s ∩ Iio y)) (· < ·) < Ordinal.type (α := ↥s) (· < ·) := by
  rw [type_inter_Iio hy]
  exact Ordinal.typein_lt_type _ _

theorem ordRep_lt {δ y y' : Points l} (hy : y < δ) (hlt : y < y') :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      Ordinal.type (α := ↥(x ∩ Iio y)) (· < ·) < Ordinal.type (α := ↥(x ∩ Iio y')) (· < ·) :=
  (𝒯.fine δ y hy).mono fun x hm => by
    have e := type_lt_of_mem (s := x ∩ Iio y') ⟨hm, hlt⟩
    rwa [inter_Iio_inter_Iio hlt.le] at e

/-- Distinct points have distinct positions almost everywhere. -/
theorem ordRep_eq {δ y y' : Points l} (hy : y < δ) (hy' : y' < δ)
    (h : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      Ordinal.type (α := ↥(x ∩ Iio y)) (· < ·) = Ordinal.type (α := ↥(x ∩ Iio y')) (· < ·)) :
    y = y' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx, hl⟩ := (h.and (𝒯.ordRep_lt hy hlt)).exists
    exact (ne_of_lt hl) hx
  · obtain ⟨x, hx, hl⟩ := (h.and (𝒯.ordRep_lt hy' hlt)).exists
    exact (ne_of_lt hl) hx.symm

/-- A subset of the sample chosen at each sample is `x ∩ s` for a fixed `s`. -/
theorem setRep {δ : Points l} {S : Set (Points l) → Set (Points l)}
    (hS : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), S x ⊆ x) :
    ∃ s ⊆ Iio δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), S x = x ∩ s := by
  let s : Set (Points l) := {y | y < δ ∧ ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), y ∈ S x}
  have hy : ∀ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), (y ∈ S x ↔ y ∈ s) := by
    intro y hyδ
    by_cases h : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), y ∈ S x
    · exact h.mono fun x hx => ⟨fun _ => ⟨hyδ, h⟩, fun _ => hx⟩
    · exact (Ultrafilter.eventually_not.2 h).mono fun x hx =>
        ⟨fun e => (hx e).elim, fun e => (h e.2).elim⟩
  refine ⟨s, fun y h => h.1, ((𝒯.diagonal δ _ hy).and hS).mono fun x ⟨hd, hsub⟩ => ?_⟩
  ext z
  exact ⟨fun hz => ⟨hsub hz, (hd z (hsub hz)).1 hz⟩, fun ⟨hz, hzs⟩ => (hd z hz).2 hzs⟩

theorem setRep_unique {δ : Points l} {s s' : Set (Points l)} (hs : s ⊆ Iio δ)
    (hs' : s' ⊆ Iio δ)
    (h : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), x ∩ s = x ∩ s') : s = s' := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hm⟩ := (h.and (𝒯.fine δ y (hs hy))).exists
    have e : y ∈ x ∩ s' := hx ▸ (show y ∈ x ∩ s from ⟨hm, hy⟩)
    exact e.2
  · intro hy
    obtain ⟨x, hx, hm⟩ := (h.and (𝒯.fine δ y (hs' hy))).exists
    have e : y ∈ x ∩ s := hx.symm ▸ (show y ∈ x ∩ s' from ⟨hm, hy⟩)
    exact e.2

/-- A function into `κ` at stage `γ` is, at a later stage `δ`, the position of a fixed
point `y < δ` (`j κ ≤ l`). -/
theorem boundedRep (γ : Points l) (f : Set (Points l) → Points κ) :
    ∃ δ, γ ≤ δ ∧ ∃ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ∃ hy : y ∈ x, (Ordinal.ToType.mk.symm (f (x ∩ Iio γ))).1 =
        Ordinal.typein (α := ↥(x : Set (Points l))) (· < ·) ⟨y, hy⟩ := by
  obtain ⟨δ, hγδ, hb⟩ := 𝒯.bounded γ f
  obtain ⟨y, hy, he⟩ := 𝒯.ordRep hb
  exact ⟨δ, hγδ, y, hy, he⟩

/-- An order isomorphism between two subsets of `δ` restricts to almost every sample:
samples are closed under it and its inverse (`j(e)` restricted to `j '' A` is `j ∘ e`). -/
theorem type_congr {δ : Points l} {A B : Set (Points l)} (hA : A ⊆ Iio δ) (hB : B ⊆ Iio δ)
    (e : (· < · : ↥A → ↥A → Prop) ≃r (· < · : ↥B → ↥B → Prop)) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      Ordinal.type (α := ↥(x ∩ A)) (· < ·) = Ordinal.type (α := ↥(x ∩ B)) (· < ·) := by
  have h₁ : ∀ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ∀ hy : y ∈ A, (e ⟨y, hy⟩).1 ∈ x := by
    intro y _
    by_cases hy : y ∈ A
    · exact (𝒯.fine δ _ (hB (e ⟨y, hy⟩).2)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => (hy h).elim
  have h₂ : ∀ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ∀ hy : y ∈ B, (e.symm ⟨y, hy⟩).1 ∈ x := by
    intro y _
    by_cases hy : y ∈ B
    · exact (𝒯.fine δ _ (hA (e.symm ⟨y, hy⟩).2)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => (hy h).elim
  refine ((𝒯.diagonal δ _ h₁).and (𝒯.diagonal δ _ h₂)).mono fun x ⟨c₁, c₂⟩ => ?_
  exact RelIso.ordinalType_congr
    { toFun := fun z => ⟨(e ⟨z.1, z.2.2⟩).1, c₁ z.1 z.2.1 z.2.2, (e ⟨z.1, z.2.2⟩).2⟩
      invFun := fun z => ⟨(e.symm ⟨z.1, z.2.2⟩).1, c₂ z.1 z.2.1 z.2.2, (e.symm ⟨z.1, z.2.2⟩).2⟩
      left_inv := fun z => by ext; simp
      right_inv := fun z => by ext; simp
      map_rel_iff' := e.map_rel_iff }

/-- Every cofinal subset of `s` has the order type of `s` (for `s = Iio b` with `b` a limit,
`typein b` is the initial ordinal of a regular cardinal). -/
def CofinalFull (s : Set (Points l)) : Prop :=
  ∀ C ⊆ s, (∀ y ∈ s, ∃ z ∈ C, y ≤ z) →
    Ordinal.type (α := ↥C) (· < ·) = Ordinal.type (α := ↥s) (· < ·)

/-- Regularity reflects to almost every sample: if `b` is regular, so is `ot (x ∩ b)`. -/
theorem cofinalFull_reflect {δ b : Points l} (hb : b ≤ δ) (h : CofinalFull (Iio b)) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), CofinalFull (x ∩ Iio b) := by
  classical
  by_contra hn
  have hn' := Ultrafilter.eventually_not.2 hn
  have hex (x : Set (Points l)) (hx : ¬ CofinalFull (x ∩ Iio b)) :
      ∃ C ⊆ x ∩ Iio b, (∀ y ∈ x ∩ Iio b, ∃ z ∈ C, y ≤ z) ∧
        Ordinal.type (α := ↥C) (· < ·) ≠ Ordinal.type (α := ↥(x ∩ Iio b)) (· < ·) := by
    simp only [CofinalFull, not_forall, exists_prop] at hx
    obtain ⟨C, hC, hc, hne⟩ := hx
    exact ⟨C, hC, hc, hne⟩
  let C (x : Set (Points l)) : Set (Points l) :=
    if hx : ¬ CofinalFull (x ∩ Iio b) then (hex x hx).choose else ∅
  have hspec : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      C x ⊆ x ∩ Iio b ∧ (∀ y ∈ x ∩ Iio b, ∃ z ∈ C x, y ≤ z) ∧
        Ordinal.type (α := ↥(C x)) (· < ·) ≠ Ordinal.type (α := ↥(x ∩ Iio b)) (· < ·) :=
    hn'.mono fun x hx => by
      have e : C x = (hex x hx).choose := by simp only [C, hx, not_false_eq_true, ↓reduceDIte]
      rw [e]
      exact (hex x hx).choose_spec
  obtain ⟨s, hsδ, hs⟩ := 𝒯.setRep (S := C) (hspec.mono fun x h => h.1.trans inter_subset_left)
  have hsb : s ⊆ Iio b := by
    intro y hy
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ := ((hspec.and hs).and (𝒯.fine δ y (hsδ hy))).exists
    have : y ∈ C x := hx₂ ▸ ⟨hx₃, hy⟩
    exact (hx₁.1 this).2
  have hscof : ∀ y ∈ Iio b, ∃ z ∈ s, y ≤ z := by
    intro y hy
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ :=
      ((hspec.and hs).and (𝒯.fine δ y (lt_of_lt_of_le hy hb))).exists
    obtain ⟨z, hz, hyz⟩ := hx₁.2.1 y ⟨hx₃, hy⟩
    rw [hx₂] at hz
    exact ⟨z, hz.2, hyz⟩
  obtain ⟨e⟩ := Ordinal.type_eq.1 (h s hsb hscof).symm
  have E := 𝒯.type_congr (Iio_subset_Iio hb) hsδ e
  obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ := ((hspec.and hs).and E).exists
  rw [hx₂] at hx₁
  exact hx₁.2.2 hx₃.symm

/-- Conversely, regularity at almost every sample gives regularity of `b`. -/
theorem cofinalFull_of_ae {δ b : Points l} (hb : b ≤ δ)
    (h : ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), CofinalFull (x ∩ Iio b)) :
    CofinalFull (Iio b) := by
  classical
  intro C hC hcof
  by_contra hne
  have hlt : Ordinal.type (α := ↥C) (· < ·) < Ordinal.typein (α := Points l) (· < ·) b := by
    rw [← type_Iio]
    exact lt_of_le_of_ne (type_mono hC) hne
  obtain ⟨c₀, hc₀⟩ := Ordinal.typein_surj (α := Points l) (· < ·)
    (hlt.trans (Ordinal.typein_lt_type _ b))
  have hc₀b : c₀ < b := by
    rw [← Ordinal.typein_lt_typein (α := Points l) (· < ·), hc₀]
    exact hlt
  obtain ⟨e⟩ := Ordinal.type_eq.1 (show Ordinal.type (α := ↥C) (· < ·) =
      Ordinal.type (α := ↥(Iio c₀)) (· < ·) by rw [type_Iio, hc₀])
  have E := 𝒯.type_congr (hC.trans (Iio_subset_Iio hb)) (Iio_subset_Iio (hc₀b.le.trans hb)) e
  let g (y : Points l) : Points l := if hy : y < b then (hcof y hy).choose else y
  have hg (y : Points l) (hy : y < b) : g y ∈ C ∧ y ≤ g y := by
    simp only [g, hy, ↓reduceDIte]
    exact (hcof y hy).choose_spec
  have hclose : ∀ y < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), y < b → g y ∈ x := by
    intro y _
    by_cases hy : y < b
    · exact (𝒯.fine δ _ (lt_of_lt_of_le (hC (hg y hy).1) hb)).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => (hy h).elim
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, hx₄⟩ := (((h.and E).and
    (𝒯.ordRep_lt (lt_of_lt_of_le hc₀b hb) hc₀b)).and (𝒯.diagonal δ _ hclose)).exists
  have hfull := hx₁ (x ∩ C) (inter_subset_inter_right x hC) (by
    intro y ⟨hyx, hyb⟩
    exact ⟨g y, ⟨hx₄ y hyx hyb, (hg y hyb).1⟩, (hg y hyb).2⟩)
  rw [hfull] at hx₂
  exact (ne_of_lt hx₃) hx₂.symm

end Tower

end ForcingToolkit.BV
