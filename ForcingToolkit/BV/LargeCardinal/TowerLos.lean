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

## Search record (25 Dec 2026, before writing)
* BZ (SerafimBatzoglou/supercompact-galvin@e1705c5) `Sample.diag`, `restrict`, `Target`:
  diagonal intersections for one sample family; no representation lemmas.
* Mathlib fc4f59e: `Ordinal.enum`, `Ordinal.typein_enum` (used); no ultrapowers by
  normal measures.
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

end Tower

end ForcingToolkit.BV
