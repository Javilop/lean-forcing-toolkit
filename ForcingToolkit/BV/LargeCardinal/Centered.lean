/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Centered forcings and centered ideals (toolkit piece G5, part 1)

Definitions on top of the Boolean-valued forcing of
SerafimBatzoglou/supercompact-galvin@e1705c5 (`WeakBounds.Forcing.Frame`, `Truth`,
`SubName`, `Compatible`, `Anti`, `ChainBound`):

* `Centered R s`: every nonempty finite subset of `s` has a common extension.
* `CenteredBy R μ`: the conditions are covered by at most `μ` centered sets.
* `CenteredBy.chainBound`: a `μ`-centered forcing has antichains of size `≤ μ`.
* `CenteredIdealOn κ X`: a witness of the property `C(κ)` of Erdős #739, paper v2 §3
  (Javilop/erdos-739-chromatic-interpolation@fc32105), on a ground type `X`.
  For `X = Points κ` its fields are those of `Galvin.CenteredIdeal κ` in Layer 1
  (`formal/Centered.lean`), with labels in `Points κ`.

## Search record (25 Dec 2026, before writing)
* `gh search code`: "centered repo:SerafimBatzoglou/supercompact-galvin" 0;
  "centered repo:xccElephant/zfc-forcing-lean" 0; "sigma-centered language:Lean" 0;
  "Tsukuura language:Lean" 0; "centered ideal" 1 (signal processing, irrelevant);
  "IsCentered language:Lean" 30: the only forcing hit is TauCetiProject/TauCeti
  `TauCeti/SetTheory/Forcing/ChainCondition.lean` (`Set.IsCentered`, `IsSigmaCentered`
  for Mathlib preorders), which is on Lean v4.38.0-rc2 and absent from the v4.36.0 tag
  `d91980b` that PaperLib pins, so it cannot be imported here. Our `Centered` has the
  same shape (nonempty finite subsets), stated for BZ's `Frame`.
* PaperLib v4.36.0 `SetTheory/Forcing/ChainCondition.lean`, `ChainConditionPreservation.lean`:
  chain conditions for PaperLib's own posets; no centered families on BZ frames.
* BZ: `WeakBounds.Forcing.maximal_anti`, `ChainBound`, `chain_preserves` are reused below
  and in `Preserve.lean`.
* Mathlib fc4f59e: no forcing notions.
-/
module

public import WeakBounds.Antichains

@[expose] public section
noncomputable section

open Cardinal Set

universe u

namespace ForcingToolkit.BV

open WeakBounds.Forcing Propagation

variable {P X : Type u} {R : Frame P}

/-- A set of conditions is centered when every nonempty finite subset has a common
extension (stronger conditions are smaller). -/
def Centered (R : Frame P) (s : Set P) : Prop :=
  ∀ t : Finset P, t.Nonempty → (↑t : Set P) ⊆ s → ∃ z, ∀ q ∈ t, R.le z q

/-- `R` is `μ`-centered: covered by at most `μ` centered sets. -/
def CenteredBy (R : Frame P) (μ : Cardinal.{u}) : Prop :=
  ∃ (C : Type u) (F : C → Set P), #C ≤ μ ∧ (∀ p, ∃ c, p ∈ F c) ∧ ∀ c, Centered R (F c)

lemma Centered.compatible {s : Set P} (h : Centered R s) {p q : P} (hp : p ∈ s)
    (hq : q ∈ s) : Compatible R p q := by
  classical
  obtain ⟨z, hz⟩ := h {p, q} (Finset.insert_nonempty _ _) (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption)
  exact ⟨z, hz p (by simp), hz q (by simp)⟩

/-- A `μ`-centered forcing has no antichain of size larger than `μ`. -/
theorem CenteredBy.chainBound {μ : Cardinal.{u}} (h : CenteredBy R μ) : ChainBound R μ := by
  obtain ⟨C, F, hC, hcov, hcen⟩ := h
  intro s hs
  choose c hc using hcov
  have inj : InjOn c s := by
    intro p hp q hq e
    exact hs p hp q hq ((hcen (c p)).compatible (hc p) (e ▸ hc q))
  calc #s = #(c '' s) := (mk_image_eq_of_injOn _ _ inj).symm
    _ ≤ #C := mk_set_le _
    _ ≤ μ := hC

/-- A `μ`-centered forcing keeps every cardinal above `μ` (BZ's `chain_preserves`). -/
theorem CenteredBy.preserves {μ b : Cardinal.{u}} (h : CenteredBy R μ) (hμ : ℵ₀ ≤ μ)
    (hb : μ < b) : Preserves R b :=
  chain_preserves h.chainBound hμ hb

/-- A witness of `C(κ)` (paper §3) on a ground type `X`: a proper, uniform,
`κ`-complete ideal `null` with labels in `Points κ` such that every nonempty finite
family of positive sets with one label has positive intersection. -/
structure CenteredIdealOn (κ : Cardinal.{u}) (X : Type u) where
  null : Set (Set X)
  proper : Set.univ ∉ null
  down : ∀ s t, s ⊆ t → t ∈ null → s ∈ null
  small : ∀ s : Set X, #s < κ → s ∈ null
  complete : ∀ (J : Type u) (f : J → Set X), #J < κ → (∀ j, f j ∈ null) → (⋃ j, f j) ∈ null
  label : Set X → Points κ
  centered : ∀ F : Finset (Set X), F.Nonempty → (∀ s ∈ F, s ∉ null) →
    (∀ s ∈ F, ∀ t ∈ F, label s = label t) → (⋂ s ∈ F, s) ∉ null

namespace CenteredIdealOn

variable {κ : Cardinal.{u}} (I : CenteredIdealOn κ X)

lemma empty_mem (hκ : 0 < κ) : (∅ : Set X) ∈ I.null :=
  I.small ∅ (by simpa using hκ)

lemma not_mem_of_superset {s t : Set X} (h : s ⊆ t) (hs : s ∉ I.null) : t ∉ I.null :=
  fun ht => hs (I.down s t h ht)

/-- The literal form of Layer 1's `Galvin.CenteredIdeal κ` (formal/Centered.lean), on
`Points κ = Idx κ`. -/
theorem exists_layer1 (I : CenteredIdealOn κ (Points κ)) :
    ∃ (N : Set (Set (Points κ))) (lab : Set (Points κ) → Points κ),
      Set.univ ∉ N ∧
      (∀ s t, s ⊆ t → t ∈ N → s ∈ N) ∧
      (∀ s : Set (Points κ), #s < κ → s ∈ N) ∧
      (∀ (J : Type u) (f : J → Set (Points κ)), #J < κ → (∀ j, f j ∈ N) → (⋃ j, f j) ∈ N) ∧
      (∀ F : Finset (Set (Points κ)), F.Nonempty → (∀ s ∈ F, s ∉ N) →
        (∀ s ∈ F, ∀ t ∈ F, lab s = lab t) → (⋂ s ∈ F, s) ∉ N) :=
  ⟨I.null, I.label, I.proper, I.down, I.small, I.complete, I.centered⟩

end CenteredIdealOn

end ForcingToolkit.BV
