/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Huge cardinals in measure form (toolkit piece G3, part 1)

`κ` is huge with target `λ` when there is a `κ`-complete, fine, normal ultrafilter
concentrating on subsets of `λ` of order type `κ` (Kanamori, *The Higher Infinite*,
Thm 24.8; the embedding `j : V → M` with `crit j = κ`, `j κ = λ`, `M^λ ⊆ M` is its
ultrapower). This is Erdős #739 paper v2 (Javilop/erdos-739-chromatic-interpolation@fc32105)
hypothesis, §1 and §6, written with the samples of SerafimBatzoglou/supercompact-galvin@e1705c5
(`Galvin.Huge.Sample`: a fine, diagonally closed family of subsets indexed by an
ultrafilter), so that BZ's lemmas apply unchanged.

* `Huge κ λ`, `Huge.ofMeasure` (the literal measure on `P(λ)`).
* `Huge.scBelow`: `κ` is `<λ`-supercompact in BZ's local sense; `Huge.kappa_inacc`,
  `Huge.lambda_inacc`: both are inaccessible.
* `Galvin.Huge.TwoHuge.toHuge`: BZ's two-huge hypothesis `TwoHuge α β γ` gives
  `Huge α β` (project the measure to the initial segment `β`).

## Search record (25 Dec 2026, before writing)
* BZ `Galvin/TwoHuge.lean`: `TwoHuge` (set-sized 2-huge measure), `Sample`, `Target`,
  `Target.scBelow`, `Target.inaccessible`, `TwoHuge.mid`, `alpha_inacc`: reused. BZ has no
  1-huge structure.
* `gh search code --language lean`: "huge cardinal" 2 (Formal Conjectures Erdős 919
  statement), "IsHuge" 7 (noise), "almost huge" 0. Rogerhu12/laver-reflection
  `LTF/HUGE/Measure.lean` has an n-huge object sentence but no licence: cited, not used.
* PaperLib v4.36.0 `Cardinal/LargeCardinalHierarchy.lean`: measurable, Mahlo, weakly
  compact; no huge. `IteratedProperForcing/SupercompactUltrapower.lean`: supercompact
  embeddings from fine normal measures on `P_κ(λ)`, a different representation.
-/
module

public import Galvin.TwoHuge

@[expose] public section
noncomputable section

open Cardinal Set Filter

universe u

namespace ForcingToolkit.BV

open Propagation WeakBounds.Forcing Galvin.Huge

/-- `κ` is huge with target `l`: a `κ`-complete ultrafilter on an index type with a fine,
diagonally closed sample of subsets of `l` that have order type `κ` almost everywhere. -/
structure Huge (κ l : Cardinal.{u}) where
  uncountable : ℵ₀ < κ
  lt : κ < l
  Index : Type u
  measure : Ultrafilter Index
  complete : CompleteAt κ measure
  sample : Sample measure (Points l)
  target : sample.Target κ

namespace Huge

variable {κ l : Cardinal.{u}}

/-- The literal formulation: a `κ`-complete, fine, normal ultrafilter on `P(l)`
concentrating on sets of order type `κ`. -/
def ofMeasure (hκ : ℵ₀ < κ) (hlt : κ < l) (U : Ultrafilter (Set (Points l)))
    (hc : CompleteAt κ U) (hf : Fine U id)
    (hd : ∀ p : Points l → Set (Points l) → Prop,
      (∀ x, ∀ᶠ i in (U : Filter (Set (Points l))), p x i) →
      ∀ᶠ i in (U : Filter (Set (Points l))), ∀ x ∈ i, p x i)
    (ht : ∀ᶠ i in (U : Filter (Set (Points l))),
      Ordinal.type (α := ↥(i : Set (Points l))) LT.lt = κ.ord) : Huge κ l :=
  ⟨hκ, hlt, _, U, hc, ⟨id, hf, hd⟩, ht⟩

variable (H : Huge κ l)
include H

/-- `κ` is `<l`-supercompact in BZ's local sense. -/
theorem scBelow : SCBelow κ l :=
  H.target.scBelow H.uncountable H.complete

theorem kappa_inacc : κ.IsInaccessible :=
  local_inaccessible H.uncountable (mk_ord_toType _).ge
    (H.scBelow.2 (Points κ) ((mk_ord_toType _).trans_lt H.lt))

theorem lambda_inacc : l.IsInaccessible :=
  H.target.inaccessible H.kappa_inacc H.lt

end Huge

/-- A two-huge cardinal is huge: BZ's `TwoHuge α β γ` restricted to the initial segment
`β` is a huge measure for `α` with target `β`. -/
def _root_.Galvin.Huge.TwoHuge.toHuge {α β γ : Cardinal.{u}} (H : TwoHuge α β γ) :
    Huge α β :=
  ⟨H.uncountable, H.first, _, H.measure, H.complete, H.mid, H.mid_target⟩

end ForcingToolkit.BV
