/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Abstract systems of measure sequences (for Radin forcing)

Radin forcing `R_u` is built from a measure sequence `u`: `u(0) = κ` and, for `0 < α < lh u`,
`u(α) = {A ⊆ V_κ : u ↾ α ∈ j(A)}` for an elementary embedding `j` with critical point `κ`
(Radin 1982; Mitchell 1982; Cummings, TAMS 329 (1992) §3; Gitik, *Prikry-type forcings*,
Handbook of Set Theory, §5; Eskew, JML 2020, §6 and Lemma 6.1). Lean cannot build such an
embedding in its own universe, so this module records, as the fields of a structure, exactly the
consequences of that definition which the combinatorics of `R_u` uses. A concrete system is
obtained from an embedding (or from the large-cardinal hypotheses of `E739/LargeCardinal`) by
verifying the fields; the combinatorics never looks at `j`.

A *point* `w : Pt` is a measure sequence below the top. It has a critical ordinal `crit w`
(`= w(0)`) and a set `meas w` of ultrafilters (the measures `w(α)`, `0 < α < lh w`), each
concentrating on the points strictly below `w`. A point with no measures is *trivial*
(`lh w = 1`). A set is *`w`-measure-one* (`A ∈ F w`) if it lies in every measure of `w`, and
*`w`-large* if it lies in some measure of `w`.

## The fields, and where they come from

* `conc`: each `w(α)` concentrates on points `x` with `α' < crit x < crit w` for every
  `α' < crit w` (uniformity; `u ↾ α` has critical point `κ`).
* `complete`: each `w(α)` is `crit w`-complete (`crit j = κ`).
* `normal`: closure under diagonal intersections `{x | ∀ ξ < crit x, x ∈ A ξ}` (normality of the
  projected measure on `κ`; Gitik §5, Lemma 5.3).
* `reflect`: if `A` is `w`-measure-one then so is `{x | A ∩ below x ∈ F x}` (from
  `j(A) ∩ V_κ = A ∈ F (u ↾ α)`; Gitik §5, used in the definition of `R_u`).
* `coherent`: for two different measures `U ≠ U'` of `w` and `X ∈ U`, `X' ∈ U'`, either
  `{x | X ∩ below x is x-large} ∈ U'` or the symmetric statement holds (the measures are
  linearly ordered by `u(β) ↦ u(α)` for `β < α`, and `X ∈ u(β) = (u ↾ α)(β)`).
* `small`, `infinite`: `crit w` is a strong-limit uncountable cardinal relative to the points
  below it (inaccessibility of `κ`).

## Search record (25 Dec 2026)

Searched before writing: Mathlib `fc4f59e` (`Order/Filter/CardinalInter` gives
`CardinalInterFilter`, used here; no measure sequences, no normal measures on general types),
PaperLib `73c76b4` (`SetTheory/Cardinal/*`, `SetTheory/Ultrafilter/*`, `SetTheory/LargeCardinal/*`:
measurable cardinals and normal measures on cardinals, no measure sequences), xccElephant
`4839a99` (`Erdos623/Prikry/NormalMeasure.lean`: normal ultrafilters on `κ` inside a model `M`),
supercompact-galvin `e1705c5` (`Galvin/TwoHuge.lean`: fine normal measures on `P(γ)`), YesMetaZFC
`fdf328e` (`NormalUltrapower*`, `DiagonalMeasure`: normal measures on cardinals). GitHub code search
(language Lean): "Radin" 100 hits (all radians), "measure sequence" 17 hits (all probability),
"Magidor forcing" 0. No measure sequences anywhere, so this module is new.
-/

@[expose] public section

namespace ForcingToolkit.Radin

universe u

open Cardinal

/-- An abstract system of measure sequences: points with critical ordinals and families of
measures, satisfying the consequences of Radin's definition that the forcing uses. -/
structure MeasureSystem where
  /-- The points: measure sequences (below and including the top one). -/
  Pt : Type u
  /-- The critical ordinal `w(0)` of a point. -/
  crit : Pt → Ordinal.{u}
  /-- The measures `w(α)`, `0 < α < lh w`, of a point. -/
  meas : Pt → Set (Ultrafilter Pt)
  /-- Measures concentrate strictly below, and above every smaller ordinal. -/
  conc : ∀ w, ∀ U ∈ meas w, ∀ α < crit w, {x | α < crit x ∧ crit x < crit w} ∈ U
  /-- Measures of `w` are `crit w`-complete. -/
  complete : ∀ w, ∀ U ∈ meas w, CardinalInterFilter (U : Filter Pt) (crit w).card
  /-- Normality: closure under diagonal intersections indexed by ordinals. -/
  normal : ∀ w, ∀ U ∈ meas w, ∀ A : Ordinal.{u} → Set Pt, (∀ ξ < crit w, A ξ ∈ U) →
    {x | ∀ ξ < crit x, x ∈ A ξ} ∈ U
  /-- Reflection of measure-one sets to the points below. -/
  reflect : ∀ w, ∀ A : Set Pt, (∀ U ∈ meas w, A ∈ U) → ∀ U ∈ meas w,
    {x | ∀ V ∈ meas x, A ∩ {y | crit y < crit x} ∈ V} ∈ U
  /-- Coherence: two different measures of `w` are comparable through reflection of large sets. -/
  coherent : ∀ w, ∀ U ∈ meas w, ∀ U' ∈ meas w, U ≠ U' → ∀ X ∈ U, ∀ X' ∈ U',
    {x | ∃ V ∈ meas x, X ∩ {y | crit y < crit x} ∈ V} ∈ U' ∨
      {x | ∃ V ∈ meas x, X' ∩ {y | crit y < crit x} ∈ V} ∈ U
  /-- Strong limit: few points lie below any ordinal below a nontrivial point. -/
  small : ∀ w, (meas w).Nonempty → ∀ α < crit w, (2 : Cardinal) ^ #{x // crit x ≤ α} < (crit w).card
  /-- Nontrivial points have uncountable critical cardinal. -/
  infinite : ∀ w, (meas w).Nonempty → ℵ₀ < (crit w).card

namespace MeasureSystem

variable (S : MeasureSystem.{u})

/-- The points strictly below `x`. -/
def below (x : S.Pt) : Set S.Pt := {y | S.crit y < S.crit x}

/-- `A` is `w`-measure-one: it lies in every measure of `w`. -/
def F (w : S.Pt) : Set (Set S.Pt) := {A | ∀ U ∈ S.meas w, A ∈ U}

/-- `A` is `w`-large: it lies in some measure of `w`. -/
def Large (w : S.Pt) (A : Set S.Pt) : Prop := ∃ U ∈ S.meas w, A ∈ U

/-- A legal set for the entry of `w` in a condition: `w`-measure-one, and empty if `w` is
trivial (no points can be added below a trivial point). -/
def Legal (w : S.Pt) (B : Set S.Pt) : Prop := B ∈ S.F w ∧ (B.Nonempty → (S.meas w).Nonempty)

variable {S}

theorem mem_F {w : S.Pt} {A : Set S.Pt} : A ∈ S.F w ↔ ∀ U ∈ S.meas w, A ∈ U := Iff.rfl

theorem univ_mem_F (w : S.Pt) : Set.univ ∈ S.F w := fun _ _ => Filter.univ_mem

theorem F_mono {w : S.Pt} {A B : Set S.Pt} (hA : A ∈ S.F w) (hAB : A ⊆ B) : B ∈ S.F w :=
  fun U hU => Filter.mem_of_superset (hA U hU) hAB

theorem F_inter {w : S.Pt} {A B : Set S.Pt} (hA : A ∈ S.F w) (hB : B ∈ S.F w) :
    A ∩ B ∈ S.F w := fun U hU => Filter.inter_mem (hA U hU) (hB U hU)

/-- Measure-one sets are closed under intersections of fewer than `crit w` sets. -/
theorem F_iInter {w : S.Pt} {ι : Type u} (hι : #ι < (S.crit w).card) {A : ι → Set S.Pt}
    (hA : ∀ i, A i ∈ S.F w) : (⋂ i, A i) ∈ S.F w := fun U hU => by
  have := S.complete w U hU
  exact (Filter.cardinal_iInter_mem hι).mpr fun i => hA i U hU

/-- Measure-one sets are closed under intersections indexed by an ordinal interval `Iio γ`
with `γ.card < crit w` (the shape of PaperLib's `Forcing.IsClosedBelow`). -/
theorem F_iInter_Iio {w : S.Pt} {γ : Ordinal.{u}} (hγ : γ.card < (S.crit w).card)
    {A : Set.Iio γ → Set S.Pt} (hA : ∀ i, A i ∈ S.F w) : (⋂ i, A i) ∈ S.F w := by
  intro U hU
  have := S.complete w U hU
  have hle : #(Set.range A) ≤ γ.card := by
    have h1 := Cardinal.mk_range_le_lift (f := A)
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at h1
    exact Cardinal.lift_le.mp h1
  rw [← Set.sInter_range]
  exact CardinalInterFilter.cardinal_sInter_mem _ (hle.trans_lt hγ)
    (by rintro _ ⟨i, rfl⟩; exact hA i U hU)

/-- Measure-one sets are closed under finite intersections. -/
theorem F_biInter_finset {w : S.Pt} {ι : Type*} (s : Finset ι) {A : ι → Set S.Pt}
    (hA : ∀ i ∈ s, A i ∈ S.F w) : (⋂ i ∈ s, A i) ∈ S.F w := fun U hU =>
  (Filter.biInter_finset_mem s).mpr fun i hi => hA i hi U hU

/-- Every measure-one set of a trivial point is measure-one (vacuously). -/
theorem mem_F_of_meas_eq_empty {w : S.Pt} (hw : S.meas w = ∅) (A : Set S.Pt) : A ∈ S.F w := by
  intro U hU; rw [hw] at hU; exact absurd hU (Set.notMem_empty U)

/-- Uniformity: the points strictly between `α` and `w` form a measure-one set. -/
theorem between_mem_F {w : S.Pt} {α : Ordinal.{u}} (hα : α < S.crit w) :
    {x | α < S.crit x ∧ S.crit x < S.crit w} ∈ S.F w := fun U hU => S.conc w U hU α hα

/-- Every measure-one set of a nontrivial point is nonempty. -/
theorem nonempty_of_mem_F {w : S.Pt} (hw : (S.meas w).Nonempty) {A : Set S.Pt}
    (hA : A ∈ S.F w) : A.Nonempty := by
  obtain ⟨U, hU⟩ := hw
  exact Ultrafilter.nonempty_of_mem (hA U hU)

theorem Large.of_F {w : S.Pt} (hw : (S.meas w).Nonempty) {A : Set S.Pt} (hA : A ∈ S.F w) :
    S.Large w A := by
  obtain ⟨U, hU⟩ := hw
  exact ⟨U, hU, hA U hU⟩

/-- A large set meets every measure-one set. -/
theorem Large.inter_nonempty {w : S.Pt} {A B : Set S.Pt} (hA : S.Large w A) (hB : B ∈ S.F w) :
    (A ∩ B).Nonempty := by
  obtain ⟨U, hU, hAU⟩ := hA
  exact Ultrafilter.nonempty_of_mem (Filter.inter_mem hAU (hB U hU))

/-- If `A` is not `w`-large then its complement is `w`-measure-one. -/
theorem compl_mem_F_of_not_large {w : S.Pt} {A : Set S.Pt} (hA : ¬ S.Large w A) :
    Aᶜ ∈ S.F w := fun U hU =>
  Ultrafilter.compl_mem_iff_notMem.mpr fun h => hA ⟨U, hU, h⟩

/-- Legal sets are closed under binary intersection. -/
theorem Legal.inter {w : S.Pt} {A B : Set S.Pt} (hA : S.Legal w A) (hB : S.Legal w B) :
    S.Legal w (A ∩ B) :=
  ⟨F_inter hA.1 hB.1, fun h => hA.2 (h.mono Set.inter_subset_left)⟩

theorem Legal.inter_F {w : S.Pt} {A B : Set S.Pt} (hA : S.Legal w A) (hB : B ∈ S.F w) :
    S.Legal w (A ∩ B) :=
  ⟨F_inter hA.1 hB, fun h => hA.2 (h.mono Set.inter_subset_left)⟩

theorem legal_empty_of_meas_eq_empty {w : S.Pt} (hw : S.meas w = ∅) : S.Legal w ∅ :=
  ⟨mem_F_of_meas_eq_empty hw _, fun h => absurd h Set.not_nonempty_empty⟩

/-- A legal set of a trivial point is empty. -/
theorem Legal.eq_empty_of_meas_eq_empty {w : S.Pt} {B : Set S.Pt} (hB : S.Legal w B)
    (hw : S.meas w = ∅) : B = ∅ := by
  by_contra h
  obtain ⟨U, hU⟩ := hB.2 (Set.nonempty_iff_ne_empty.mpr h)
  rw [hw] at hU; exact absurd hU (Set.notMem_empty U)

/-- Intersections of fewer than `crit w` legal sets (at least one) are legal. -/
theorem legal_iInter {w : S.Pt} {ι : Type u} [Nonempty ι] (hι : #ι < (S.crit w).card)
    {A : ι → Set S.Pt} (hA : ∀ i, S.Legal w (A i)) : S.Legal w (⋂ i, A i) := by
  refine ⟨F_iInter hι fun i => (hA i).1, fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hA i).2 (h.mono (Set.iInter_subset _ i))

/-- A legal set of a nontrivial point stays legal after removing an initial segment. -/
theorem Legal.inter_above {w : S.Pt} {B : Set S.Pt} (hB : S.Legal w B) {α : Ordinal.{u}}
    (hα : α < S.crit w) : S.Legal w (B ∩ {x | α < S.crit x}) :=
  hB.inter_F (F_mono (between_mem_F hα) fun _ hx => hx.1)

end MeasureSystem

end ForcingToolkit.Radin
