/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Almost-huge towers in measure form (toolkit piece G3, part 2)

`κ` is almost huge with target `l` when there is an elementary `j : V → M` with
`crit j = κ`, `j κ = l` and `M^{<l} ⊆ M`. In ZFC this is equivalent to a coherent tower of
normal measures (Kanamori, *The Higher Infinite*, Thm 24.11; Eskew, *Dense ideals and
cardinal arithmetic*, Lemma 2.7, "E" in Erdős #739 paper v2,
Javilop/erdos-739-chromatic-interpolation@fc32105, §5):

* for each `γ < l` a `κ`-complete, fine, normal ultrafilter `U_γ` on subsets of `γ` of order
  type `< κ` (a `γ`-supercompactness measure, `x` standing for `j '' γ`);
* coherence: `U_γ` is the image of `U_δ` under `x ↦ x ∩ γ` for `γ ≤ δ`;
* `j κ ≤ l`: for `f : P(γ) → κ` some `δ < l` has `f (x ∩ γ) < ot x` for `U_δ`-almost all `x`
  (the ordinal `[f]` of stage `γ` lies below `δ = [ot]` at stage `δ`).

We state towers with BZ's (SerafimBatzoglou/supercompact-galvin@e1705c5) completeness
`CompleteAt` and the order-type convention of `Galvin.Huge.TwoHuge`.

* `Tower κ l`, `AlmostHuge κ l`.
* `Huge.tower`: a huge cardinal is almost huge with the same target, by projecting the
  huge measure along `x ↦ x ∩ γ`. The bound `j κ ≤ l` uses normality: a choice function
  `x ↦ δ_x ∈ x` is constant almost everywhere.
* `Huge.crit`, `Huge.normal`: the point `κ` of `Points l` and the derived normal measure on
  `κ` (image of `x ↦ ot (x ∩ κ)`), the measure in which paper §6 reflects towers;
  `Huge.ReflectsTowers` states that reflection (an obligation, not yet a theorem).

## Search record (25 Dec 2026, before writing)
* BZ: `TwoHuge`, `Sample`, `Sample.restrict` (projection to an initial segment, reused in
  spirit: our `x ∩ Iio γ` is `restrict` along `Iio γ ↪ Points l`); no towers.
* `gh search code --language lean`: "almost huge" 0, "AlmostHuge" 0, "huge tower" 0,
  "normal measure" 31 (PaperLib supercompact measures on `P_κ λ`; Formal Conjectures
  statements). PaperLib v4.36.0 `IteratedProperForcing/SupercompactUltrapower.lean`: one
  normal measure on `P_κ λ`, no coherent sequences.
* Mathlib fc4f59e: `Ordinal.typein`, `Ordinal.type_subrel`, `RelIso.ordinal_type_eq`,
  `Cardinal.isSuccLimit_ord`, `Ordinal.ToType.mk` (used).
-/
module

public import ForcingToolkit.BV.LargeCardinal.Huge

@[expose] public section
noncomputable section

open Cardinal Set Filter Order

universe u

namespace ForcingToolkit.BV

open Propagation WeakBounds.Forcing Galvin.Huge

section OrderType

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

/-- The order type of `s ∩ Iio y` is the position of `y` in `s`. -/
theorem type_inter_Iio {s : Set X} {y : X} (hy : y ∈ s) :
    Ordinal.type (α := ↥(s ∩ Iio y)) (· < ·) = Ordinal.typein (α := ↥s) (· < ·) ⟨y, hy⟩ := by
  refine Eq.trans ?_ (Ordinal.type_subrel _ _)
  exact RelIso.ordinalType_congr
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- Order types of subsets are monotone. -/
theorem type_mono {s t : Set X} (h : s ⊆ t) :
    Ordinal.type (α := ↥s) (· < ·) ≤ Ordinal.type (α := ↥t) (· < ·) :=
  RelEmbedding.ordinal_type_le ⟨⟨inclusion h, inclusion_injective h⟩, Iff.rfl⟩

end OrderType

/-- An almost-huge tower over `κ` of length `l`, in measure form (Kanamori 24.11, E 2.7). -/
structure Tower (κ l : Cardinal.{u}) where
  uncountable : ℵ₀ < κ
  lt : κ < l
  measure : Points l → Ultrafilter (Set (Points l))
  complete : ∀ γ, CompleteAt κ (measure γ)
  below : ∀ γ, ∀ᶠ x in (measure γ : Filter (Set (Points l))), x ⊆ Iio γ
  fine : ∀ γ, ∀ y < γ, ∀ᶠ x in (measure γ : Filter (Set (Points l))), y ∈ x
  diagonal : ∀ γ (p : Points l → Set (Points l) → Prop),
    (∀ y < γ, ∀ᶠ x in (measure γ : Filter (Set (Points l))), p y x) →
    ∀ᶠ x in (measure γ : Filter (Set (Points l))), ∀ y ∈ x, p y x
  small : ∀ γ, ∀ᶠ x in (measure γ : Filter (Set (Points l))),
    Ordinal.type (α := ↥(x : Set (Points l))) (· < ·) < κ.ord
  coherent : ∀ γ δ, γ ≤ δ → measure γ = (measure δ).map (· ∩ Iio γ)
  bounded : ∀ γ (f : Set (Points l) → Points κ), ∃ δ, γ ≤ δ ∧
    ∀ᶠ x in (measure δ : Filter (Set (Points l))),
      (Ordinal.ToType.mk.symm (f (x ∩ Iio γ))).1 < Ordinal.type (α := ↥(x : Set (Points l))) (· < ·)

/-- `κ` is almost huge with target `l`. -/
def AlmostHuge (κ l : Cardinal.{u}) : Prop := Nonempty (Tower κ l)

namespace Huge

variable {κ l : Cardinal.{u}} (H : Huge κ l)

/-- Stage `γ` of the tower of a huge measure: `x ↦ x ∩ γ`. -/
def stage (γ : Points l) : Ultrafilter (Set (Points l)) :=
  H.measure.map fun i => H.sample.part i ∩ Iio γ

theorem eventually_stage {γ : Points l} {p : Set (Points l) → Prop} :
    (∀ᶠ x in (H.stage γ : Filter (Set (Points l))), p x) ↔
      ∀ᶠ i in (H.measure : Filter H.Index), p (H.sample.part i ∩ Iio γ) :=
  Iff.rfl

theorem stage_diagonal (γ : Points l) (p : Points l → Set (Points l) → Prop)
    (h : ∀ y < γ, ∀ᶠ x in (H.stage γ : Filter (Set (Points l))), p y x) :
    ∀ᶠ x in (H.stage γ : Filter (Set (Points l))), ∀ y ∈ x, p y x := by
  have hq (y : Points l) : ∀ᶠ i in (H.measure : Filter H.Index),
      y < γ → p y (H.sample.part i ∩ Iio γ) := by
    by_cases hy : y < γ
    · exact (h y hy).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ h' => (hy h').elim
  exact (H.sample.diag _ hq).mono fun i hi y hy => hi y hy.1 hy.2

theorem stage_small (γ : Points l) :
    ∀ᶠ x in (H.stage γ : Filter (Set (Points l))), Ordinal.type (α := ↥(x : Set (Points l))) (· < ·) < κ.ord :=
  ((H.sample.fine γ).and H.target).mono fun i ⟨hγ, ht⟩ => by
    change Ordinal.type (α := ↥(H.sample.part i ∩ Iio γ)) (· < ·) < κ.ord
    rw [type_inter_Iio hγ, ← ht]
    exact Ordinal.typein_lt_type _ _

theorem stage_coherent {γ δ : Points l} (h : γ ≤ δ) :
    H.stage γ = (H.stage δ).map (· ∩ Iio γ) := by
  rw [stage, stage, Ultrafilter.map_map]
  congr 1
  funext i
  ext z
  simp only [Function.comp_apply, mem_inter_iff, mem_Iio]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂.trans_le h⟩, h₂⟩, fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩⟩

theorem stage_bounded (γ : Points l) (f : Set (Points l) → Points κ) :
    ∃ δ, γ ≤ δ ∧ ∀ᶠ x in (H.stage δ : Filter (Set (Points l))),
      (Ordinal.ToType.mk.symm (f (x ∩ Iio γ))).1 < Ordinal.type (α := ↥(x : Set (Points l))) (· < ·) := by
  by_contra! hn
  set φ : H.Index → Ordinal.{u} := fun i =>
    (Ordinal.ToType.mk.symm (f (H.sample.part i ∩ Iio γ))).1 with hφ
  have hcut {i : H.Index} {δ : Points l} (h : γ ≤ δ) :
      H.sample.part i ∩ Iio δ ∩ Iio γ = H.sample.part i ∩ Iio γ := by
    ext z
    simp only [mem_inter_iff, mem_Iio]
    exact ⟨fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂.trans_le h⟩, h₂⟩⟩
  have hp (δ : Points l) : ∀ᶠ i in (H.measure : Filter H.Index),
      Ordinal.type (α := ↥(H.sample.part i ∩ Iio (max γ δ))) (· < ·) ≤ φ i := by
    refine (H.eventually_stage.1 (hn (max γ δ) (le_max_left _ _))).mono fun i hi => ?_
    rwa [hcut (le_max_left _ _)] at hi
  obtain ⟨i, hi, ht⟩ := ((H.sample.diag _ hp).and H.target).exists
  have hlt : succ (φ i) < Ordinal.type (α := ↥(H.sample.part i)) (· < ·) := by
    rw [ht]
    exact (isSuccLimit_ord H.uncountable.le).succ_lt (Ordinal.ToType.mk.symm _).2
  obtain ⟨z, hz⟩ := Ordinal.typein_surj _ hlt
  have h₁ := hi z.1 z.2
  have h₂ := type_mono (X := Points l)
    (inter_subset_inter_right (H.sample.part i) (Iio_subset_Iio (le_max_right γ z.1)))
  rw [type_inter_Iio z.2, Subtype.coe_eta, hz] at h₂
  exact (lt_succ (φ i)).not_ge (h₂.trans h₁)

/-- A huge cardinal is almost huge with the same target. -/
def tower : Tower κ l where
  uncountable := H.uncountable
  lt := H.lt
  measure := H.stage
  complete _ := H.complete.push _
  below _ := H.eventually_stage.2 (Eventually.of_forall fun _ => inter_subset_right)
  fine _ y hy := (H.sample.fine y).mono fun _ h => ⟨h, hy⟩
  diagonal := H.stage_diagonal
  small := H.stage_small
  coherent _ _ := H.stage_coherent
  bounded := H.stage_bounded

include H in
theorem almostHuge : AlmostHuge κ l := ⟨H.tower⟩

/-- The point `κ` of `Points l`. -/
def crit : Points l := Ordinal.ToType.mk ⟨κ.ord, ord_lt_ord.2 H.lt⟩

/-- The normal measure on `κ` derived from the huge measure: the image of `x ↦ ot (x ∩ κ)`
(`κ ∈ j(A)` iff almost every `x` has `ot (x ∩ κ) ∈ A`). -/
def normal : Ultrafilter Ordinal.{u} :=
  H.measure.map fun i => Ordinal.type (α := ↥(H.sample.part i ∩ Iio H.crit)) (· < ·)

theorem normal_lt : ∀ᶠ o in (H.normal : Filter Ordinal.{u}), o < κ.ord :=
  H.stage_small H.crit

/-- Reflection of almost hugeness below a huge cardinal (paper §6, Eskew p. 17): a set in
the derived normal measure all of whose pairs `a < b` have `a` almost huge with target `b`.
This is a statement, not a theorem: proving `∀ H, H.ReflectsTowers` is WP-A item T2 (c). -/
def ReflectsTowers : Prop :=
  ∃ X ∈ H.normal, ∀ a ∈ X, ∀ b ∈ X, a < b → AlmostHuge a.card b.card

end Huge

end ForcingToolkit.BV
