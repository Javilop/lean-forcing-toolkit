/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Samples of a tower as coordinate embeddings (WP-A item T2 d)

A sample `x` of an almost-huge tower, read through its increasing enumeration, is a partial
order embedding of coordinates `Coord κ → Coord l` (`α ↦` the `α`-th point of `x`). On almost
every sample it fixes the ordinals `≤ m` and preserves regular labels, so it is an
`Emb m κ l` (module `CollapsePull`) and conditions of `R(m,λ)` can be pulled back to
`R(m,κ)` along it (Erdős #739 paper v2, Javilop/erdos-739-chromatic-interpolation@fc32105,
§7, the first factor of Eskew's Lemma 2.9).

* `typein_eq_ord`, `regLabel_iff_cofinalFull`: the order-type form of regular labels.
* `Tower.diagonal₂`, `Tower.ae_forall_nat`, `Tower.ae_subset`, `Tower.diagonal_node`,
  `Tower.diagonal_pos`: normality for pairs, nodes and positions; completeness for small sets.
* `Tower.sampF`, `Tower.Nice`, `Tower.samp`: the embedding of a nice sample.
* `Tower.nice_ae`: almost every sample is nice.
* `Tower.sampF_inter`, `Tower.mem_D_inter`: a sample and its restriction to `Iio γ` agree.

## Search record (25 Dec 2026, before writing)
* Mathlib fc4f59e: `Ordinal.enum`, `Ordinal.typein_enum`, `Ordinal.enum_lt_enum`,
  `Ordinal.IsFundamentalSeq`, `Ordinal.exists_isFundamentalSeq`, `Order.cof_le`,
  `Ordinal.cof_type`, `Cardinal.IsRegular.cof_eq` (used); no statement that an ordinal is a
  regular initial ordinal iff all its cofinal subsets have full order type.
* BZ (supercompact-galvin@e1705c5): `Sample.diag` (one family, no pairs or lists).
* `gh search code --language lean`: "diagonal intersection" list 0, "normal ultrafilter"
  pairs 0 relevant.
-/
module

public import ForcingToolkit.BV.LargeCardinal.TowerLos
public import ForcingToolkit.BV.LargeCardinal.CollapsePull
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

@[expose] public section
noncomputable section

open Cardinal Set Filter

universe u

namespace ForcingToolkit.BV

open Propagation Collapse

variable {m κ l : Cardinal.{u}}

/-! ### Order types and regular labels -/

theorem typein_eq_ord {o : Ordinal.{u}} (y : o.ToType) :
    Ordinal.typein (α := o.ToType) (· < ·) y = ord y := by
  let e : (· < · : ↥(Iio y) → ↥(Iio y) → Prop) ≃r
      (· < · : ↥(Iio (ord y)) → ↥(Iio (ord y)) → Prop) :=
    { toFun := fun z => ⟨ord z.1, Collapse.ord_lt_ord.2 z.2⟩
      invFun := fun α => ⟨toCoord α.1 (α.2.trans (ord_lt y)), by
        rw [mem_Iio, ← Collapse.ord_lt_ord, ord_toCoord]; exact α.2⟩
      left_inv := fun z => Subtype.ext (by
        apply Collapse.ord_injective; simp)
      right_inv := fun α => Subtype.ext (by simp)
      map_rel_iff' := by intro a b; exact Collapse.ord_lt_ord }
  rw [← Ordinal.type_Iio_lt, ← Ordinal.lift_inj.{u + 1}, e.ordinal_lift_type_eq,
    Ordinal.type_lt_Iio]
  exact Ordinal.lift_lift _

/-- A set of points whose order type is infinite is a regular initial ordinal iff every
cofinal subset has full order type. -/
theorem regLabel_iff_cofinalFull {s : Set (Points l)}
    (hω : Ordinal.omega0 ≤ Ordinal.type (α := ↥s) (· < ·)) :
    RegLabel (Ordinal.type (α := ↥s) (· < ·)) ↔ Tower.CofinalFull s := by
  set α := Ordinal.type (α := ↥s) (· < ·) with hαdef
  have hcof : Order.cof ↥s = α.cof := by rw [hαdef, Ordinal.cof_type]
  constructor
  · rintro ⟨hα, hreg⟩ C hC hcf
    refine le_antisymm (type_mono hC) ?_
    have h₁ : Order.cof ↥s ≤ #C := by
      have hc : IsCofinal {z : ↥s | z.1 ∈ C} := by
        intro z
        obtain ⟨w, hw, hzw⟩ := hcf z.1 z.2
        exact ⟨⟨w, hC hw⟩, hw, hzw⟩
      refine (Order.cof_le hc).trans ?_
      exact Cardinal.mk_le_of_injective (f := fun z : {z : ↥s | z.1 ∈ C} => (⟨z.1.1, z.2⟩ : C))
        (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
    rw [hcof, ← hα, hreg.cof_ord] at h₁
    have key : α ≤ Ordinal.type (α := ↥C) (· < ·) := by
      rw [← hα, Cardinal.ord_le]
      simpa using h₁
    convert key using 1
  · intro hfull
    obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := α) rfl
    let g : ↥(Iio α.cof.ord) → Points l := fun i =>
      (Ordinal.enum (α := ↥s) (· < ·) ⟨(f i).1, (f i).2⟩).1
    have gmono : StrictMono g := by
      intro i j hij
      have := hf.strictMono hij
      exact Ordinal.enum_lt_enum.2 this
    have hgs : ∀ i, g i ∈ s := fun i => Subtype.prop _
    have hC : range g ⊆ s := by rintro _ ⟨i, rfl⟩; exact hgs i
    have hcf : ∀ y ∈ s, ∃ z ∈ range g, y ≤ z := by
      intro y hy
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨Ordinal.typein (α := ↥s) (· < ·) ⟨y, hy⟩,
        Ordinal.typein_lt_type _ _⟩
      refine ⟨g i, ⟨i, rfl⟩, ?_⟩
      have : (⟨y, hy⟩ : ↥s) ≤ Ordinal.enum (α := ↥s) (· < ·) ⟨(f i).1, (f i).2⟩ := by
        by_contra h
        push Not at h
        have h' := (Ordinal.typein_lt_typein (α := ↥s) (· < ·)).2 h
        rw [Ordinal.typein_enum] at h'
        exact (not_le.2 h') hi
      exact this
    have htype : Ordinal.type (α := ↥(range g)) (· < ·) = α.cof.ord := by
      let e := gmono.orderIsoOfSurjective (fun i => (⟨g i, i, rfl⟩ : ↥(range g)))
        (by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)
      have h₁ := e.toRelIsoLT.ordinal_lift_type_eq
      rw [Ordinal.type_lt_Iio, Ordinal.lift_lift] at h₁
      exact (Ordinal.lift_inj.1 h₁).symm
    have heq : α.cof.ord = α := by rw [← htype]; exact hfull _ hC hcf
    have hc : α.card = α.cof := by rw [← heq, Cardinal.card_ord, heq]
    refine ⟨by rw [hc, heq], ⟨?_, ?_⟩⟩
    · exact Cardinal.ord_le.1 (by rwa [Cardinal.ord_aleph0])
    · rw [hc, heq]

namespace Tower

variable (𝒯 : Tower κ l)

/-! ### Normality for pairs, nodes and positions -/

theorem diagonal₂ {δ : Points l} (p : Points l → Points l → Set (Points l) → Prop)
    (h : ∀ y < δ, ∀ z < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), p y z x) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), ∀ y ∈ x, ∀ z ∈ x, p y z x :=
  𝒯.diagonal δ _ fun y hy => 𝒯.diagonal δ _ fun z hz => h y hy z hz

theorem ae_forall_nat {δ : Points l} {p : ℕ → Set (Points l) → Prop}
    (h : ∀ n, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), p n x) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), ∀ n, p n x := by
  have hS := 𝒯.complete δ (range fun n => {x | p n x})
    ((Cardinal.mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype).trans_lt 𝒯.uncountable)
    (by rintro _ ⟨n, rfl⟩; exact h n)
  exact Filter.mem_of_superset hS fun x hx n => (mem_sInter.1 hx) _ ⟨n, rfl⟩

theorem ae_subset {δ : Points l} {A : Set (Points l)} (hA : A ⊆ Iio δ) (hc : #A < κ) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), A ⊆ x := by
  have hS := 𝒯.complete δ ((fun y => {x : Set (Points l) | y ∈ x}) '' A)
    (mk_image_le.trans_lt hc) (by rintro _ ⟨y, hy, rfl⟩; exact 𝒯.fine δ y (hA hy))
  exact Filter.mem_of_superset hS fun x hx y hy => (mem_sInter.1 hx) _ ⟨y, hy, rfl⟩

/-- Normality for nodes (lists of pairs of points). -/
theorem diagonal_node {δ : Points l} (p : List (Points l × Points l) → Set (Points l) → Prop)
    (h : ∀ t : List (Points l × Points l), (∀ c ∈ t, c.1 < δ ∧ c.2 < δ) →
      ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), p t x) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
      ∀ t : List (Points l × Points l), (∀ c ∈ t, c.1 ∈ x ∧ c.2 ∈ x) → p t x := by
  have key : ∀ n (p : List (Points l × Points l) → Set (Points l) → Prop),
      (∀ t : List (Points l × Points l), (∀ c ∈ t, c.1 < δ ∧ c.2 < δ) →
        ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), p t x) →
      ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
        ∀ t : List (Points l × Points l), t.length = n → (∀ c ∈ t, c.1 ∈ x ∧ c.2 ∈ x) →
          p t x := by
    intro n
    induction n with
    | zero =>
      intro p h
      exact (h [] (by simp)).mono fun x hx t ht _ => by
        rw [List.length_eq_zero_iff.1 ht]; exact hx
    | succ n ih =>
      intro p h
      have h' : ∀ y < δ, ∀ z < δ, ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))),
          ∀ t : List (Points l × Points l), t.length = n → (∀ c ∈ t, c.1 ∈ x ∧ c.2 ∈ x) →
            p ((y, z) :: t) x := fun y hy z hz =>
        ih (fun t x => p ((y, z) :: t) x) fun t ht =>
          h _ (by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ⟨hy, hz⟩
            · exact ht c hc)
      refine (𝒯.diagonal₂ _ h').mono fun x hx t hlen hmem => ?_
      cases t with
      | nil => simp at hlen
      | cons c t =>
        obtain ⟨y, z⟩ := c
        exact hx y (hmem _ List.mem_cons_self).1 z (hmem _ List.mem_cons_self).2 t
          (by simpa using hlen) fun d hd => hmem d (List.mem_cons_of_mem _ hd)
  exact (𝒯.ae_forall_nat fun n => key n p h).mono fun x hx t ht => hx t.length t rfl ht

end Tower

/-! ### Coordinates of positions -/

namespace Collapse

/-- All coordinates of a node lie in `X`. -/
def NodeIn {l : Cardinal.{u}} (X : Set (Coord l)) (t : Node l) : Prop :=
  ∀ c ∈ t, c.1 ∈ X ∧ c.2 ∈ X

/-- All coordinates of a position lie in `X`. -/
def PosIn {m l : Cardinal.{u}} (X : Set (Coord l)) (P : Pos m l) : Prop :=
  NodeIn X P.node ∧ P.b ∈ X ∧ P.i ∈ X ∧ P.ξ ∈ X

end Collapse

namespace Tower

variable (𝒯 : Tower κ l)

/-- Normality for positions of `R(m,l)`. -/
theorem diagonal_pos {δ : Points l} (p : Pos m l → Set (Points l) → Prop)
    (h : ∀ P : Pos m l, PosIn (Iio δ) P →
      ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), p P x) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), ∀ P : Pos m l, PosIn x P → p P x := by
  have hn := 𝒯.diagonal_node (δ := δ) (fun t x => ∀ b ∈ x, ∀ i ∈ x, ∀ ξ ∈ x,
      ∀ P : Pos m l, P.node = t → P.b = b → P.i = i → P.ξ = ξ → p P x) fun t ht => by
    refine 𝒯.diagonal δ _ fun b hb => 𝒯.diagonal₂ _ fun i hi ξ hξ => ?_
    by_cases hP : ∃ P : Pos m l, P.node = t ∧ P.b = b ∧ P.i = i ∧ P.ξ = ξ
    · obtain ⟨P, h₁, h₂, h₃, h₄⟩ := hP
      refine (h P ⟨h₁ ▸ ht, h₂ ▸ hb, h₃ ▸ hi, h₄ ▸ hξ⟩).mono fun x hx P' e₁ e₂ e₃ e₄ => ?_
      have : P' = P := Pos.ext (e₁.trans h₁.symm) (e₂.trans h₂.symm) (e₃.trans h₃.symm)
        (e₄.trans h₄.symm)
      exact this ▸ hx
    · exact Eventually.of_forall fun x P' e₁ e₂ e₃ e₄ => (hP ⟨P', e₁, e₂, e₃, e₄⟩).elim
  exact hn.mono fun x hx P hP => hx P.node hP.1 P.b hP.2.1 P.i hP.2.2.1 P.ξ hP.2.2.2 P rfl rfl
    rfl rfl

/-! ### The embedding of a sample -/

/-- The `α`-th point of `x` (junk outside the order type of `x`). -/
def sampF (x : Set (Points l)) (α : Coord κ) : Points l :=
  if h : ord α < Ordinal.type (α := ↥x) (· < ·) then
    (Ordinal.enum (α := ↥x) (· < ·) ⟨ord α, h⟩).1
  else 𝒯.crit

theorem sampF_spec {x : Set (Points l)} {α : Coord κ}
    (h : ord α < Ordinal.type (α := ↥x) (· < ·)) :
    ∃ hy : 𝒯.sampF x α ∈ x,
      Ordinal.typein (α := ↥x) (· < ·) ⟨𝒯.sampF x α, hy⟩ = ord α := by
  have e : 𝒯.sampF x α = (Ordinal.enum (α := ↥x) (· < ·) ⟨ord α, h⟩).1 := by
    simp only [sampF, h, ↓reduceDIte]
  refine ⟨e ▸ Subtype.prop _, ?_⟩
  have : (⟨𝒯.sampF x α, e ▸ Subtype.prop _⟩ : ↥x) =
      Ordinal.enum (α := ↥x) (· < ·) ⟨ord α, h⟩ := Subtype.ext e
  rw [this, Ordinal.typein_enum]

theorem sampF_mem {x : Set (Points l)} {α : Coord κ}
    (h : ord α < Ordinal.type (α := ↥x) (· < ·)) : 𝒯.sampF x α ∈ x :=
  (𝒯.sampF_spec h).1

theorem type_sampF {x : Set (Points l)} {α : Coord κ}
    (h : ord α < Ordinal.type (α := ↥x) (· < ·)) :
    Ordinal.type (α := ↥(x ∩ Iio (𝒯.sampF x α))) (· < ·) = ord α := by
  obtain ⟨hy, e⟩ := 𝒯.sampF_spec h
  rw [type_inter_Iio hy, e]

theorem sampF_eq {x : Set (Points l)} {α : Coord κ} {y : Points l} (hy : y ∈ x)
    (h : Ordinal.type (α := ↥(x ∩ Iio y)) (· < ·) = ord α) : 𝒯.sampF x α = y := by
  have hα : ord α < Ordinal.type (α := ↥x) (· < ·) := h ▸ type_lt_of_mem hy
  obtain ⟨hz, e⟩ := 𝒯.sampF_spec hα
  rw [type_inter_Iio hy] at h
  have := (Ordinal.typein_inj (α := ↥x) (· < ·)).1 (e.trans h.symm)
  exact congrArg Subtype.val this

theorem sampF_lt_iff {x : Set (Points l)} {α β : Coord κ}
    (hα : ord α < Ordinal.type (α := ↥x) (· < ·))
    (hβ : ord β < Ordinal.type (α := ↥x) (· < ·)) :
    𝒯.sampF x α < 𝒯.sampF x β ↔ α < β := by
  simp only [sampF, hα, hβ, ↓reduceDIte]
  rw [Subtype.coe_lt_coe]
  exact (Ordinal.enum_lt_enum (r := (· < · : ↥x → ↥x → Prop))).trans
    (by rw [Subtype.mk_lt_mk, Collapse.ord_lt_ord])

/-- A sample is nice when it contains every point `≤ m` and computes regularity correctly. -/
structure Nice (m : Cardinal.{u}) (x : Set (Points l)) : Prop where
  low : ∀ y : Points l, ord y ≤ m.ord → y ∈ x
  reg : ∀ y ∈ x, (CofinalFull (x ∩ Iio y) ↔ CofinalFull (Iio y))

theorem type_Iio_eq_ord (y : Points l) : Ordinal.type (α := ↥(Iio y)) (· < ·) = ord y := by
  rw [Tower.type_Iio, typein_eq_ord]

theorem inter_Iio_eq_of_low {x : Set (Points l)} {y : Points l}
    (hlow : ∀ z : Points l, ord z ≤ ord y → z ∈ x) : x ∩ Iio y = Iio y :=
  inter_eq_right.2 fun z hz => hlow z (Collapse.ord_lt_ord.2 hz).le

/-- The embedding of a nice sample. -/
def samp (hm : ℵ₀ ≤ m) (x : Set (Points l)) (hx : Nice m x) : Emb m κ l where
  D := {α | ord α < Ordinal.type (α := ↥x) (· < ·)}
  f := 𝒯.sampF x
  lt_iff hα hβ := 𝒯.sampF_lt_iff hα hβ
  fix α hα := by
    have hαl : ord α < l.ord := (ord_lt α).trans (Cardinal.ord_lt_ord.2 𝒯.lt)
    let y : Points l := toCoord (ord α) hαl
    have hy : ord y = ord α := ord_toCoord _ _
    have hyx : y ∈ x := hx.low y (hy ▸ hα)
    have hlow : ∀ z : Points l, ord z ≤ ord y → z ∈ x := fun z hz => hx.low z (hz.trans (hy ▸ hα))
    have htype : Ordinal.type (α := ↥(x ∩ Iio y)) (· < ·) = ord α := by
      rw [inter_Iio_eq_of_low hlow, type_Iio_eq_ord, hy]
    have hmem : ord α < Ordinal.type (α := ↥x) (· < ·) := htype ▸ type_lt_of_mem hyx
    exact ⟨hmem, by rw [𝒯.sampF_eq hyx htype, hy]⟩
  reg α hα := by
    have hyx := 𝒯.sampF_mem hα
    set y := 𝒯.sampF x α
    have ht := 𝒯.type_sampF hα
    rw [← ht, ← type_Iio_eq_ord]
    by_cases hy : ord y ≤ m.ord
    · rw [inter_Iio_eq_of_low fun z hz => hx.low z (hz.trans hy)]
    · push Not at hy
      have hω : Ordinal.omega0 ≤ m.ord := by
        rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.2 hm
      have hml : m.ord < l.ord := hy.trans (ord_lt y)
      let μ : Points l := toCoord m.ord hml
      have hμ : ord μ = m.ord := ord_toCoord _ _
      have hμy : μ < y := by rw [← Collapse.ord_lt_ord, hμ]; exact hy
      have hμx : μ ∈ x := hx.low μ hμ.le
      have h₁ : Ordinal.omega0 ≤ Ordinal.type (α := ↥(Iio y)) (· < ·) := by
        rw [type_Iio_eq_ord]; exact hω.trans hy.le
      have h₂ : Ordinal.omega0 ≤ Ordinal.type (α := ↥(x ∩ Iio y)) (· < ·) := by
        refine hω.trans ?_
        rw [← hμ, ← type_Iio_eq_ord μ]
        exact type_mono fun z hz => ⟨hx.low z (by
          rw [← hμ]; exact (Collapse.ord_lt_ord.2 hz).le), lt_trans hz hμy⟩
      rw [regLabel_iff_cofinalFull h₁, regLabel_iff_cofinalFull h₂]
      exact (hx.reg y hyx).symm

/-- Almost every sample is nice. -/
theorem nice_ae (hmκ : m < κ) {δ : Points l} (hδ : m.ord < ord δ) :
    ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), Nice m x := by
  have hlow := 𝒯.ae_subset (δ := δ) (A := {y | ord y ≤ m.ord})
    (fun y hy => Collapse.ord_lt_ord.1 (lt_of_le_of_lt hy hδ)) (by
      have hsub : {y : Points l | ord y ≤ m.ord} ⊆ {y | ord y < Order.succ m.ord} :=
        fun y hy => show ord y < Order.succ m.ord from Order.lt_succ_iff.2 hy
      refine (mk_le_mk_of_subset hsub).trans_lt ?_
      refine (mk_ord_lt_le (o := l.ord) _).trans_lt ?_
      rw [Order.succ_eq_add_one, Ordinal.card_add_one, Cardinal.card_ord]
      exact Cardinal.add_lt_of_lt (𝒯.uncountable.le) hmκ
        (Cardinal.one_lt_aleph0.trans 𝒯.uncountable))
  have hreg := 𝒯.diagonal δ (fun y x => CofinalFull (x ∩ Iio y) ↔ CofinalFull (Iio y))
    fun y hy => by
      by_cases h : CofinalFull (Iio y)
      · exact (𝒯.cofinalFull_reflect hy.le h).mono fun x hx => ⟨fun _ => h, fun _ => hx⟩
      · have : ¬ ∀ᶠ x in (𝒯.measure δ : Filter (Set (Points l))), CofinalFull (x ∩ Iio y) :=
          fun h' => h (𝒯.cofinalFull_of_ae hy.le h')
        exact (Ultrafilter.eventually_not.2 this).mono fun x hx =>
          ⟨fun h' => (hx h').elim, fun h' => (h h').elim⟩
  exact (hlow.and hreg).mono fun x ⟨h₁, h₂⟩ => ⟨fun y hy => h₁ hy, h₂⟩

theorem Nice.inter {x : Set (Points l)} (hx : Nice m x) {γ : Points l} (hγ : m.ord < ord γ) :
    Nice m (x ∩ Iio γ) where
  low y hy := ⟨hx.low y hy, Collapse.ord_lt_ord.1 (lt_of_le_of_lt hy hγ)⟩
  reg y hy := by
    rw [inter_Iio_inter_Iio hy.2.le]
    exact hx.reg y hy.1

theorem sampF_inter {x : Set (Points l)} {γ : Points l} {α : Coord κ}
    (h : ord α < Ordinal.type (α := ↥(x ∩ Iio γ)) (· < ·)) :
    𝒯.sampF (x ∩ Iio γ) α = 𝒯.sampF x α := by
  have hy := 𝒯.sampF_mem h
  have ht := 𝒯.type_sampF h
  rw [inter_Iio_inter_Iio hy.2.le] at ht
  exact (𝒯.sampF_eq hy.1 ht).symm

theorem mem_D_inter {x : Set (Points l)} {γ : Points l} {α : Coord κ}
    (h : ord α < Ordinal.type (α := ↥x) (· < ·)) :
    ord α < Ordinal.type (α := ↥(x ∩ Iio γ)) (· < ·) ↔ 𝒯.sampF x α < γ := by
  constructor
  · intro h'
    rw [← 𝒯.sampF_inter h']
    exact (𝒯.sampF_mem h').2
  · intro h'
    have hy := 𝒯.sampF_mem h
    have ht := 𝒯.type_sampF h
    have := type_lt_of_mem (s := x ∩ Iio γ) ⟨hy, h'⟩
    rwa [inter_Iio_inter_Iio h'.le, ht] at this

end Tower

end ForcingToolkit.BV
