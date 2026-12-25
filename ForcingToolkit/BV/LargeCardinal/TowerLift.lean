/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Lifting tower embeddings, Boolean-valued (toolkit piece G5, part 4; WP-A item T2 (d))

The tower embedding `j : V → M` of an almost-huge tower (`Tower κ l`) is the direct limit
of the ultrapowers by its stages, so `j(P)` is represented by pairs `(γ, f)` with
`f : P(γ) → P`, compared at a common later stage (`Tower.order`). `TowerLift` is the
direct-limit version of BZ's `LiftFilter` (SerafimBatzoglou/supercompact-galvin@e1705c5,
`WeakBounds/Lift.lean`): a `T`-name for a filter on `j(P)` that contains `j '' G`, is
directed and meets every dense set of `M` given at some stage. This is what Silver's
criterion needs, and what Eskew's Lemma 2.9 (Erdős #739 paper v2,
Javilop/erdos-739-chromatic-interpolation@fc32105, §5) provides.

* `Tower.order`: the order of `j(P)` on representatives.
* `TowerLift.test`, `witness`, `conflict`, `decide`, `decide_family`, `up`, `inter`:
  BZ's `LiftFilter` lemmas, re-proved for the direct limit.
* `TowerLift.toLiftHom`, `TowerLift.forcedCentered`: a tower lift gives the Boolean values
  `b_Ẋ` of Lemma `gap`, hence the centered ideal `C(κ)` when the quotient is centered.
* `Tower.crit`, `Tower.critRep`, `Tower.critRep_avoids`: the representative `y ↦ ot y` of `κ`
  at stage `κ` avoids small sets, so `TowerLift.forcedCentered_crit` needs no choice of `e`.
* `TowerFactor`, `TowerFactor.lift`: BZ's `Factor` for towers. A map from `T` to `j(P)`
  that is monotone, below the master conditions and onto a dense cone gives a tower lift
  (the case where `T` itself adds the lifted generic).
* `E29`: the conclusion of Eskew 2.9 (a `TowerLift`), still to be proved.

## Search record (25 Dec 2026, before writing)
* BZ `WeakBounds/Lift.lean` and `WeakBounds/Factor.lean`: the single-ultrafilter versions
  (`LiftFilter`, `Factor`, `ultraOrder`). They cannot be instantiated with one stage of the
  tower: directedness and genericity need later stages. Proofs follow BZ's.
* `gh search code --language lean`: "tower embedding" 0, "direct limit" ultrapower 0,
  "Silver" lift 0. PaperLib v4.36.0 has single supercompact ultrapowers only.
-/
module

public import ForcingToolkit.BV.LargeCardinal.Tower
public import ForcingToolkit.BV.LargeCardinal.IdealFromLift

@[expose] public section
noncomputable section

open Cardinal Set Filter

universe u

namespace ForcingToolkit.BV

open WeakBounds.Forcing Propagation

/-- Close `a ≤ b` between iterated maxima of stages. -/
local syntax "stage_le" : tactic
macro_rules
  | `(tactic| stage_le) => `(tactic| first
      | exact le_rfl
      | (apply max_le <;> stage_le)
      | (apply le_max_of_le_left; stage_le)
      | (apply le_max_of_le_right; stage_le))

theorem inter_Iio_inter_Iio {X : Type u} [LinearOrder X] {γ ε : X} (h : γ ≤ ε) (x : Set X) :
    x ∩ Iio ε ∩ Iio γ = x ∩ Iio γ := by
  ext z
  simp only [mem_inter_iff, mem_Iio]
  exact ⟨fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂.trans_le h⟩, h₂⟩⟩

variable {κ l : Cardinal.{u}} {P : Type u}

/-- Representatives of conditions of `j(P)`: a stage and a function on its samples. -/
abbrev Rep (l : Cardinal.{u}) (P : Type u) := Points l × (Set (Points l) → P)

/-- A representative read on a sample of a later stage. -/
def Rep.at (w : Rep l P) (x : Set (Points l)) : P := w.2 (x ∩ Iio w.1)

theorem Rep.at_inter (w : Rep l P) {ε : Points l} (h : w.1 ≤ ε) (x : Set (Points l)) :
    w.at (x ∩ Iio ε) = w.at x := by
  simp only [Rep.at, inter_Iio_inter_Iio h]

namespace Tower

variable (𝒯 : Tower κ l)

theorem lift_iff {m ε : Points l} (h : m ≤ ε) {p : Set (Points l) → Prop} :
    (∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), p (x ∩ Iio m)) ↔
      ∀ᶠ y in (𝒯.measure m : Filter (Set (Points l))), p y := by
  rw [𝒯.coherent m ε h]
  rfl

/-- An event that only reads `x ∩ m` moves up from stage `m`. -/
theorem ev_up {m ε : Points l} (h : m ≤ ε) {Q : Set (Points l) → Prop}
    (hQ : ∀ x, Q (x ∩ Iio m) = Q x)
    (hp : ∀ᶠ x in (𝒯.measure m : Filter (Set (Points l))), Q x) :
    ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), Q x :=
  ((𝒯.lift_iff h).2 hp).mono fun x hx => hQ x ▸ hx

/-- An event that only reads `x ∩ m` moves down to stage `m`. -/
theorem ev_down {m ε : Points l} (h : m ≤ ε) {Q : Set (Points l) → Prop}
    (hQ : ∀ x, Q (x ∩ Iio m) = Q x)
    (hp : ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), Q x) :
    ∀ᶠ x in (𝒯.measure m : Filter (Set (Points l))), Q x :=
  (𝒯.lift_iff h).1 (hp.mono fun x hx => (hQ x).symm ▸ hx)

variable (R : Frame P)

/-- The order of `j(P)` on representatives, compared at the larger stage. -/
def Below (w v : Rep l P) : Prop :=
  ∀ᶠ x in (𝒯.measure (max w.1 v.1) : Filter (Set (Points l))), R.le (w.at x) (v.at x)

variable {𝒯 R}

theorem Below.at {w v : Rep l P} (h : 𝒯.Below R w v) {ε : Points l} (hε : max w.1 v.1 ≤ ε) :
    ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), R.le (w.at x) (v.at x) :=
  𝒯.ev_up hε (fun x => by
    rw [Rep.at_inter w (le_max_left _ _), Rep.at_inter v (le_max_right _ _)]) h

theorem Below.of {w v : Rep l P} {ε : Points l} (hε : max w.1 v.1 ≤ ε)
    (h : ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), R.le (w.at x) (v.at x)) :
    𝒯.Below R w v :=
  𝒯.ev_down hε (fun x => by
    rw [Rep.at_inter w (le_max_left _ _), Rep.at_inter v (le_max_right _ _)]) h

variable (𝒯 R)

/-- The order of `j(P)` on representatives, as a BZ frame. -/
def order : Frame (Rep l P) where
  le := 𝒯.Below R
  refl _ := Eventually.of_forall fun _ => R.refl _
  trans {u v w} h₁ h₂ := by
    refine Below.of (ε := max u.1 (max v.1 w.1)) (by stage_le) ?_
    exact ((h₁.at (by stage_le)).and (h₂.at (by stage_le))).mono fun _ h => R.trans h.1 h.2

end Tower

variable {C : Type u} {R : Frame P} {T : Frame C}

/-- A `T`-name for a filter on `j(P)` for the tower embedding of `𝒯`, on representatives:
it contains `j(π c)` below `c`, is directed, and meets every dense set of `M` given at a
stage (the direct-limit version of BZ's `LiftFilter`). -/
structure TowerLift (R : Frame P) (T : Frame C) (𝒯 : Tower κ l) (π : C → P) where
  accepts : Rep l P → Truth T
  contains : ∀ c γ, (accepts (γ, fun _ => π c)).holds c
  directed : ∀ {c u v}, (accepts u).holds c → (accepts v).holds c →
    ∃ d, T.le d c ∧ ∃ w, (accepts w).holds d ∧ 𝒯.Below R w u ∧ 𝒯.Below R w v
  generic : ∀ (γ : Points l) (A : Set (Points l) → P → Prop),
    (∀ y p, ∃ q, R.le q p ∧ A y q) → ∀ c, ∃ d, T.le d c ∧ ∃ w, (accepts w).holds d ∧
      ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))), A (x ∩ Iio γ) (w.at x)

namespace TowerLift

variable {𝒯 : Tower κ l} {π : C → P} (G : TowerLift R T 𝒯 π)

/-- The Boolean value of `[γ, a] ∈ Ĝ`-membership: a stage-`γ` family of names holds of
some accepted condition almost everywhere. -/
def test (γ : Points l) (a : SubName R (Set (Points l))) : Truth T :=
  close T (fun c => ∃ w, (G.accepts w).holds c ∧
    ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))), (a (x ∩ Iio γ)).holds (w.at x))

variable {G}

/-- The event of `test`, at any stage above `γ` and the stage of `w`. -/
theorem sat_up {γ : Points l} {a : SubName R (Set (Points l))} {w : Rep l P}
    {ε : Points l} (hε : max γ w.1 ≤ ε)
    (h : ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))),
      (a (x ∩ Iio γ)).holds (w.at x)) :
    ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), (a (x ∩ Iio γ)).holds (w.at x) :=
  𝒯.ev_up hε (fun x => by
    rw [inter_Iio_inter_Iio (le_max_left _ _), Rep.at_inter w (le_max_right _ _)]) h

theorem sat_down {γ : Points l} {a : SubName R (Set (Points l))} {w : Rep l P}
    {ε : Points l} (hε : max γ w.1 ≤ ε)
    (h : ∀ᶠ x in (𝒯.measure ε : Filter (Set (Points l))), (a (x ∩ Iio γ)).holds (w.at x)) :
    ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))),
      (a (x ∩ Iio γ)).holds (w.at x) :=
  𝒯.ev_down hε (fun x => by
    rw [inter_Iio_inter_Iio (le_max_left _ _), Rep.at_inter w (le_max_right _ _)]) h

theorem witness {γ : Points l} {a : SubName R (Set (Points l))} {w : Rep l P} {c : C}
    (hw : (G.accepts w).holds c)
    (he : ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))),
      (a (x ∩ Iio γ)).holds (w.at x)) :
    (G.test γ a).holds c :=
  fun d hd => ⟨d, T.refl d, w, (G.accepts w).down hd hw, he⟩

theorem conflict {γ : Points l} {a : SubName R (Set (Points l))} {c : C}
    (ha : (G.test γ a).holds c) (hb : (G.test γ (complName a)).holds c) : False := by
  obtain ⟨d, hd, w, hw, he⟩ := ha c (T.refl c)
  obtain ⟨z, hz, w', hw', he'⟩ := hb d hd
  obtain ⟨_, _, k, _, h₁, h₂⟩ := G.directed ((G.accepts w).down hz hw) hw'
  have e₁ := sat_up (ε := max γ (max k.1 (max w.1 w'.1))) (by stage_le) he
  have e₂ := sat_up (ε := max γ (max k.1 (max w.1 w'.1))) (by stage_le) he'
  have e₃ := h₁.at (ε := max γ (max k.1 (max w.1 w'.1))) (by stage_le)
  have e₄ := h₂.at (ε := max γ (max k.1 (max w.1 w'.1))) (by stage_le)
  obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃⟩, hx₄⟩ := (((e₁.and e₂).and e₃).and e₄).exists
  exact hx₂ (k.at x) hx₄ ((a _).down hx₃ hx₁)

theorem decide (γ : Points l) (a : SubName R (Set (Points l))) (c : C) :
    ∃ d, T.le d c ∧ ((G.test γ a).holds d ∨ (G.test γ (complName a)).holds d) := by
  obtain ⟨d, hd, w, hw, he⟩ := G.generic γ
    (fun y p => (a y).holds p ∨ (a y).neg.holds p) (fun y => (a y).decide) c
  refine ⟨d, hd, ?_⟩
  by_cases h : ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))),
      (a (x ∩ Iio γ)).holds (w.at x)
  · exact Or.inl (witness hw h)
  exact Or.inr (witness hw ((he.and (Ultrafilter.eventually_not.mpr h)).mono
    fun _ hi => hi.1.resolve_left hi.2))

theorem decide_family {J : Type u} (hJ : #J < κ) (γ : Points l)
    (a : J → SubName R (Set (Points l))) (c : C) :
    ∃ d, T.le d c ∧ ((G.test γ (meet a)).holds d ∨
      ∃ j, (G.test γ (complName (a j))).holds d) := by
  let A (y : Set (Points l)) (p : P) := (meet a y).holds p ∨ ∃ j, (complName (a j) y).holds p
  have dense (y p) : ∃ q, R.le q p ∧ A y q := by
    by_cases e : ∀ j, (a j y).holds p
    · exact ⟨p, R.refl p, Or.inl e⟩
    obtain ⟨j, hj'⟩ := not_forall.mp e
    have hn : ¬ DenseAt R (a j y).holds p := fun h => hj' ((a j y).regular h)
    unfold DenseAt at hn
    push Not at hn
    obtain ⟨q, hq, he⟩ := hn
    exact ⟨q, hq, Or.inr ⟨j, he⟩⟩
  obtain ⟨d, hd, w, hw, he⟩ := G.generic γ A dense c
  refine ⟨d, hd, ?_⟩
  by_cases e : ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))),
      (meet a (x ∩ Iio γ)).holds (w.at x)
  · exact Or.inl (witness hw e)
  have h := (he.and (Ultrafilter.eventually_not.mpr e)).mono
    (fun _ hi => hi.1.resolve_left hi.2)
  obtain ⟨j, hj'⟩ := exists_ae (𝒯.complete _) hJ
    (p := fun j x => (complName (a j) (x ∩ Iio γ)).holds (w.at x)) h
  exact Or.inr ⟨j, witness hw hj'⟩

theorem up (hπ : ∀ {c d}, T.le d c → R.le (π d) (π c)) (γ : Points l) (c : C)
    (a b : SubName R (Set (Points l))) (h : Includes R (π c) a b)
    (ha : (G.test γ a).holds c) : (G.test γ b).holds c := by
  intro z hz
  obtain ⟨d, hd, w, hw, he⟩ := ha z hz
  obtain ⟨v, hv, k, hk, h₁, h₂⟩ := G.directed hw (G.contains d w.1)
  refine ⟨v, T.trans hv hd, k, hk, ?_⟩
  refine sat_down (ε := max γ (max k.1 w.1)) (by stage_le) ?_
  have e₁ := sat_up (ε := max γ (max k.1 w.1)) (by stage_le) he
  have e₂ := h₁.at (ε := max γ (max k.1 w.1)) (by stage_le)
  have e₃ := h₂.at (ε := max γ (max k.1 w.1)) (by stage_le)
  refine ((e₁.and e₂).and e₃).mono fun x ⟨⟨hx₁, hx₂⟩, hx₃⟩ => ?_
  exact h (k.at x) (R.trans hx₃ (hπ (T.trans hd hz))) _ ((a _).down hx₂ hx₁)

theorem inter {J : Type u} (hJ : #J < κ) (γ : Points l) (a : J → SubName R (Set (Points l)))
    (c : C) (ha : ∀ j, (G.test γ (a j)).holds c) : (G.test γ (meet a)).holds c := by
  apply (G.test γ _).regular
  intro z hz
  obtain ⟨d, hd, he⟩ := G.decide_family hJ γ a z
  refine ⟨d, hd, he.resolve_right ?_⟩
  rintro ⟨j, hj'⟩
  exact conflict ((G.test γ (a j)).down (T.trans hd hz) (ha j)) hj'

end TowerLift

/-- A tower lift over `R × C` with a stage-`γ` representative `e` of `κ` that avoids every
set of size `< κ` gives the Boolean values `b_Ẋ = ‖κ ∈ j*(Ẋ)‖` of Lemma `gap`. -/
def TowerLift.toLiftHom {X : Type u} [Preorder C] {𝒯 : Tower κ l}
    (G : TowerLift R (pairOrder R C) 𝒯 Prod.fst) (γ : Points l) (e : Set (Points l) → X)
    (he : ∀ s : Set X, #s < κ →
      ∀ᶠ y in (𝒯.measure γ : Filter (Set (Points l))), e y ∉ s) :
    LiftHom R C κ X where
  val a := G.test γ (fun y => a (e y))
  top t := TowerLift.witness (G.contains t γ)
    (Eventually.of_forall fun _ => mem_univ _)
  conflict _ _ ha hb := TowerLift.conflict ha hb
  decide a t := TowerLift.decide γ (fun y => a (e y)) t
  up t _ _ h := TowerLift.up (G := G) (fun hd => hd.1) γ t _ _ (fun q hq y => h q hq (e y))
  inter _ hJ a t ha := TowerLift.inter hJ γ (fun j y => a j (e y)) t ha
  small s hs t hts := TowerLift.conflict hts
    (TowerLift.witness (a := complName (fun y => ground R s (e y))) (G.contains t γ)
      (by
        simp only [max_self]
        refine ((he s hs).and (𝒯.below γ)).mono fun y ⟨hi, hb⟩ _ _ hm => hi ?_
        rw [inter_eq_left.2 hb] at hm
        exact hm))

namespace Tower

variable (𝒯 : Tower κ l)

theorem type_Iio (q : Points l) :
    Ordinal.type (α := ↥(Iio q)) (· < ·) = Ordinal.typein (α := Points l) (· < ·) q := by
  refine Eq.trans ?_ (Ordinal.type_subrel _ _)
  exact RelIso.ordinalType_congr
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- The point `κ` of `Points l`. -/
def crit : Points l :=
  Ordinal.enum (α := Points l) (· < ·)
    ⟨κ.ord, by rw [Ordinal.type_toType]; exact ord_lt_ord.2 𝒯.lt⟩

theorem typein_crit : Ordinal.typein (α := Points l) (· < ·) 𝒯.crit = κ.ord :=
  Ordinal.typein_enum _ _

include 𝒯 in
/-- The representative of `κ` at stage `κ`: the order type of the sample (`κ = [y ↦ ot y]`). -/
def critRep (y : Set (Points l)) : Points κ :=
  if h : Ordinal.type (α := ↥y) (· < ·) < κ.ord then
    Ordinal.enum (α := Points κ) (· < ·)
      ⟨Ordinal.type (α := ↥y) (· < ·), by rw [Ordinal.type_toType]; exact h⟩
  else
    Ordinal.enum (α := Points κ) (· < ·)
      ⟨0, by rw [Ordinal.type_toType]; exact ord_pos.2 (aleph0_pos.trans 𝒯.uncountable)⟩

/-- Samples at stage `κ` have order type above any `o < κ`: they contain its first `o + 1`
points, by fineness and `κ`-completeness. -/
theorem large_type (o : Ordinal.{u}) (ho : o < κ.ord) :
    ∀ᶠ y in (𝒯.measure 𝒯.crit : Filter (Set (Points l))),
      o < Ordinal.type (α := ↥(y : Set (Points l))) (· < ·) := by
  have hs : Order.succ o < κ.ord := (isSuccLimit_ord 𝒯.uncountable.le).succ_lt ho
  have hl : Order.succ o < Ordinal.type (α := Points l) (· < ·) := by
    rw [Ordinal.type_toType]
    exact hs.trans (ord_lt_ord.2 𝒯.lt)
  set q₀ := Ordinal.enum (α := Points l) (· < ·) ⟨_, hl⟩ with hq₀
  have htq : Ordinal.typein (α := Points l) (· < ·) q₀ = Order.succ o :=
    Ordinal.typein_enum _ _
  have hqc : q₀ < 𝒯.crit := by
    rw [← Ordinal.typein_lt_typein (α := Points l) (· < ·), htq, typein_crit]
    exact hs
  have hcard : #(Iio q₀) < κ := by
    have e := Ordinal.card_typein (r := (· < · : Points l → Points l → Prop)) q₀
    rw [htq] at e
    rw [show #(Iio q₀) = #{ y // y < q₀ } from rfl, ← e]
    exact lt_ord.1 hs
  have hall := all_ae (𝒯.complete 𝒯.crit) hcard (p := fun z y => z.1 ∈ y)
    (fun z => 𝒯.fine _ _ (lt_trans z.2 hqc))
  refine hall.mono fun y hy => ?_
  have hsub : Iio q₀ ⊆ y := fun z hz => hy ⟨z, hz⟩
  calc o < Order.succ o := Order.lt_succ o
    _ = Ordinal.type (α := ↥(Iio q₀)) (· < ·) := by rw [type_Iio, htq]
    _ ≤ _ := type_mono hsub

/-- The representative of `κ` avoids every set of size `< κ` almost everywhere. -/
theorem critRep_avoids (s : Set (Points κ)) (hs : #s < κ) :
    ∀ᶠ y in (𝒯.measure 𝒯.crit : Filter (Set (Points l))), 𝒯.critRep y ∉ s := by
  have h := all_ae (𝒯.complete 𝒯.crit) hs
    (p := fun ξ y => Ordinal.typein (α := Points κ) (· < ·) ξ.1 <
      Ordinal.type (α := ↥(y : Set (Points l))) (· < ·))
    (fun ξ => 𝒯.large_type _ (Ordinal.typein_lt_self ξ.1))
  refine (h.and (𝒯.small 𝒯.crit)).mono fun y ⟨hy, hsm⟩ hmem => ?_
  have e := hy ⟨_, hmem⟩
  simp only [critRep, hsm, ↓reduceDIte, Ordinal.typein_enum] at e
  exact lt_irrefl _ e

end Tower

/-- The last step of Lemma `gap` for towers: a tower lift over `R × C`, with `C` covered by
`κ` centered families, forces `C(κ)` for the derived ideal. -/
theorem TowerLift.forcedCentered {X : Type u} [Preorder C] [Nonempty C] {𝒯 : Tower κ l}
    (G : TowerLift R (pairOrder R C) 𝒯 Prod.fst) (γ : Points l) (e : Set (Points l) → X)
    (he : ∀ s : Set X, #s < κ →
      ∀ᶠ y in (𝒯.measure γ : Filter (Set (Points l))), e y ∉ s)
    (F : Points κ → Set C) (hcov : ∀ c, ∃ ξ, c ∈ F ξ)
    (hcen : ∀ ξ (s : Finset C), s.Nonempty → (↑s : Set C) ⊆ F ξ → ∃ d, ∀ c ∈ s, d ≤ c) :
    ForcedCenteredIdeal R κ X (G.toLiftHom γ e he).null :=
  (G.toLiftHom γ e he).forcedCentered 𝒯.uncountable.le F hcov hcen

/-- `TowerLift.forcedCentered` with the canonical representative of `κ` at stage `κ`: the
ideal on `κ` (as `Points κ`, Layer 1's index type) of Lemma `gap`. -/
theorem TowerLift.forcedCentered_crit [Preorder C] [Nonempty C] {𝒯 : Tower κ l}
    (G : TowerLift R (pairOrder R C) 𝒯 Prod.fst)
    (F : Points κ → Set C) (hcov : ∀ c, ∃ ξ, c ∈ F ξ)
    (hcen : ∀ ξ (s : Finset C), s.Nonempty → (↑s : Set C) ⊆ F ξ → ∃ d, ∀ c ∈ s, d ≤ c) :
    ForcedCenteredIdeal R κ (Points κ) (G.toLiftHom 𝒯.crit 𝒯.critRep 𝒯.critRep_avoids).null :=
  G.forcedCentered _ _ _ F hcov hcen

/-- BZ's `Factor` for towers: a monotone map from `T` to `j(P)` below the master
conditions `j(π c)` and onto a dense cone. -/
structure TowerFactor (R : Frame P) (T : Frame C) (𝒯 : Tower κ l) (π : C → P) where
  map : C → Rep l P
  mono : ∀ {c d}, T.le d c → 𝒯.Below R (map d) (map c)
  master : ∀ c γ, 𝒯.Below R (map c) (γ, fun _ => π c)
  refine : ∀ c w, 𝒯.Below R w (map c) → ∃ d, T.le d c ∧ 𝒯.Below R (map d) w

/-- The conclusion of Eskew's Lemma 2.9: the tower embedding lifts through `R` in the
extension by `T`. Eskew builds the second generic inside `V[Ĝ]`, so this is a `TowerLift`,
not a `TowerFactor` (which would make `T` add it). Proving it from `(κ,λ)`-niceness is WP-A
item T2 (d); `IterLift.lift` (module `TowerIter`) does the two-step part. -/
def E29 (R : Frame P) (T : Frame C) (𝒯 : Tower κ l) (π : C → P) : Prop :=
  Nonempty (TowerLift R T 𝒯 π)

namespace TowerFactor

variable {𝒯 : Tower κ l} {π : C → P} (F : TowerFactor R T 𝒯 π)

/-- `w` is accepted below `c` when the image of some stronger condition is below `w`. -/
def value (w : Rep l P) : Truth T :=
  close T (fun c => 𝒯.Below R (F.map c) w)

theorem own (c : C) {w : Rep l P} (h : 𝒯.Below R (F.map c) w) : (F.value w).holds c :=
  fun d hd => ⟨d, T.refl d, (𝒯.order R).trans (F.mono hd) h⟩

/-- Meet every dense set of `M` by refining pointwise at a stage and pulling back. -/
def lift : TowerLift R T 𝒯 π where
  accepts := F.value
  contains c γ := F.own c (F.master c γ)
  directed := by
    intro c u v ha hb
    obtain ⟨d, hd, hu⟩ := ha c (T.refl c)
    obtain ⟨z, hz, hv⟩ := hb d hd
    exact ⟨z, T.trans hz hd, F.map z, F.own z ((𝒯.order R).refl _),
      (𝒯.order R).trans (F.mono hz) hu, hv⟩
  generic := by
    intro γ A h c
    let u := F.map c
    let m := max γ u.1
    choose f hf hA using fun x : Set (Points l) => h (x ∩ Iio γ) (u.at x)
    let w : Rep l P := (m, f)
    have hw : 𝒯.Below R w u := by
      refine Tower.Below.of (ε := m) (by stage_le) (Eventually.of_forall fun x => ?_)
      have := hf (x ∩ Iio m)
      rwa [Rep.at_inter u (le_max_right _ _)] at this
    obtain ⟨d, hd, hd'⟩ := F.refine c w hw
    refine ⟨d, hd, w, F.own d hd', ?_⟩
    have hm : max γ w.1 = m := max_eq_right (le_max_left _ _)
    rw [hm]
    refine Eventually.of_forall fun x => ?_
    have := hA (x ∩ Iio m)
    rwa [inter_Iio_inter_Iio (le_max_left _ _)] at this

end TowerFactor

end ForcingToolkit.BV
