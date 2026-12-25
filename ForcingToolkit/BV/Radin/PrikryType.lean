/-
Copyright (c) 2026 Javi Lopez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Prikry-type forcing notions, abstractly

A *Prikry-type* forcing is a preorder `(P, ≤)` (with `q ≤ p` meaning that `q` is stronger)
together with a second preorder `≤*`, the *direct extension* order, contained in `≤`.
Open sets of conditions play the role of sentences: an open (lower) set `D` stands for the
sentence "the generic filter meets `D`". A condition forces it iff `D` is dense below it, and
forces its negation iff no extension lies in `D`. So a condition *decides* `D` if `D` is dense
below it or has no point below it. (Asking for `q ∈ D` instead would be too strong: in Prikry
forcing no direct extension of `(∅, A)` lies in the open set of conditions with a nonempty stem,
although that set is dense.) For a regular open `D` (a truth value) deciding is `q ∈ D ∨ q ∈ ¬D`.

## Main definitions

* `ForcingToolkit.Prikry.PrikryType`: the direct-extension order on a forcing preorder.
* `ForcingToolkit.Prikry.DenseBelow D q`: every extension of `q` has an extension in `D`.
* `ForcingToolkit.Prikry.Decides D q`: `D` is dense below `q`, or no extension of `q` lies in `D`.
* `ForcingToolkit.Prikry.PrikryAt p`: every open set is decided by a direct extension of `p`.
* `ForcingToolkit.Prikry.DecisiveAt κ p`: every family of fewer than `κ` open sets is decided by
  a single direct extension of `p`.
* `ForcingToolkit.Prikry.Direct P`, `ForcingToolkit.Prikry.DCone p`: the direct order as a
  preorder in its own right, and the direct cone below `p`.

## Main results

* `Decides.of_le`: deciding an open set passes to stronger conditions.
* `PrikryAt.decides_two`, `PrikryAt.decides_finset`: finitely many open sets at once.
* `Decides.mem_of_regular`: for a regular open set, deciding is membership in it or in its
  negation; with BZ truth values this gives "no new subsets" (E, Cor. 6.7) in
  `ForcingToolkit/BV/Radin/Bridge.lean`.
* `DecisiveAt.reduce_prod`: the version over a small product factor `S`: one direct extension of
  `p` decides every section `{r | (r, s) ∈ D i}` at once.
* `prikryAt_prod`: the product of a Prikry factor (at `s`) and a decisive Prikry factor (at `r`)
  has the Prikry property at `(s, r)`. This is the factorisation step in the Prikry property of
  Radin forcing (Cummings, TAMS 329 (1992), §3; Eskew, JML 2020, Thm. 6.5).
* `prikryAt_of_retract`: the Prikry property transfers along a monotone retraction, which is how a
  cone factors as a product.

## Search record (25 Dec 2026)

Searched before writing (all at the pins of `LEAN-PIECES-PLAN.md`): Mathlib `fc4f59e` (`Order`,
`SetTheory`), google-deepmind/formal-papers PaperLib `73c76b4` (`PaperLib/SetTheory/Forcing/*`:
`Basic`, `Closure`, `ChainCondition`, `ForcingRelation`; it has `Forcing.Compat`, `IsDense`,
`IsClosedBelow`, `IsDistributiveBelow`, no direct-extension order), xccElephant/zfc-forcing-lean
`4839a99` (`Erdos623/Prikry/Prikry.lean`: Prikry forcing itself, inside a model `M ⊨ ZFC`, with
`prikry_lemma` for that one poset; no abstract Prikry-type notion), SerafimBatzoglou/supercompact-galvin
`e1705c5` (no Prikry), DRMacIver/topology-by-example `bc1c08a` (`TowerQSet`: Mathias–Prikry only),
TauCeti `a95df79` (`SetTheory/Forcing/*`: no Prikry). GitHub code search (language Lean):
"Prikry property" 0 hits, "PrikryProperty" 0, "direct extension" 0 relevant, "Prikry" 38 hits, none
abstract. Nothing found, so this module is new.
-/

@[expose] public section

namespace ForcingToolkit.Prikry

universe u v

open Cardinal

/-- The direct-extension order of a Prikry-type forcing: a preorder `dle` contained in `≤`.
`dle q p` (written `q ≤* p`) means that `q` is a direct extension of `p`. -/
class PrikryType (P : Type u) [Preorder P] where
  /-- `dle q p`: `q` is a direct extension of `p`. -/
  dle : P → P → Prop
  dle_refl : ∀ p, dle p p
  dle_trans : ∀ {p q r}, dle p q → dle q r → dle p r
  le_of_dle : ∀ {q p}, dle q p → q ≤ p

@[inherit_doc] scoped infix:50 " ≤* " => PrikryType.dle

variable {P : Type u} [Preorder P]

/-- `D` is dense below `q`: every extension of `q` has an extension in `D`. For an open `D` this
says that `q` forces the generic filter to meet `D`. -/
def DenseBelow (D : Set P) (q : P) : Prop :=
  ∀ r ≤ q, ∃ s ≤ r, s ∈ D

/-- `q` decides the open set `D`: either `D` is dense below `q` (`q` forces the generic to meet
`D`), or no extension of `q` lies in `D` (`q` forces it to miss `D`). -/
def Decides (D : Set P) (q : P) : Prop :=
  DenseBelow D q ∨ ∀ r ≤ q, r ∉ D

/-- The conditions with no extension in `D` ("forcing the negation of `D`"). -/
def NotD (D : Set P) : Set P :=
  {q | ∀ r ≤ q, r ∉ D}

theorem isLowerSet_notD (D : Set P) : IsLowerSet (NotD D) :=
  fun _ _ hba ha r hr => ha r (hr.trans hba)

theorem DenseBelow.of_le {D : Set P} {p q : P} (hp : DenseBelow D p) (hqp : q ≤ p) :
    DenseBelow D q := fun r hr => hp r (hr.trans hqp)

theorem DenseBelow.of_mem {D : Set P} (hD : IsLowerSet D) {q : P} (hq : q ∈ D) :
    DenseBelow D q := fun r hr => ⟨r, le_rfl, hD hr hq⟩

theorem Decides.of_mem {D : Set P} (hD : IsLowerSet D) {q : P} (hq : q ∈ D) : Decides D q :=
  Or.inl (DenseBelow.of_mem hD hq)

/-- Deciding an open set passes to stronger conditions. -/
theorem Decides.of_le {D : Set P} {p q : P} (hp : Decides D p) (hqp : q ≤ p) : Decides D q := by
  rcases hp with hp | hp
  · exact Or.inl (hp.of_le hqp)
  · exact Or.inr fun r hr => hp r (hr.trans hqp)

/-- For a regular open set `D` (one containing every condition below which it is dense), a
condition deciding `D` lies in `D` or has no extension in it. -/
theorem Decides.mem_of_regular {D : Set P} (hreg : ∀ q, DenseBelow D q → q ∈ D) {q : P}
    (hq : Decides D q) : q ∈ D ∨ ∀ r ≤ q, r ∉ D :=
  hq.imp (hreg q) id

/-- A condition deciding the open set `D` also decides `NotD D`. -/
theorem Decides.notD {D : Set P} {q : P} (hq : Decides D q) : Decides (NotD D) q := by
  rcases hq with hq | hq
  · refine Or.inr fun r hr hr' => ?_
    obtain ⟨s, hs, hsD⟩ := hq r hr
    exact hr' s hs hsD
  · exact Or.inl (DenseBelow.of_mem (isLowerSet_notD D) hq)

variable [PrikryType P]

/-- The Prikry property at `p`: every open set is decided by a direct extension of `p`. -/
def PrikryAt (p : P) : Prop :=
  ∀ D : Set P, IsLowerSet D → ∃ q, q ≤* p ∧ Decides D q

/-- The Prikry property: every open set is decided by a direct extension of every condition. -/
def PrikryProperty (P : Type u) [Preorder P] [PrikryType P] : Prop :=
  ∀ p : P, PrikryAt p

/-- Decisiveness at `p` below `κ`: every family of fewer than `κ` open sets, indexed by a type in
the universe of `P`, is decided by a single direct extension of `p`. -/
def DecisiveAt (κ : Cardinal.{u}) (p : P) : Prop :=
  ∀ {I : Type u}, #I < κ → ∀ D : I → Set P, (∀ i, IsLowerSet (D i)) →
    ∃ q, q ≤* p ∧ ∀ i, Decides (D i) q

theorem dle_refl' (p : P) : p ≤* p := PrikryType.dle_refl p

theorem dle_trans' {p q r : P} (h₁ : p ≤* q) (h₂ : q ≤* r) : p ≤* r := PrikryType.dle_trans h₁ h₂

theorem le_of_dle' {p q : P} (h : q ≤* p) : q ≤ p := PrikryType.le_of_dle h

/-- Two open sets are decided by one direct extension of `p`, if the Prikry property holds at
`p` and at its direct extensions. -/
theorem PrikryAt.decides_two {p : P} (hp : PrikryAt p) (hp' : ∀ p', p' ≤* p → PrikryAt p')
    {D E : Set P} (hD : IsLowerSet D) (hE : IsLowerSet E) :
    ∃ q, q ≤* p ∧ Decides D q ∧ Decides E q := by
  obtain ⟨q₁, hq₁, hD₁⟩ := hp D hD
  obtain ⟨q₂, hq₂, hE₂⟩ := hp' q₁ hq₁ E hE
  exact ⟨q₂, dle_trans' hq₂ hq₁, hD₁.of_le (le_of_dle' hq₂), hE₂⟩

/-- Finitely many open sets are decided by one direct extension, if the Prikry property holds at
every direct extension of `p`. -/
theorem PrikryAt.decides_finset {p : P} (hp' : ∀ p', p' ≤* p → PrikryAt p') {ι : Type v}
    (s : Finset ι) (D : ι → Set P) (hD : ∀ i, IsLowerSet (D i)) :
    ∃ q, q ≤* p ∧ ∀ i ∈ s, Decides (D i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, dle_refl' p, by simp⟩
  | insert a s _ ih =>
    obtain ⟨q, hq, hqs⟩ := ih
    obtain ⟨q', hq', hq'a⟩ := hp' q hq (D a) (hD a)
    refine ⟨q', dle_trans' hq' hq, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq'a
    · exact (hqs i hi).of_le (le_of_dle' hq')

/-- Decisiveness implies the Prikry property (one set is a family of size `1 < κ`). -/
theorem DecisiveAt.prikryAt {κ : Cardinal.{u}} (hκ : 1 < κ) {p : P} (h : DecisiveAt κ p) :
    PrikryAt p := by
  intro D hD
  obtain ⟨q, hq, hdec⟩ := h (I := PUnit) (by simpa using hκ) (fun _ => D) (fun _ => hD)
  exact ⟨q, hq, hdec PUnit.unit⟩

theorem DecisiveAt.mono {κ μ : Cardinal.{u}} (hμκ : μ ≤ κ) {p : P} (h : DecisiveAt κ p) :
    DecisiveAt μ p := fun hI D hD => h (hI.trans_le hμκ) D hD

/-- **The version over a small product factor** (E, Cor. 6.7 "over a small product factor"):
if `p` is decisive below `κ` and `#(I × S) < κ`, then one direct extension `q` of `p` decides
every section `{r | (r, s) ∈ D i}` of the open sets `D i ⊆ P × S`. So below `q` the
`P`-generic adds no new `S`-name for a subset of `I` (each is coded by a ground subset of
`I × S`). -/
theorem DecisiveAt.reduce_prod {κ : Cardinal.{u}} {p : P} (h : DecisiveAt κ p)
    {S : Type u} [Preorder S] {I : Type u} (hIS : #(I × S) < κ) (D : I → Set (P × S))
    (hlow : ∀ i, IsLowerSet (D i)) :
    ∃ q, q ≤* p ∧ ∀ i s, Decides {r | (r, s) ∈ D i} q := by
  let E : I × S → Set P := fun is => {r | (r, is.2) ∈ D is.1}
  have hE : ∀ is, IsLowerSet (E is) := fun is a b hba ha =>
    hlow is.1 (Prod.mk_le_mk.mpr ⟨hba, le_rfl⟩) ha
  obtain ⟨q, hq, hdec⟩ := h hIS E hE
  exact ⟨q, hq, fun i s => hdec (i, s)⟩

/-! ### The direct order as a preorder, and direct cones -/

section DirectOrder

/-- The direct order of `P`, as a preorder in its own right (a type synonym of `P`). -/
def Direct (P : Type u) [Preorder P] [PrikryType P] : Type u := P

/-- The identity map into the direct order. -/
def toDirect (p : P) : Direct P := p

instance instPreorderDirect : Preorder (Direct P) where
  le a b := PrikryType.dle (P := P) a b
  le_refl a := PrikryType.dle_refl (P := P) a
  le_trans _ _ _ h₁ h₂ := PrikryType.dle_trans (P := P) h₁ h₂

theorem toDirect_le_toDirect {p q : P} : toDirect q ≤ toDirect p ↔ q ≤* p := Iff.rfl

/-- The direct cone below `p`: the direct extensions of `p`, ordered by `≤*`. -/
def DCone (p : P) : Type u := {q : Direct P // q ≤ toDirect p}

instance instPreorderDCone (p : P) : Preorder (DCone p) :=
  inferInstanceAs (Preorder {q : Direct P // q ≤ toDirect p})

/-- The underlying condition of an element of a direct cone. -/
def DCone.val {p : P} (q : DCone p) : P := Subtype.val q

theorem DCone.val_dle {p : P} (q : DCone p) : q.val ≤* p := q.2

theorem DCone.le_iff {p : P} {q r : DCone p} : q ≤ r ↔ q.val ≤* r.val := Iff.rfl

/-- `p` itself, as the top of its direct cone. -/
def DCone.top (p : P) : DCone p := ⟨toDirect p, le_refl _⟩

/-- The direct order below `p` is closed for chains of length `< κ`: every antitone family in the
direct cone of `p`, indexed by a well-ordered type of cardinality `< κ` (possibly empty), has a
lower bound there. This is the body of SerafimBatzoglou/supercompact-galvin's
`WeakBounds.ClosedBelow κ (DCone p)`; the bridge (`Iff.rfl`) and BZ's transfinite Baire theorem
`WeakBounds.refine_many` are used in `ForcingToolkit/BV/Radin/Bridge.lean`. -/
def DirectClosedAt (κ : Cardinal.{u}) (p : P) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I < κ →
    ∀ f : I → DCone p, Antitone f → ∃ q : DCone p, ∀ i, q ≤ f i

end DirectOrder

/-! ### Products -/

section Product

variable {Q : Type u} [Preorder Q] [PrikryType Q]

/-- The product of two Prikry-type forcings, with the coordinatewise direct order. -/
instance instPrikryTypeProd : PrikryType (Q × P) where
  dle a b := a.1 ≤* b.1 ∧ a.2 ≤* b.2
  dle_refl a := ⟨dle_refl' a.1, dle_refl' a.2⟩
  dle_trans h₁ h₂ := ⟨dle_trans' h₁.1 h₂.1, dle_trans' h₁.2 h₂.2⟩
  le_of_dle h := Prod.mk_le_mk.mpr ⟨le_of_dle' h.1, le_of_dle' h.2⟩

theorem prod_dle_iff {a b : Q × P} : a ≤* b ↔ a.1 ≤* b.1 ∧ a.2 ≤* b.2 := Iff.rfl

/-- **Prikry property of a product with a small factor.** If `Q` has the Prikry property at `s`,
and `p` is decisive for families of `#Q` open sets, then `Q × P` has the Prikry property at
`(s, p)`. (One decides "`(s', ·)` lies in `D`" for all `s' : Q` at once by a direct extension
`p*` of `p`, then decides the resulting open subset of `Q` by a direct extension of `s`.) -/
theorem prikryAt_prod {κ : Cardinal.{u}} (hQκ : #Q < κ) {s : Q} {p : P}
    (hs : PrikryAt s) (hp : DecisiveAt κ p) : PrikryAt (s, p) := by
  intro D hD
  let Dq : Q → Set P := fun s' => {r | (s', r) ∈ D}
  have hDq : ∀ s', IsLowerSet (Dq s') := fun s' a b hba ha =>
    hD (Prod.mk_le_mk.mpr ⟨le_rfl, hba⟩) ha
  obtain ⟨p', hp', hdec⟩ := hp hQκ Dq hDq
  -- `E`: the `s'` such that `p'` forces "`(s', ·)` meets `D`".
  let E : Set Q := {s' | DenseBelow (Dq s') p'}
  have hE : IsLowerSet E := fun a b hba ha r hr => by
    obtain ⟨t, ht, htD⟩ := ha r hr
    exact ⟨t, ht, hD (Prod.mk_le_mk.mpr ⟨hba, le_rfl⟩) htD⟩
  obtain ⟨s', hs', hdecE⟩ := hs E hE
  refine ⟨(s', p'), ⟨hs', hp'⟩, ?_⟩
  rcases hdecE with hin | hno
  · refine Or.inl fun r hr => ?_
    have hr' := Prod.mk_le_mk.mp (show (r.1, r.2) ≤ (s', p') from hr)
    obtain ⟨t, ht, htE⟩ := hin r.1 hr'.1
    obtain ⟨x, hx, hxD⟩ := htE r.2 hr'.2
    exact ⟨(t, x), Prod.mk_le_mk.mpr ⟨ht, hx⟩, hxD⟩
  · refine Or.inr fun r hr hrD => ?_
    have hr' := Prod.mk_le_mk.mp (show (r.1, r.2) ≤ (s', p') from hr)
    -- `r.2 ≤ p'` lies in `Dq r.1`, so `p'` decides it positively.
    have hp'r : r.1 ∈ E := by
      rcases hdec r.1 with h | h
      · exact h
      · exact absurd (show r.2 ∈ Dq r.1 from hrD) (h r.2 hr'.2)
    exact hno r.1 hr'.1 hp'r

end Product

/-! ### Transfer along retractions -/

section Retract

variable {R : Type v} [Preorder R] [PrikryType R]

/-- **Transfer of the Prikry property along a retraction.** Let `glue : P → R` be monotone and
send direct extensions of `p₀` to direct extensions of `r₀`, and let `split : R → P` satisfy, for
every `r ≤ glue q`, both `split r ≤ q` and `glue (split r) ≤ r`. Then the Prikry property at `p₀`
gives the Prikry property at `r₀`. (A cone of a Radin forcing factors this way as a product.) -/
theorem prikryAt_of_retract {p₀ : P} {r₀ : R} (hp₀ : PrikryAt p₀)
    (glue : P → R) (split : R → P)
    (hglue_mono : Monotone glue)
    (hglue_dle : ∀ q, q ≤* p₀ → glue q ≤* r₀)
    (hsplit : ∀ q, ∀ r ≤ glue q, split r ≤ q)
    (hback : ∀ q, ∀ r ≤ glue q, glue (split r) ≤ r) :
    PrikryAt r₀ := by
  intro D hD
  let D' : Set P := {q | glue q ∈ D}
  have hD' : IsLowerSet D' := fun a b hba ha => hD (hglue_mono hba) ha
  obtain ⟨q, hq, hdec⟩ := hp₀ D' hD'
  refine ⟨glue q, hglue_dle q hq, ?_⟩
  rcases hdec with hin | hno
  · refine Or.inl fun r hr => ?_
    obtain ⟨q', hq', hq'D⟩ := hin (split r) (hsplit q r hr)
    exact ⟨glue q', (hglue_mono hq').trans (hback q r hr), hq'D⟩
  · refine Or.inr fun r hr hrD => hno (split r) (hsplit q r hr) ?_
    exact hD (hback q r hr) hrD

end Retract

end ForcingToolkit.Prikry
