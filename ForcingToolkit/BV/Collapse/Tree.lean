module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.List.Infix
public import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# The Foreman–Laver tree of collapses `R(m,l)`

This module formalises Definition 4.1 of Javi Lopez, *Chromatic interpolation from a huge
cardinal* (Erdős problem #739, paper v2, `Javilop/erdos-739-chromatic-interpolation@fc32105`),
a variant of the collapse `R(κ,λ)` of Foreman and Laver (*Some downwards transfer properties
for ℵ₂*, Adv. Math. 67 (1988)), together with the combinatorial core of its Lemma 4.2.

For infinite regular `m` and inaccessible `l > m`, the root of the tree has label `m`.
At a node `s` with label `a` there are

* a child `s⁀(b,i)` for each regular `a < b < l` and `i < a`, with label `b`;
* terminal positions `(s,b,i,ξ)` for each regular `a ≤ b < l` and `i, ξ < a`, with values in `b`.

A condition is a partial assignment to terminal positions such that at every node with label
`a` the number of specified positions there, and the number of children having a specified
position in their subtree, are `< a`. Stronger conditions are larger assignments (they are
smaller in the order, as in the forcing convention of the paper).

## Representation

Everything lives in a fixed universe `u`, so that `R(m,l) : Type u` can be used with the forcing
libraries (PaperLib's `HasChainCondition P κ`, Batzoglou's `Frame P`), which require the poset and
the cardinal to share a universe. Ordinals below `l` are coded by `l.ord.ToType`; `ord x` is the
ordinal coded by `x`. A node is the list of its steps `(b,i)`, newest step first, so that the
subtree at `s` consists of the nodes having `s` as a suffix.

## Search record (reuse first; 25 Dec 2026)

Not found as a reusable statement in:

* **Mathlib** (`fc4f59e`, Lean 4.36.0): has clubs, stationary sets and Fodor's lemma
  (`exists_isStationary_preimage_singleton`, used below) and regular-cardinal union bounds
  (`card_iUnion_lt_iff_forall_of_isRegular`, used below); no forcing posets.
* **SerafimBatzoglou/supercompact-galvin** (`e1705c5`): `WeakBounds.Col` (a single Lévy-type
  factor `Col(t,L)` with `col_closed`), `WeakBounds.Binary`, Easton supports; no tree of
  collapses, no Mahlo chain-condition argument.
* **google-deepmind/formal-papers** PaperLib (`73c76b4`): `Forcing.HasChainCondition`,
  `Forcing.IsDirectedClosedBelow`, `Cardinal.IsMahlo` (used by the adapter module),
  `Forcing/CohenCollapse.lean`; no Foreman–Laver collapse.
* **xccElephant/zfc-forcing-lean** (`4839a99`): Lévy collapse `levyBasePoset` and Koepke
  homogeneity, over countable transitive models; no tree of collapses.
* **lanxinge/YesMetaZFC** (`fdf328e`): `Model/Forcing/Collapse/AbsorptionProduct.lean` is an
  absorption argument for Lévy collapses (template for Lemma 4.3 only).
* **GitHub code search** (`gh search code --language lean`, 25 Dec 2026): `Foreman Laver`,
  `Shioya`, `absorption collapse`, `term forcing projection`, `Kunen collapse`,
  `Silver collapse`, `Mahlo antichain`, `Mahlo chain condition`, `Levy collapse Mahlo`,
  `kappa-centered`, `pressing down antichain`, `IsStationary antichain`: 0 hits;
  `collapse tree`: 1 unrelated hit (list sorting); `Easton support iteration`,
  `reverse Easton`: only BZ; `centered forcing`: σ-centered posets in
  DRMacIver/topology-by-example and unrelated analysis files.

## Main declarations

* `Cond m l` : the conditions of `R(m,l)`, a partial order.
* `Cond.iUnion` : unions of fewer than `m` pairwise agreeing conditions (directed infima).
* `Cond.compat_iff_agree` : two conditions are compatible iff they agree on common positions.
* `Cond.card_dom_lt` : the level count (a condition has fewer than `κ` positions of label `< κ`,
  for every regular uncountable `κ`).
-/

@[expose] public section

noncomputable section

open Cardinal Ordinal Set

universe u

namespace ForcingToolkit.BV.Collapse

/-! ### Ordinal coordinates -/

/-- The ordinal coded by an element of `o.ToType`. -/
abbrev ord {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} := (Ordinal.ToType.mk.symm x).1

theorem ord_lt {o : Ordinal.{u}} (x : o.ToType) : ord x < o := (Ordinal.ToType.mk.symm x).2

theorem ord_injective {o : Ordinal.{u}} : Function.Injective (ord (o := o)) := fun _ _ h =>
  Ordinal.ToType.mk.symm.injective (Subtype.ext h)

theorem ord_lt_ord {o : Ordinal.{u}} {x y : o.ToType} : ord x < ord y ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem ord_le_ord {o : Ordinal.{u}} {x y : o.ToType} : ord x ≤ ord y ↔ x ≤ y :=
  Ordinal.ToType.mk.symm.le_iff_le

/-- The element of `o.ToType` coding an ordinal `α < o`. -/
def toCoord {o : Ordinal.{u}} (α : Ordinal.{u}) (h : α < o) : o.ToType :=
  Ordinal.ToType.mk ⟨α, h⟩

@[simp] theorem ord_toCoord {o : Ordinal.{u}} (α : Ordinal.{u}) (h : α < o) :
    ord (toCoord α h) = α := by
  simp [toCoord, ord]

/-- At most `β.card` coordinates code ordinals below `β`. -/
theorem mk_ord_lt_le {o : Ordinal.{u}} (β : Ordinal.{u}) :
    #{x : o.ToType // ord x < β} ≤ β.card := by
  have hf : Function.Injective
      (fun x : {x : o.ToType // ord x < β} => (toCoord (ord x.1) x.2 : β.ToType)) := by
    intro x y h
    have h' := congrArg ord h
    simp only [ord_toCoord] at h'
    exact Subtype.ext (ord_injective h')
  simpa using Cardinal.mk_le_of_injective hf

/-! ### Labels -/

/-- `α` is the initial ordinal of a regular cardinal. -/
def RegLabel (α : Ordinal.{u}) : Prop := α.card.ord = α ∧ α.card.IsRegular

theorem regLabel_ord {c : Cardinal.{u}} (h : c.IsRegular) : RegLabel c.ord :=
  ⟨by simp, by simpa using h⟩

/-! ### The tree -/

variable (m l : Cardinal.{u})

/-- Coordinates: ordinals below `l`, coded in universe `u`. -/
abbrev Coord := l.ord.ToType

/-- A node is the list of its steps `(b,i)` (label `b`, copy index `i`), newest step first. -/
abbrev Node := List (Coord l × Coord l)

/-- The label of a node: `m` at the root and `b` at `s⁀(b,i)`. -/
def lab : Node l → Ordinal.{u}
  | [] => m.ord
  | (b, _) :: _ => ord b

/-- Validity of a node: each step `(b,i)` from a node of label `a` has `a < b`, `b` regular
(automatically `b < l`) and `i < a`. -/
def ValidNode : Node l → Prop
  | [] => True
  | (b, i) :: s => ValidNode s ∧ lab m l s < ord b ∧ RegLabel (ord b) ∧ ord i < lab m l s

/-- Terminal positions `(s,b,i,ξ)` of `R(m,l)`. -/
@[ext]
structure Pos where
  /-- the node `s` -/
  node : Node l
  /-- the label `b` of the terminal type, with values in `b` -/
  b : Coord l
  /-- the copy index `i` of the factor `Col(a,b)` at `s` -/
  i : Coord l
  /-- the argument `ξ < a` -/
  ξ : Coord l
  valid : ValidNode m l node
  lab_le : lab m l node ≤ ord b
  reg : RegLabel (ord b)
  i_lt : ord i < lab m l node
  ξ_lt : ord ξ < lab m l node

/-- A node is *used* by an assignment if some specified position lies in its subtree. -/
def Used (f : Pos m l → Option (Coord l)) (s : Node l) : Prop :=
  ∃ x : Pos m l, f x ≠ none ∧ s <:+ x.node

/-- Conditions of `R(m,l)`. -/
@[ext]
structure Cond where
  /-- the partial assignment -/
  val : Pos m l → Option (Coord l)
  val_lt : ∀ x v, val x = some v → ord v < ord x.b
  /-- fewer than `a` positions are specified at a node of label `a` -/
  here : ∀ s, ValidNode m l s → #{x : Pos m l // x.node = s ∧ val x ≠ none} < (lab m l s).card
  /-- fewer than `a` children of a node of label `a` are used -/
  child : ∀ s, ValidNode m l s → #{c : Coord l × Coord l // Used m l val (c :: s)} < (lab m l s).card

variable {m l}

/-! ### Nodes -/

theorem ValidNode.tail {c : Coord l × Coord l} {s : Node l} (h : ValidNode m l (c :: s)) :
    ValidNode m l s := h.1

theorem ValidNode.of_suffix {s t : Node l} (ht : ValidNode m l t) (h : s <:+ t) :
    ValidNode m l s := by
  induction t with
  | nil => rw [List.suffix_nil.mp h]; trivial
  | cons c t ih =>
    rcases List.suffix_cons_iff.mp h with h | h
    · rwa [h]
    · exact ih ht.tail h

theorem lab_cons (c : Coord l × Coord l) (s : Node l) : lab m l (c :: s) = ord c.1 := rfl

theorem lab_lt_cons {c : Coord l × Coord l} {s : Node l} (h : ValidNode m l (c :: s)) :
    lab m l s < lab m l (c :: s) := h.2.1

theorem lab_mono {s t : Node l} (ht : ValidNode m l t) (h : s <:+ t) : lab m l s ≤ lab m l t := by
  induction t with
  | nil => rw [List.suffix_nil.mp h]
  | cons c t ih =>
    rcases List.suffix_cons_iff.mp h with h | h
    · rw [h]
    · exact (ih ht.tail h).trans (lab_lt_cons ht).le

theorem ord_le_lab {s : Node l} (h : ValidNode m l s) : m.ord ≤ lab m l s :=
  lab_mono (s := []) h List.nil_suffix

theorem le_card_lab {s : Node l} (h : ValidNode m l s) : m ≤ (lab m l s).card := by
  simpa using Ordinal.card_le_card (ord_le_lab h)

theorem regLabel_lab (hm : m.IsRegular) {s : Node l} (h : ValidNode m l s) :
    RegLabel (lab m l s) := by
  cases s with
  | nil => exact regLabel_ord hm
  | cons c s => exact h.2.2.1

theorem isRegular_card_lab (hm : m.IsRegular) {s : Node l} (h : ValidNode m l s) :
    (lab m l s).card.IsRegular := (regLabel_lab hm h).2

theorem aleph0_le_card_lab (hm : m.IsRegular) {s : Node l} (h : ValidNode m l s) :
    ℵ₀ ≤ (lab m l s).card := hm.aleph0_le.trans (le_card_lab h)

theorem lab_lt (hml : m < l) {s : Node l} : lab m l s < l.ord := by
  cases s with
  | nil => exact Cardinal.ord_lt_ord.mpr hml
  | cons c s => exact ord_lt _

namespace Pos

variable (x : Pos m l)

theorem lab_le_of_suffix {s : Node l} (h : s <:+ x.node) : lab m l s ≤ ord x.b :=
  (lab_mono x.valid h).trans x.lab_le

end Pos

/-! ### The order -/

namespace Cond

/-- Stronger conditions extend weaker ones (`q ≤ p` iff `q` extends `p`). -/
instance : PartialOrder (Cond m l) where
  le q p := ∀ x v, p.val x = some v → q.val x = some v
  le_refl _ _ _ h := h
  le_trans _ _ _ hab hbc x v h := hab x v (hbc x v h)
  le_antisymm p q hpq hqp := by
    ext1
    funext x
    cases hp : p.val x with
    | none =>
      cases hq : q.val x with
      | none => rfl
      | some w => rw [hpq x w hq] at hp; cases hp
    | some v => exact (hqp x v hp).symm

theorem le_def {p q : Cond m l} : q ≤ p ↔ ∀ x v, p.val x = some v → q.val x = some v := Iff.rfl

/-- The domain of a condition. -/
def dom (p : Cond m l) : Set (Pos m l) := {x | p.val x ≠ none}

theorem dom_mono {p q : Cond m l} (h : q ≤ p) : p.dom ⊆ q.dom := by
  intro x hx
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hx
  simp [dom, h x v hv]

/-- The empty condition. -/
def top (hm : ℵ₀ ≤ m) : Cond m l where
  val _ := none
  val_lt _ _ h := by cases h
  here s hs := by
    have : IsEmpty {x : Pos m l // x.node = s ∧ (none : Option (Coord l)) ≠ none} :=
      ⟨fun x => x.2.2 rfl⟩
    rw [Cardinal.mk_eq_zero]
    exact (aleph0_pos.trans_le (hm.trans (le_card_lab hs)))
  child s hs := by
    have : IsEmpty {c : Coord l × Coord l // Used m l (fun _ => none) (c :: s)} :=
      ⟨fun c => by obtain ⟨x, hx, _⟩ := c.2; exact hx rfl⟩
    rw [Cardinal.mk_eq_zero]
    exact (aleph0_pos.trans_le (hm.trans (le_card_lab hs)))

theorem le_top (hm : ℵ₀ ≤ m) (p : Cond m l) : p ≤ top hm := fun _ _ h => by cases h

instance [Fact (ℵ₀ ≤ m)] : OrderTop (Cond m l) where
  top := top Fact.out
  le_top := le_top Fact.out

/-! ### Agreement and unions -/

/-- Two conditions agree if they have equal values at common positions. -/
def Agree (p q : Cond m l) : Prop := ∀ x v w, p.val x = some v → q.val x = some w → v = w

theorem Agree.symm {p q : Cond m l} (h : Agree p q) : Agree q p :=
  fun x v w hv hw => (h x w v hw hv).symm

theorem agree_of_le {p q r : Cond m l} (hp : r ≤ p) (hq : r ≤ q) : Agree p q := by
  intro x v w hv hw
  have h1 := hp x v hv
  rw [hq x w hw] at h1
  exact (Option.some_injective _ h1).symm

open Classical in
/-- The union of a family of partial assignments. -/
def unionVal {ι : Type*} (p : ι → Cond m l) (x : Pos m l) : Option (Coord l) :=
  if h : ∃ i, (p i).val x ≠ none then (p h.choose).val x else none

theorem unionVal_eq_some {ι : Type*} {p : ι → Cond m l} (hag : ∀ i j, Agree (p i) (p j))
    {x : Pos m l} {v : Coord l} : unionVal p x = some v ↔ ∃ i, (p i).val x = some v := by
  unfold unionVal
  constructor
  · intro h
    split_ifs at h with h'
    · exact ⟨_, h⟩
  · rintro ⟨i, hi⟩
    have h' : ∃ i, (p i).val x ≠ none := ⟨i, by simp [hi]⟩
    rw [dite_eq_left h']
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h'.choose_spec
    rw [hw, hag _ i x w v hw hi]

theorem unionVal_ne_none {ι : Type*} {p : ι → Cond m l} {x : Pos m l}
    (h : unionVal p x ≠ none) : ∃ i, (p i).val x ≠ none := by
  unfold unionVal at h
  split_ifs at h with h'
  · exact h'
  · exact (h rfl).elim

/-- The union of fewer than `m` pairwise agreeing conditions is a condition. -/
def iUnion (hm : m.IsRegular) {ι : Type u} (hι : #ι < m) (p : ι → Cond m l)
    (hag : ∀ i j, Agree (p i) (p j)) : Cond m l where
  val := unionVal p
  val_lt x v h := by
    obtain ⟨i, hi⟩ := (unionVal_eq_some hag).mp h
    exact (p i).val_lt x v hi
  here s hs := by
    have hreg := isRegular_card_lab hm hs
    have hle : #{x : Pos m l // x.node = s ∧ unionVal p x ≠ none} ≤
        #(⋃ i, {x : Pos m l | x.node = s ∧ (p i).val x ≠ none}) := by
      refine Cardinal.mk_subtype_mono fun x hx => ?_
      obtain ⟨i, hi⟩ := unionVal_ne_none hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
    refine hle.trans_lt ((card_iUnion_lt_iff_forall_of_isRegular hreg
      (hι.trans_le (le_card_lab hs))).mpr fun i => ?_)
    exact (p i).here s hs
  child s hs := by
    have hreg := isRegular_card_lab hm hs
    have hle : #{c : Coord l × Coord l // Used m l (unionVal p) (c :: s)} ≤
        #(⋃ i, {c : Coord l × Coord l | Used m l (p i).val (c :: s)}) := by
      refine Cardinal.mk_subtype_mono fun c hc => ?_
      obtain ⟨x, hx, hs⟩ := hc
      obtain ⟨i, hi⟩ := unionVal_ne_none hx
      exact mem_iUnion.mpr ⟨i, x, hi, hs⟩
    refine hle.trans_lt ((card_iUnion_lt_iff_forall_of_isRegular hreg
      (hι.trans_le (le_card_lab hs))).mpr fun i => ?_)
    exact (p i).child s hs

section iUnion

variable (hm : m.IsRegular) {ι : Type u} (hι : #ι < m) (p : ι → Cond m l)
  (hag : ∀ i j, Agree (p i) (p j))

theorem iUnion_val_eq_some {x : Pos m l} {v : Coord l} :
    (iUnion hm hι p hag).val x = some v ↔ ∃ i, (p i).val x = some v :=
  unionVal_eq_some hag

theorem iUnion_le (i : ι) : iUnion hm hι p hag ≤ p i :=
  fun _ _ h => (iUnion_val_eq_some hm hι p hag).mpr ⟨i, h⟩

theorem le_iUnion {r : Cond m l} (h : ∀ i, r ≤ p i) : r ≤ iUnion hm hι p hag := by
  intro x v hv
  obtain ⟨i, hi⟩ := (iUnion_val_eq_some hm hι p hag).mp hv
  exact h i x v hi

theorem isGLB_iUnion : IsGLB (range p) (iUnion hm hι p hag) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact iUnion_le hm hι p hag i,
   fun r hr => le_iUnion hm hι p hag fun i => hr ⟨i, rfl⟩⟩

end iUnion

/-- The union of two agreeing conditions. -/
def union (hm : m.IsRegular) (p q : Cond m l) (h : Agree p q) : Cond m l :=
  iUnion hm (ι := ULift.{u} Bool)
    ((lt_aleph0_of_finite _).trans_le hm.aleph0_le)
    (fun b => if b.down then p else q)
    (by
      rintro ⟨i⟩ ⟨j⟩
      cases i <;> cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact fun x v w hv hw => Option.some_injective _ (hv.symm.trans hw)
      · exact h.symm
      · exact h
      · exact fun x v w hv hw => Option.some_injective _ (hv.symm.trans hw))

theorem union_val_eq_some (hm : m.IsRegular) {p q : Cond m l} (h : Agree p q) {x : Pos m l}
    {v : Coord l} : (union hm p q h).val x = some v ↔ p.val x = some v ∨ q.val x = some v := by
  unfold union
  rw [iUnion_val_eq_some]
  constructor
  · rintro ⟨⟨i⟩, hi⟩
    cases i
    · exact Or.inr (by simpa using hi)
    · exact Or.inl (by simpa using hi)
  · rintro (hp | hq)
    · exact ⟨⟨true⟩, by simpa using hp⟩
    · exact ⟨⟨false⟩, by simpa using hq⟩

theorem union_le_left (hm : m.IsRegular) {p q : Cond m l} (h : Agree p q) :
    union hm p q h ≤ p := fun _ _ hv => (union_val_eq_some hm h).mpr (Or.inl hv)

theorem union_le_right (hm : m.IsRegular) {p q : Cond m l} (h : Agree p q) :
    union hm p q h ≤ q := fun _ _ hv => (union_val_eq_some hm h).mpr (Or.inr hv)

/-- Compatibility (common strengthening) in `R(m,l)`. -/
def Compat (p q : Cond m l) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- Two conditions are compatible iff they agree on common positions. -/
theorem compat_iff_agree (hm : m.IsRegular) {p q : Cond m l} : Compat p q ↔ Agree p q :=
  ⟨fun ⟨_, hp, hq⟩ => agree_of_le hp hq,
   fun h => ⟨union hm p q h, union_le_left hm h, union_le_right hm h⟩⟩

/-- Directed infima for families of size `< m` (paper, Lemma 4.2): every family of fewer than `m`
conditions which is directed downwards (indeed, pairwise compatible) has a greatest lower bound. -/
theorem exists_isGLB_of_pairwise_compat (hm : m.IsRegular) (D : Set (Cond m l)) (hD : #D < m)
    (hc : ∀ p ∈ D, ∀ q ∈ D, Compat p q) : ∃ r, IsGLB D r := by
  refine ⟨iUnion hm hD (fun p : D => p.1) (fun i j => (compat_iff_agree hm).mp (hc _ i.2 _ j.2)),
    ?_⟩
  simpa using isGLB_iUnion hm hD (fun p : D => p.1)
    (fun i j => (compat_iff_agree hm).mp (hc _ i.2 _ j.2))

/-- Directed closure in the form of PaperLib's `Forcing.IsDirectedClosedBelow`. -/
theorem exists_lowerBound_directed (hm : m.IsRegular) {D : Set (Cond m l)}
    (hdir : DirectedOn (· ≥ ·) D) (hD : #D < m) : ∃ q, ∀ d ∈ D, q ≤ d := by
  obtain ⟨r, hr⟩ := exists_isGLB_of_pairwise_compat hm D hD fun p hp q hq => by
    obtain ⟨z, _, hzp, hzq⟩ := hdir p hp q hq
    exact ⟨z, hzp, hzq⟩
  exact ⟨r, fun d hd => hr.1 hd⟩

/-! ### The level count -/

section LevelCount

variable (p : Cond m l)

/-- Used nodes of `p` at depth `n` with label below `γ`. -/
def usedAt (γ : Ordinal.{u}) (n : ℕ) : Set (Node l) :=
  {s | s.length = n ∧ ValidNode m l s ∧ Used m l p.val s ∧ lab m l s < γ}

theorem card_usedAt_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (n : ℕ) :
    #(p.usedAt κ.ord n) < κ := by
  induction n with
  | zero =>
    have hsub : p.usedAt κ.ord 0 ⊆ {[]} := fun s hs => List.eq_nil_of_length_eq_zero hs.1
    exact (mk_le_mk_of_subset hsub).trans_lt
      (by simpa using one_lt_aleph0.trans_le hκ.aleph0_le)
  | succ n ih =>
    have hsub : p.usedAt κ.ord (n + 1) ⊆
        ⋃ s ∈ p.usedAt κ.ord n, (fun c => c :: s) '' {c | Used m l p.val (c :: s)} := by
      intro t ht
      obtain ⟨hlen, hv, hu, hlab⟩ := ht
      cases t with
      | nil => simp at hlen
      | cons c s =>
        refine mem_biUnion (x := s) ⟨by simpa using hlen, hv.tail, ?_, ?_⟩ ⟨c, hu, rfl⟩
        · obtain ⟨x, hx, hs⟩ := hu
          exact ⟨x, hx, (List.suffix_cons c s).trans hs⟩
        · exact (lab_lt_cons hv).trans hlab
    refine (mk_le_mk_of_subset hsub).trans_lt
      ((card_biUnion_lt_iff_forall_of_isRegular hκ ih).mpr fun s hs => ?_)
    exact mk_image_le.trans_lt ((p.child s hs.2.1).trans (Cardinal.lt_ord.mp hs.2.2.2))

theorem card_used_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    #{s : Node l | ValidNode m l s ∧ Used m l p.val s ∧ lab m l s < κ.ord} < κ := by
  have hsub : {s : Node l | ValidNode m l s ∧ Used m l p.val s ∧ lab m l s < κ.ord} ⊆
      ⋃ n : ULift.{u} ℕ, p.usedAt κ.ord n.down :=
    fun s hs => mem_iUnion.mpr ⟨⟨s.length⟩, rfl, hs⟩
  refine (mk_le_mk_of_subset hsub).trans_lt
    ((card_iUnion_lt_iff_forall_of_isRegular hκ (by simpa using hκ0)).mpr fun n => ?_)
  exact p.card_usedAt_lt hκ n.down

/-- **Level count** (paper, proof of Lemma 4.2): for every regular uncountable `κ`, a condition
specifies fewer than `κ` positions of terminal label `< κ`. -/
theorem card_dom_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    #{x : Pos m l | p.val x ≠ none ∧ ord x.b < κ.ord} < κ := by
  have hsub : {x : Pos m l | p.val x ≠ none ∧ ord x.b < κ.ord} ⊆
      ⋃ s ∈ {s : Node l | ValidNode m l s ∧ Used m l p.val s ∧ lab m l s < κ.ord},
        {x : Pos m l | x.node = s ∧ p.val x ≠ none} := by
    intro x hx
    exact mem_biUnion (x := x.node)
      ⟨x.valid, ⟨x, hx.1, List.suffix_refl _⟩, x.lab_le.trans_lt hx.2⟩ ⟨rfl, hx.1⟩
  refine (mk_le_mk_of_subset hsub).trans_lt
    ((card_biUnion_lt_iff_forall_of_isRegular hκ (p.card_used_lt hκ hκ0)).mpr fun s hs => ?_)
  exact (p.here s hs.1).trans (Cardinal.lt_ord.mp hs.2.2)

/-- The positions specified by `p` with label `< κ` have labels bounded below `κ`. -/
theorem exists_bound {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    ∃ t < κ.ord, ∀ x, p.val x ≠ none → ord x.b < κ.ord → ord x.b < t := by
  let S := {x : Pos m l | p.val x ≠ none ∧ ord x.b < κ.ord}
  refine ⟨⨆ x : S, Order.succ (ord x.1.b), Ordinal.iSup_lt_of_lt_cof ?_ fun x => ?_,
    fun x hx hxl => ?_⟩
  · rw [hκ.cof_ord]; exact p.card_dom_lt hκ hκ0
  · exact (isSuccLimit_ord hκ.aleph0_le).succ_lt x.2.2
  · exact (Order.lt_succ _).trans_le
      (Ordinal.le_iSup (fun x : S => Order.succ (ord x.1.b)) ⟨x, hx, hxl⟩)

end LevelCount

/-! ### Restrictions to small labels -/

/-- `p` only uses terminal labels below `t`. -/
def Low (t : Ordinal.{u}) (p : Cond m l) : Prop := ∀ x, p.val x ≠ none → ord x.b < t

theorem Low.mono {t t' : Ordinal.{u}} {p : Cond m l} (h : p.Low t) (ht : t ≤ t') : p.Low t' :=
  fun x hx => (h x hx).trans_le ht

/-- Every condition uses only labels below some `t < l` (for regular uncountable `l`). -/
theorem exists_low (hl : l.IsRegular) (hl0 : ℵ₀ < l) (p : Cond m l) : ∃ t < l.ord, p.Low t := by
  obtain ⟨t, ht, h⟩ := p.exists_bound hl hl0
  exact ⟨t, ht, fun x hx => h x hx (ord_lt _)⟩

theorem ite_ne_none {c : Prop} [Decidable c] {a : Option (Coord l)}
    (h : (if c then a else none) ≠ none) : a ≠ none := by
  split_ifs at h
  · exact h
  · exact (h rfl).elim

open Classical in
/-- Restriction of a condition to terminal labels below `t` (paper, Lemma 4.2). -/
def restrict (t : Ordinal.{u}) (p : Cond m l) : Cond m l where
  val x := if ord x.b < t then p.val x else none
  val_lt x v h := by
    split_ifs at h
    exact p.val_lt x v h
  here s hs := (Cardinal.mk_subtype_mono fun _ hx => ⟨hx.1, ite_ne_none hx.2⟩).trans_lt
    (p.here s hs)
  child s hs := (Cardinal.mk_subtype_mono fun _ ⟨x, hx, h⟩ => ⟨x, ite_ne_none hx, h⟩).trans_lt
    (p.child s hs)

section restrict

variable {t : Ordinal.{u}} {p q : Cond m l}

theorem restrict_val_of_lt {x : Pos m l} (h : ord x.b < t) : (p.restrict t).val x = p.val x := by
  simp [restrict, h]

theorem restrict_val_of_not_lt {x : Pos m l} (h : ¬ord x.b < t) : (p.restrict t).val x = none := by
  simp [restrict, h]

theorem restrict_val_eq_some {x : Pos m l} {v : Coord l} :
    (p.restrict t).val x = some v ↔ ord x.b < t ∧ p.val x = some v := by
  by_cases h : ord x.b < t
  · simp [restrict_val_of_lt h, h]
  · simp [restrict_val_of_not_lt h, h]

theorem le_restrict : p ≤ p.restrict t := fun _ _ h => (restrict_val_eq_some.mp h).2

theorem restrict_mono (h : q ≤ p) : q.restrict t ≤ p.restrict t := fun _ _ hv => by
  obtain ⟨h1, h2⟩ := restrict_val_eq_some.mp hv
  exact restrict_val_eq_some.mpr ⟨h1, h _ _ h2⟩

theorem low_restrict : (p.restrict t).Low t := fun x hx => by
  by_contra h
  exact hx (restrict_val_of_not_lt h)

theorem restrict_eq_self (h : p.Low t) : p.restrict t = p := by
  ext1; funext x
  by_cases hx : ord x.b < t
  · exact restrict_val_of_lt hx
  · rw [restrict_val_of_not_lt hx]
    by_contra hne
    exact hx (h x (Ne.symm hne))

theorem restrict_restrict {t' : Ordinal.{u}} :
    (p.restrict t).restrict t' = p.restrict (min t t') := by
  ext1; funext x
  by_cases h1 : ord x.b < t <;> by_cases h2 : ord x.b < t' <;>
    simp [restrict, h1, h2, lt_min_iff]

/-- Restriction is a projection: a refinement of `p.restrict t` using only labels `< t`
is the restriction of a strengthening of `p` (paper, Lemma 4.2: "a stronger restriction can be
united with the original condition"). -/
theorem exists_le_restrict_eq (hm : m.IsRegular) (hq : q.Low t) (h : q ≤ p.restrict t) :
    ∃ r, r ≤ p ∧ r ≤ q ∧ r.restrict t = q ∧ ∀ x, ¬ord x.b < t → r.val x = p.val x := by
  have hag : Agree p q := by
    intro x v w hv hw
    have hx : ord x.b < t := hq x (by simp [hw])
    have := h x v (by rw [restrict_val_of_lt hx]; exact hv)
    rw [hw] at this
    exact (Option.some_injective _ this).symm
  refine ⟨union hm p q hag, union_le_left hm hag, union_le_right hm hag, ?_, fun x hx => ?_⟩
  swap
  · have hqx : q.val x = none := by
      by_contra hne
      exact hx (hq x hne)
    cases hux : (union hm p q hag).val x with
    | none =>
      cases hpx : p.val x with
      | none => rfl
      | some v => rw [(union_val_eq_some hm hag).mpr (Or.inl hpx)] at hux; cases hux
    | some v =>
      rcases (union_val_eq_some hm hag).mp hux with hp | hq'
      · exact hp.symm
      · rw [hqx] at hq'; cases hq'
  ext1; funext x
  by_cases hx : ord x.b < t
  · rw [restrict_val_of_lt hx]
    cases hqx : q.val x with
    | some w => exact (union_val_eq_some hm hag).mpr (Or.inr hqx)
    | none =>
      cases hux : (union hm p q hag).val x with
      | none => rfl
      | some v =>
        rcases (union_val_eq_some hm hag).mp hux with hp | hq'
        · have := h x v (by rw [restrict_val_of_lt hx]; exact hp)
          rw [hqx] at this; cases this
        · rw [hqx] at hq'; cases hq'
  · rw [restrict_val_of_not_lt hx]
    by_contra hne
    exact hx (hq x (Ne.symm hne))

end restrict

/-! ### Size -/

section Size

theorem _root_.ForcingToolkit.BV.Collapse.ValidNode.coord_le {t : Node l} (ht : ValidNode m l t)
    {c : Coord l × Coord l} (hc : c ∈ t) : ord c.1 ≤ lab m l t ∧ ord c.2 < lab m l t := by
  induction t with
  | nil => cases hc
  | cons d s ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨le_rfl, ht.2.2.2.trans (lab_lt_cons ht)⟩
    · obtain ⟨h1, h2⟩ := ih ht.tail hc
      exact ⟨h1.trans (lab_lt_cons ht).le, h2.trans (lab_lt_cons ht)⟩

/-- Coordinates below `β`. -/
abbrev BCoord (l : Cardinal.{u}) (β : Ordinal.{u}) := {x : Coord l // ord x < β}

/-- Positions of terminal label below `β`. -/
abbrev BPos (m l : Cardinal.{u}) (β : Ordinal.{u}) := {x : Pos m l // ord x.b < β}

/-- A node all of whose coordinates are below `β`, as a list of bounded coordinates. -/
def bnode {β : Ordinal.{u}} (s : Node l) (h : ∀ c ∈ s, ord c.1 < β ∧ ord c.2 < β) :
    List (BCoord l β × BCoord l β) :=
  s.pmap (fun c hc => ((⟨c.1, hc.1⟩ : BCoord l β), (⟨c.2, hc.2⟩ : BCoord l β))) h

theorem map_bnode {β : Ordinal.{u}} (s : Node l) (h : ∀ c ∈ s, ord c.1 < β ∧ ord c.2 < β) :
    (bnode s h).map (fun c => (c.1.1, c.2.1)) = s := by
  simp [bnode, List.map_pmap]

theorem Pos.coord_lt {β : Ordinal.{u}} (x : BPos m l β) :
    ∀ c ∈ x.1.node, ord c.1 < β ∧ ord c.2 < β := fun c hc => by
  obtain ⟨h1, h2⟩ := x.1.valid.coord_le hc
  exact ⟨h1.trans_lt (x.1.lab_le.trans_lt x.2), h2.trans (x.1.lab_le.trans_lt x.2)⟩

/-- There are at most `max ℵ₀ |β|` positions of label below `β`. -/
theorem card_bpos_le (β : Ordinal.{u}) : #(BPos m l β) ≤ max ℵ₀ β.card := by
  let f : BPos m l β → List (BCoord l β × BCoord l β) := fun x =>
    (⟨x.1.b, x.2⟩, ⟨x.1.i, x.1.i_lt.trans_le (x.1.lab_le.trans x.2.le)⟩) ::
    (⟨x.1.ξ, x.1.ξ_lt.trans_le (x.1.lab_le.trans x.2.le)⟩, ⟨x.1.b, x.2⟩) ::
    bnode x.1.node (Pos.coord_lt x)
  have hf : Function.Injective f := by
    intro x y h
    simp only [f, List.cons.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨⟨hb, hi⟩, ⟨hξ, -⟩, hn⟩ := h
    have hn' := congrArg (List.map (fun c : BCoord l β × BCoord l β => (c.1.1, c.2.1))) hn
    rw [map_bnode, map_bnode] at hn'
    exact Subtype.ext (Pos.ext hn' hb hi hξ)
  refine (Cardinal.mk_le_of_injective hf).trans ((mk_list_le_max _).trans ?_)
  refine max_le (le_max_left _ _) ?_
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  refine (mul_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _)) <;>
    exact (mk_ord_lt_le β).trans (le_max_right _ _)

/-- There are at most `2 ^ max ℵ₀ |β|` conditions using only labels below `β`. -/
theorem card_low_le (β : Ordinal.{u}) : #{p : Cond m l // p.Low β} ≤ 2 ^ max ℵ₀ β.card := by
  let f : {p : Cond m l // p.Low β} → Set (BPos m l β × BCoord l β) :=
    fun p => {z | p.1.val z.1.1 = some z.2.1}
  have hf : Function.Injective f := by
    intro p q h
    refine Subtype.ext (Cond.ext (funext fun x => Option.ext fun v => ?_))
    by_cases hx : ord x.b < β
    · have hv (r : {p : Cond m l // p.Low β}) (hr : r.1.val x = some v) : ord v < β :=
        (r.1.val_lt x v hr).trans hx
      constructor
      · intro hp
        have : ((⟨x, hx⟩, ⟨v, hv p hp⟩) : BPos m l β × BCoord l β) ∈ f q := h ▸ hp
        exact this
      · intro hq
        have : ((⟨x, hx⟩, ⟨v, hv q hq⟩) : BPos m l β × BCoord l β) ∈ f p := h.symm ▸ hq
        exact this
    · constructor
      · intro hp; exact (hx (p.2 x (by simp [hp]))).elim
      · intro hq; exact (hx (q.2 x (by simp [hq]))).elim
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_set]
  refine Cardinal.power_le_power_left two_ne_zero ?_
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  have h1 := card_bpos_le (m := m) (l := l) β
  have h2 : #(BCoord l β) ≤ max ℵ₀ β.card := (mk_ord_lt_le β).trans (le_max_right _ _)
  calc #(BPos m l β) * #(BCoord l β) ≤ max ℵ₀ β.card * max ℵ₀ β.card := mul_le_mul' h1 h2
    _ = max ℵ₀ β.card := Cardinal.mul_eq_self (le_max_left _ _)

/-- The suborder of conditions with labels below `t < l` is small (paper, Lemma 4.2). -/
theorem card_low_lt (hl : l.IsInaccessible) {β : Ordinal.{u}} (hβ : β < l.ord) :
    #{p : Cond m l // p.Low β} < l :=
  (card_low_le β).trans_lt (hl.isStrongPrelimit (max_lt hl.aleph0_lt (Cardinal.lt_ord.mp hβ)))

/-- `R(m,l)` has size at most `l` (paper, Lemma 4.2). -/
theorem card_le (hl : l.IsInaccessible) : #(Cond m l) ≤ l := by
  have hcov : (Set.univ : Set (Cond m l)) ⊆ ⋃ y : Coord l, {p : Cond m l | p.Low (ord y)} := by
    intro p _
    obtain ⟨t, ht, hp⟩ := p.exists_low hl.isRegular hl.aleph0_lt
    exact mem_iUnion.mpr ⟨toCoord t ht, by simpa using hp⟩
  rw [← Cardinal.mk_univ]
  refine (mk_le_mk_of_subset hcov).trans ((Cardinal.mk_iUnion_le _).trans ?_)
  rw [mk_ord_toType]
  calc l * ⨆ y : Coord l, #{p : Cond m l | p.Low (ord y)} ≤ l * l := by
        gcongr
        exact ciSup_le' fun y => (card_low_lt hl (ord_lt y)).le
    _ = l := Cardinal.mul_eq_self hl.aleph0_lt.le

end Size

/-! ### The chain condition -/

/-- `l` is Mahlo in the stationary form used by the paper ("Mahlo in the strong sense, with
stationarily many inaccessibles below the cardinal"). The second clause is literally the
conclusion of PaperLib's `Cardinal.IsMahlo.isStationary_isInaccessible`. -/
def _root_.ForcingToolkit.BV.Collapse.MahloStat (l : Cardinal.{u}) : Prop :=
  l.IsInaccessible ∧ IsStationary {x : l.ord.ToType |
    let ξ := ((Ordinal.ToType.mk (o := l.ord)).symm x).1
    ξ = ξ.card.ord ∧ ξ.card.IsInaccessible}

/-- **The chain condition** (paper, Lemma 4.2): if `l` is Mahlo then `R(m,l)` is `l`-c.c. -/
theorem card_antichain_lt (hl : MahloStat l) {A : Set (Cond m l)} (hA : IsAntichain Compat A)
    (hm : m.IsRegular) : #A < l := by
  obtain ⟨hli, hS⟩ := hl
  by_contra hcon
  push Not at hcon
  obtain ⟨e⟩ : Nonempty (Coord l ↪ A) := by
    rw [← Cardinal.le_def, mk_ord_toType]
    exact hcon
  let P : Coord l → Cond m l := fun α => (e α).1
  let S := {x : l.ord.ToType |
    let ξ := ((Ordinal.ToType.mk (o := l.ord)).symm x).1
    ξ = ξ.card.ord ∧ ξ.card.IsInaccessible}
  have hbound : ∀ α ∈ S, ∃ β < ord α,
      ∀ x, (P α).val x ≠ none → ord x.b < ord α → ord x.b < β := by
    intro α hα
    obtain ⟨heq, hin⟩ := hα
    obtain ⟨t, ht, h⟩ := (P α).exists_bound hin.isRegular hin.aleph0_lt
    rw [← heq] at ht h
    exact ⟨t, ht, h⟩
  choose! β hβ hβb using hbound
  let F : Coord l → Coord l := fun α => if h : β α < l.ord then toCoord (β α) h else α
  have hFord : ∀ α ∈ S, ord (F α) = β α := fun α hα => by
    have h : β α < l.ord := (hβ α hα).trans (ord_lt α)
    simp [F, h]
  have hFreg : ∀ α ∈ S, F α < α := fun α hα => by
    rw [← ord_lt_ord, hFord α hα]
    exact hβ α hα
  have : IsRegularCardinalOrder (Coord l) :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hli.isRegular.cof_ord]⟩
  have hcof : Order.cof (Coord l) ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hli.isRegular.cof_ord]
    exact hli.aleph0_lt.ne'
  obtain ⟨β0, hS'⟩ := exists_isStationary_preimage_singleton hcof hS hFreg
  let S' := S ∩ F ⁻¹' {β0}
  have hkey : ∀ α ∈ S', ∀ x, (P α).val x ≠ none → ord x.b < ord α → ord x.b < ord β0 := by
    intro α hα x hx hxα
    have h1 : F α = β0 := hα.2
    rw [← h1, hFord α hα.1]
    exact hβb α hα.1 x hx hxα
  let g : S' → {p : Cond m l // p.Low (ord β0)} := fun α => ⟨(P α).restrict (ord β0), low_restrict⟩
  have hS'card : l ≤ #S' := by
    have h := (Order.le_cof_iff.mp le_rfl) S' hS'.isCofinal
    rwa [Ordinal.cof_toType, hli.isRegular.cof_ord] at h
  obtain ⟨r, hr⟩ := infinite_pigeonhole_card g l hS'card hli.aleph0_lt.le
    (by rw [hli.isRegular.cof_ord]; exact card_low_lt hli (ord_lt β0))
  let T := g ⁻¹' {r}
  obtain ⟨α, hαT⟩ : T.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
    exact (hli.aleph0_lt.trans_le hr).ne_bot
  obtain ⟨γ, hγ, hlowγ⟩ := (P α.1).exists_low hli.isRegular hli.aleph0_lt
  let δ := max (ord α.1) γ
  have hδ : δ < l.ord := max_lt (ord_lt _) hγ
  obtain ⟨α', hα'T, hδα'⟩ : ∃ α' ∈ T, δ < ord α'.1 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective
        (fun z : T => (⟨z.1.1, (hno z.1 z.2).trans_lt (Order.lt_succ δ)⟩ :
          {x : Coord l // ord x < Order.succ δ})) :=
      fun z z' h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have h1 := (Cardinal.mk_le_of_injective hinj).trans (mk_ord_lt_le (Order.succ δ))
    have h2 : (Order.succ δ).card < l :=
      Cardinal.lt_ord.mp ((isSuccLimit_ord hli.aleph0_lt.le).succ_lt hδ)
    exact (hr.trans h1).not_gt h2
  have hag : Agree (P α.1) (P α'.1) := by
    intro x v w hv hw
    have hxγ : ord x.b < γ := hlowγ x (by simp [hv])
    have hxα' : ord x.b < ord α'.1 := hxγ.trans_le (le_max_right _ _) |>.trans hδα'
    have hx0 : ord x.b < ord β0 := hkey α' α'.2 x (by simp [hw]) hxα'
    have hgr : (P α.1).restrict (ord β0) = (P α'.1).restrict (ord β0) := by
      have e1 : g α = r := hαT
      have e2 : g α' = r := hα'T
      exact congrArg Subtype.val (e1.trans e2.symm)
    have := congrArg (fun p : Cond m l => p.val x) hgr
    simp only [restrict_val_of_lt hx0, hv, hw] at this
    exact Option.some_injective _ this
  have hne : (e α.1 : Cond m l) ≠ e α'.1 := by
    intro h
    have h1 := e.injective (Subtype.ext h)
    have h2 : ord α.1 < ord α'.1 := (le_max_left _ _).trans_lt hδα'
    rw [h1] at h2
    exact lt_irrefl _ h2
  exact hA (e α.1).2 (e α'.1).2 hne ((compat_iff_agree hm).mpr hag)

end Cond

end ForcingToolkit.BV.Collapse
