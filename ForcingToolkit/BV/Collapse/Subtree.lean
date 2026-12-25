module

public import ForcingToolkit.BV.Collapse.Tree

/-!
# Subtrees of the collapse tree and the product projection

For a valid node `c` of `R(m,l)` with label `κ` (that is, `κ.ord = lab c`), the subtree of
`R(m,l)` at `c` is a copy of `R(κ,l)`. This module gives

* `subPos`/`pullPos`: positions of `R(κ,l)` are the positions of `R(m,l)` below `c`;
* `Cond.sub`: the part of a condition below `c`, as a condition of `R(κ,l)`;
* `Cond.embedSub`: a condition of `R(κ,l)` placed below `c`;
* `Cond.exists_le_sub_eq`: `Cond.sub` is a projection;
* `Cond.exists_le_restrict_sub`: restriction to labels below `t ≤ κ` and the subtree at `c`
  can be strengthened independently, so `p ↦ (p.restrict t, p.sub)` is a projection of
  `R(m,l)` onto the product.

This is "the first projection" in the proof of Lemma 5.1 of the #739 paper
(`Javilop/erdos-739-chromatic-interpolation@fc32105`): restrict `j(P) = R(m,λ)` to labels
below `κ` and independently retain the subtree at one immediate child of label `κ`. The copies
of `R(a,l)` at immediate children are also what Lemma 4.4 (centering the old tree) uses.

## Search record (25 Dec 2026)

See `ForcingToolkit.BV.Collapse.Tree`: no formalisation of a tree of collapses exists in Mathlib,
supercompact-galvin, PaperLib, zfc-forcing-lean or YesMetaZFC, and GitHub code search finds none.
The list-suffix facts used here are Lean core (`List.suffix_or_suffix_of_suffix`,
`List.IsSuffix.eq_of_length`).
-/

@[expose] public section

noncomputable section

open Cardinal Ordinal Set

universe u

namespace ForcingToolkit.BV.Collapse

variable {m κ l : Cardinal.{u}} {c : Node l}

/-! ### Nodes below `c` -/

theorem lab_append (hκ : κ.ord = lab m l c) (s : Node l) :
    lab κ l s = lab m l (s ++ c) := by
  cases s with
  | nil => exact hκ
  | cons d s => rfl

theorem validNode_append (hκ : κ.ord = lab m l c) (hc : ValidNode m l c) (s : Node l) :
    ValidNode κ l s ↔ ValidNode m l (s ++ c) := by
  induction s with
  | nil => simpa [ValidNode] using hc
  | cons d s ih =>
    obtain ⟨b, i⟩ := d
    change (ValidNode κ l s ∧ lab κ l s < ord b ∧ RegLabel (ord b) ∧ ord i < lab κ l s) ↔
      (ValidNode m l (s ++ c) ∧ lab m l (s ++ c) < ord b ∧ RegLabel (ord b) ∧
        ord i < lab m l (s ++ c))
    rw [ih, lab_append hκ s]

theorem suffix_append_of_suffix {s t : Node l} (h : s <:+ t) : s ++ c <:+ t ++ c := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, by simp⟩

/-- A position of `R(κ,l)`, placed below `c`. -/
def subPos (hκ : κ.ord = lab m l c) (hc : ValidNode m l c) (y : Pos κ l) : Pos m l where
  node := y.node ++ c
  b := y.b
  i := y.i
  ξ := y.ξ
  valid := (validNode_append hκ hc _).mp y.valid
  lab_le := by rw [← lab_append hκ]; exact y.lab_le
  reg := y.reg
  i_lt := by rw [← lab_append hκ]; exact y.i_lt
  ξ_lt := by rw [← lab_append hκ]; exact y.ξ_lt

/-- A position of `R(m,l)` below `c`, read as a position of `R(κ,l)`. -/
def pullPos (hκ : κ.ord = lab m l c) (hc : ValidNode m l c) (x : Pos m l)
    (h : c <:+ x.node) : Pos κ l where
  node := h.choose
  b := x.b
  i := x.i
  ξ := x.ξ
  valid := (validNode_append hκ hc _).mpr (by rw [h.choose_spec]; exact x.valid)
  lab_le := by rw [lab_append hκ, h.choose_spec]; exact x.lab_le
  reg := x.reg
  i_lt := by rw [lab_append hκ, h.choose_spec]; exact x.i_lt
  ξ_lt := by rw [lab_append hκ, h.choose_spec]; exact x.ξ_lt

section Positions

variable (hκ : κ.ord = lab m l c) (hc : ValidNode m l c)

@[simp] theorem subPos_node (y : Pos κ l) : (subPos hκ hc y).node = y.node ++ c := rfl

theorem suffix_subPos (y : Pos κ l) : c <:+ (subPos hκ hc y).node := List.suffix_append _ _

@[simp] theorem subPos_pullPos (x : Pos m l) (h : c <:+ x.node) :
    subPos hκ hc (pullPos hκ hc x h) = x :=
  Pos.ext h.choose_spec rfl rfl rfl

@[simp] theorem pullPos_subPos (y : Pos κ l) (h : c <:+ (subPos hκ hc y).node) :
    pullPos hκ hc (subPos hκ hc y) h = y :=
  Pos.ext ((List.append_left_inj c).mp h.choose_spec) rfl rfl rfl

theorem subPos_injective : Function.Injective (subPos hκ hc) := fun y y' h => by
  rw [← pullPos_subPos hκ hc y (suffix_subPos hκ hc y),
    ← pullPos_subPos hκ hc y' (suffix_subPos hκ hc y')]
  congr 1

/-- Positions below `c` have labels at least `lab c`. -/
theorem lab_le_of_below {x : Pos m l} (h : c <:+ x.node) : lab m l c ≤ ord x.b :=
  x.lab_le_of_suffix h

end Positions

namespace Cond

section Sub

variable (hm : m.IsRegular) (hκ : κ.ord = lab m l c) (hc : ValidNode m l c)

/-- The part of a condition below `c`, as a condition of `R(κ,l)`. -/
def sub (p : Cond m l) : Cond κ l where
  val y := p.val (subPos hκ hc y)
  val_lt y v h := p.val_lt _ v h
  here s hs := by
    have h := p.here (s ++ c) ((validNode_append hκ hc s).mp hs)
    rw [← lab_append hκ s] at h
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := fun y => ⟨subPos hκ hc y.1,
      by rw [subPos_node, y.2.1], y.2.2⟩) fun y y' e => ?_) h
    exact Subtype.ext (subPos_injective hκ hc (congrArg Subtype.val e))
  child s hs := by
    have h := p.child (s ++ c) ((validNode_append hκ hc s).mp hs)
    rw [← lab_append hκ s] at h
    refine lt_of_le_of_lt (Cardinal.mk_subtype_mono fun d hd => ?_) h
    obtain ⟨y, hy, hsuf⟩ := hd
    exact ⟨subPos hκ hc y, hy, suffix_append_of_suffix hsuf⟩

theorem sub_val (p : Cond m l) (y : Pos κ l) : (sub hκ hc p).val y = p.val (subPos hκ hc y) := rfl

theorem sub_mono {p q : Cond m l} (h : q ≤ p) : sub hκ hc q ≤ sub hκ hc p :=
  fun _ v hv => h _ v hv

open Classical in
/-- A condition of `R(κ,l)` placed below `c`. -/
def embedSub (q : Cond κ l) : Cond m l where
  val x := if h : c <:+ x.node then q.val (pullPos hκ hc x h) else none
  val_lt x v h := by
    split_ifs at h with hx
    exact q.val_lt _ v h
  here s hs := by
    have hinf := aleph0_le_card_lab hm hs
    by_cases hcs : c <:+ s
    · obtain ⟨t, rfl⟩ := hcs
      have ht : ValidNode κ l t := (validNode_append hκ hc t).mpr hs
      have h := q.here t ht
      rw [lab_append hκ t] at h
      have hsx (x : Pos m l) (hx : x.node = t ++ c) : c <:+ x.node := by
        rw [hx]; exact List.suffix_append t c
      let f : {x : Pos m l // x.node = t ++ c ∧
          (if h : c <:+ x.node then q.val (pullPos hκ hc x h) else none) ≠ none} →
          {y : Pos κ l // y.node = t ∧ q.val y ≠ none} := fun x =>
        ⟨pullPos hκ hc x.1 (hsx x.1 x.2.1), by
          exact (List.append_left_inj c).mp ((hsx x.1 x.2.1).choose_spec.trans x.2.1), by
          have hx := x.2.2
          rwa [dite_eq_left (hsx x.1 x.2.1)] at hx⟩
      have hf : Function.Injective f := by
        intro x x' e
        have e' := congrArg (fun z => subPos hκ hc z.1) e
        simp only [f, subPos_pullPos] at e'
        exact Subtype.ext e'
      exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hf) h
    · have : IsEmpty {x : Pos m l // x.node = s ∧
          (if h : c <:+ x.node then q.val (pullPos hκ hc x h) else none) ≠ none} :=
        ⟨fun ⟨x, hxs, hx⟩ => by
          split_ifs at hx with h
          · exact hcs (by rw [← hxs]; exact h)
          · exact hx rfl⟩
      rw [Cardinal.mk_eq_zero]
      exact aleph0_pos.trans_le hinf
  child s hs := by
    have hinf := aleph0_le_card_lab hm hs
    by_cases hcs : c <:+ s
    · obtain ⟨t, rfl⟩ := hcs
      have ht : ValidNode κ l t := (validNode_append hκ hc t).mpr hs
      have h := q.child t ht
      rw [lab_append hκ t] at h
      refine lt_of_le_of_lt (Cardinal.mk_subtype_mono fun d hd => ?_) h
      obtain ⟨x, hx, hsuf⟩ := hd
      have hcx : c <:+ x.node := (List.suffix_append t c).trans ((List.suffix_cons d _).trans hsuf)
      dsimp only at hx
      rw [dite_eq_left hcx] at hx
      refine ⟨pullPos hκ hc x hcx, hx, ?_⟩
      have e := hcx.choose_spec
      obtain ⟨u, hu⟩ := hsuf
      refine ⟨u, (List.append_left_inj c).mp ?_⟩
      change u ++ (d :: t) ++ c = hcx.choose ++ c
      rw [e, ← hu]
      simp
    · refine lt_of_le_of_lt (Cardinal.le_one_iff_subsingleton.mpr ⟨fun d d' => ?_⟩)
        (one_lt_aleph0.trans_le hinf)
      have key : ∀ e : {e : Coord l × Coord l // Used m l (fun x =>
          if h : c <:+ x.node then q.val (pullPos hκ hc x h) else none) (e :: s)},
          e.1 :: s <:+ c := by
        rintro ⟨e, x, hx, hsuf⟩
        have hcx : c <:+ x.node := by
          by_contra hn
          dsimp only at hx
          rw [dite_eq_right hn] at hx
          exact hx rfl
        rcases List.suffix_or_suffix_of_suffix hcx hsuf with h1 | h1
        · rcases List.suffix_cons_iff.mp h1 with h2 | h2
          · show e :: s <:+ c
            rw [← h2]
          · exact (hcs h2).elim
        · exact h1
      have h1 := key d
      have h2 := key d'
      have hlen : (d.1 :: s).length = (d'.1 :: s).length := by simp
      have := (List.suffix_of_suffix_length_le h1 h2 hlen.le).eq_of_length hlen
      exact Subtype.ext (List.cons.inj this).1

theorem embedSub_val_of_suffix (q : Cond κ l) {x : Pos m l} (h : c <:+ x.node) :
    (embedSub hm hκ hc q).val x = q.val (pullPos hκ hc x h) := by
  simp [embedSub, h]

theorem embedSub_val_of_not_suffix (q : Cond κ l) {x : Pos m l} (h : ¬c <:+ x.node) :
    (embedSub hm hκ hc q).val x = none := by
  simp [embedSub, h]

theorem sub_embedSub (q : Cond κ l) : sub hκ hc (embedSub hm hκ hc q) = q := by
  ext1; funext y
  rw [sub_val, embedSub_val_of_suffix hm hκ hc q (suffix_subPos hκ hc y), pullPos_subPos]

include hm in
/-- `sub` is a projection: a refinement of the part of `p` below `c` is the part below `c` of a
strengthening of `p` which agrees with `p` off the subtree. -/
theorem exists_le_sub_eq {p : Cond m l} {q : Cond κ l} (h : q ≤ sub hκ hc p) :
    ∃ r, r ≤ p ∧ sub hκ hc r = q ∧ ∀ x, ¬c <:+ x.node → r.val x = p.val x := by
  have hag : Agree p (embedSub hm hκ hc q) := by
    intro x v w hv hw
    by_cases hx : c <:+ x.node
    · rw [embedSub_val_of_suffix hm hκ hc q hx] at hw
      have := h (pullPos hκ hc x hx) v (by rw [sub_val, subPos_pullPos]; exact hv)
      rw [hw] at this
      exact (Option.some_injective _ this).symm
    · rw [embedSub_val_of_not_suffix hm hκ hc q hx] at hw
      cases hw
  refine ⟨union hm p _ hag, union_le_left hm hag, ?_, fun x hx => ?_⟩
  · ext1; funext y
    rw [sub_val]
    cases hqy : q.val y with
    | some w =>
      refine (union_val_eq_some hm hag).mpr (Or.inr ?_)
      rw [embedSub_val_of_suffix hm hκ hc q (suffix_subPos hκ hc y), pullPos_subPos]
      exact hqy
    | none =>
      cases hu : (union hm p _ hag).val (subPos hκ hc y) with
      | none => rfl
      | some v =>
        rcases (union_val_eq_some hm hag).mp hu with hp | he
        · have := h y v hp
          rw [hqy] at this; cases this
        · rw [embedSub_val_of_suffix hm hκ hc q (suffix_subPos hκ hc y), pullPos_subPos,
            hqy] at he
          cases he
  · have hnone : (embedSub hm hκ hc q).val x = none := embedSub_val_of_not_suffix hm hκ hc q hx
    cases hu : (union hm p _ hag).val x with
    | none =>
      cases hpx : p.val x with
      | none => rfl
      | some v => rw [(union_val_eq_some hm hag).mpr (Or.inl hpx)] at hu; cases hu
    | some v =>
      rcases (union_val_eq_some hm hag).mp hu with hp | he
      · exact hp.symm
      · rw [hnone] at he; cases he

include hm in
/-- **The product projection** (paper, proof of Lemma 5.1, "the first projection"): for
`t ≤ lab c`, restriction to labels below `t` and the subtree at `c` can be strengthened
independently. -/
theorem exists_le_restrict_sub {t : Ordinal.{u}} (ht : t ≤ lab m l c) {p q₁ : Cond m l}
    {q₂ : Cond κ l} (hq₁ : q₁.Low t) (h₁ : q₁ ≤ p.restrict t) (h₂ : q₂ ≤ sub hκ hc p) :
    ∃ r, r ≤ p ∧ r.restrict t = q₁ ∧ sub hκ hc r = q₂ := by
  obtain ⟨r₁, hr₁p, -, hr₁t, hr₁o⟩ := exists_le_restrict_eq hm hq₁ h₁
  have hsub : sub hκ hc r₁ = sub hκ hc p := by
    ext1; funext y
    rw [sub_val, sub_val]
    exact hr₁o _ (not_lt.mpr (ht.trans (lab_le_of_below (suffix_subPos hκ hc y))))
  obtain ⟨r₂, hr₂, hr₂s, hr₂o⟩ := exists_le_sub_eq hm hκ hc (h₂.trans_eq hsub.symm)
  refine ⟨r₂, hr₂.trans hr₁p, ?_, hr₂s⟩
  rw [← hr₁t]
  ext1; funext x
  by_cases hx : ord x.b < t
  · rw [restrict_val_of_lt hx, restrict_val_of_lt hx]
    exact hr₂o x fun hcx => (not_lt.mpr (ht.trans (lab_le_of_below hcx))) hx
  · rw [restrict_val_of_not_lt hx, restrict_val_of_not_lt hx]

/-- Restriction below `t ≤ lab c` and the subtree at `c` are jointly monotone. -/
theorem restrict_sub_mono {t : Ordinal.{u}} {p q : Cond m l} (h : q ≤ p) :
    q.restrict t ≤ p.restrict t ∧ sub hκ hc q ≤ sub hκ hc p :=
  ⟨restrict_mono h, sub_mono hκ hc h⟩

/-- The order of the product `R(m,l)↾t × R(κ,l)`, pulled back to `R(m,l)`: `q` refines `p`
below `t` and in the subtree at `c`. -/
def PairLE (t : Ordinal.{u}) (q p : Cond m l) : Prop :=
  q.restrict t ≤ p.restrict t ∧ sub hκ hc q ≤ sub hκ hc p

theorem pairLE_refl (t : Ordinal.{u}) (p : Cond m l) : PairLE hκ hc t p p := ⟨le_rfl, le_rfl⟩

theorem PairLE.trans {t : Ordinal.{u}} {p q r : Cond m l} (h₁ : PairLE hκ hc t r q)
    (h₂ : PairLE hκ hc t q p) : PairLE hκ hc t r p :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem pairLE_of_le {t : Ordinal.{u}} {p q : Cond m l} (h : q ≤ p) : PairLE hκ hc t q p :=
  ⟨restrict_mono h, sub_mono hκ hc h⟩

include hm in
/-- The lifting half of the product projection, in the form BZ's `Projects` uses. -/
theorem exists_le_pairLE {t : Ordinal.{u}} (ht : t ≤ lab m l c) {p q : Cond m l}
    (h : PairLE hκ hc t q p) : ∃ r, r ≤ p ∧ PairLE hκ hc t r q := by
  obtain ⟨r, hr, hrt, hrs⟩ := exists_le_restrict_sub hm hκ hc ht low_restrict h.1 h.2
  exact ⟨r, hr, by rw [hrt], by rw [hrs]⟩

end Sub

end Cond

end ForcingToolkit.BV.Collapse
