module

public import ForcingToolkit.BV.Collapse.Tree

/-!
# One-position extensions and the root collapses of `R(m,l)`

* `Cond.single`: the condition with exactly one specified position.
* `Cond.exists_le_val_eq`: an unspecified position can be specified with any admissible value.
* `rootPos`: the terminal positions `([], b, i, ξ)` at the root (label `m`), indexed by
  `ξ : m.ord.ToType`. For a regular `b` with `m ≤ b < l` these carry the generic function
  `m → b` of the root factor `Col(m,b)`.
* `Cond.exists_rootPos_free`: every condition leaves some `ξ < m` unspecified there.

These are the combinatorial facts behind the clause "`R(m,l)` forces `l = m⁺`" of Lemma 4.2 of
the #739 paper (`Javilop/erdos-739-chromatic-interpolation@fc32105`); the forcing statement is
`ForcingToolkit.BV.Collapse.collapse_onto` in `.BZ`.

## Search record (25 Dec 2026)

See `ForcingToolkit.BV.Collapse.Tree`. The forcing statement follows the pattern of
supercompact-galvin's `WeakBounds.Forcing.collapse_onto` for its `Col` product (imported there,
not copied); nothing here duplicates a Mathlib lemma.
-/

@[expose] public section

noncomputable section

open Cardinal Ordinal Set

universe u

namespace ForcingToolkit.BV.Collapse

variable {m l : Cardinal.{u}}

/-- At most one immediate child of `s` lies on the path to a given node. -/
theorem subsingleton_child_suffix (t s : Node l) :
    {c : Coord l × Coord l | c :: s <:+ t}.Subsingleton := by
  intro c hc d hd
  have hlen : (c :: s).length = (d :: s).length := by simp
  have := (List.suffix_of_suffix_length_le hc hd hlen.le).eq_of_length hlen
  exact (List.cons.inj this).1

namespace Cond

section Single

variable (hm : ℵ₀ ≤ m) (x : Pos m l) (v : Coord l) (hv : ord v < ord x.b)

open Classical in
/-- The condition with exactly one specified position. -/
def single : Cond m l where
  val y := if y = x then some v else none
  val_lt y w h := by
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ hv
    · simp [hy] at h
  here s hs := by
    refine lt_of_le_of_lt (Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b => ?_⟩)
      (one_lt_aleph0.trans_le (hm.trans (le_card_lab hs)))
    have key (c : {y : Pos m l // y.node = s ∧ (if y = x then some v else none) ≠ none}) :
        c.1 = x := by
      by_contra h
      exact c.2.2 (by simp [h])
    exact Subtype.ext ((key a).trans (key b).symm)
  child s hs := by
    refine lt_of_le_of_lt (Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b => ?_⟩)
      (one_lt_aleph0.trans_le (hm.trans (le_card_lab hs)))
    have key (c : {c : Coord l × Coord l //
        Used m l (fun y => if y = x then some v else none) (c :: s)}) : c.1 :: s <:+ x.node := by
      obtain ⟨c, y, hy, hsuf⟩ := c
      have hyx : y = x := by
        by_contra h
        exact hy (by simp [h])
      rwa [hyx] at hsuf
    exact Subtype.ext (subsingleton_child_suffix x.node s (key a) (key b))

@[simp] theorem single_val_self : (single hm x v hv).val x = some v := by
  simp [single]

theorem single_val_of_ne {y : Pos m l} (h : y ≠ x) : (single hm x v hv).val y = none := by
  simp [single, h]

end Single

/-- An unspecified position can be specified with any admissible value. -/
theorem exists_le_val_eq (hm : m.IsRegular) (p : Cond m l) {x : Pos m l} (hx : p.val x = none)
    {v : Coord l} (hv : ord v < ord x.b) : ∃ q, q ≤ p ∧ q.val x = some v := by
  have hag : Agree p (single hm.aleph0_le x v hv) := by
    intro y w w' hw hw'
    by_cases hy : y = x
    · subst hy
      rw [hx] at hw
      cases hw
    · rw [single_val_of_ne hm.aleph0_le x v hv hy] at hw'
      cases hw'
  exact ⟨union hm p _ hag, union_le_left hm hag,
    union_le_right hm hag x v (single_val_self hm.aleph0_le x v hv)⟩

end Cond

/-! ### Root positions -/

section Root

variable (hml : m ≤ l) (b i : Coord l) (hb : m.ord ≤ ord b) (hr : RegLabel (ord b))
  (hi : ord i < m.ord)

/-- The terminal position `([], b, i, ξ)` at the root, for `ξ < m`. -/
def rootPos (ξ : m.ord.ToType) : Pos m l where
  node := []
  b := b
  i := i
  ξ := toCoord (ord ξ) ((ord_lt ξ).trans_le (Cardinal.ord_le_ord.mpr hml))
  valid := trivial
  lab_le := hb
  reg := hr
  i_lt := hi
  ξ_lt := by
    change ord (toCoord _ _) < m.ord
    rw [ord_toCoord]
    exact ord_lt ξ

@[simp] theorem rootPos_node (ξ : m.ord.ToType) : (rootPos hml b i hb hr hi ξ).node = [] := rfl

@[simp] theorem rootPos_b (ξ : m.ord.ToType) : (rootPos hml b i hb hr hi ξ).b = b := rfl

theorem rootPos_injective : Function.Injective (rootPos hml b i hb hr hi) := by
  intro ξ ξ' h
  have h' := congrArg (fun x : Pos m l => ord x.ξ) h
  simp only [rootPos, ord_toCoord] at h'
  exact ord_injective h'

/-- Every condition leaves some root position `([], b, i, ξ)` unspecified. -/
theorem Cond.exists_rootPos_free (p : Cond m l) :
    ∃ ξ : m.ord.ToType, p.val (rootPos hml b i hb hr hi ξ) = none := by
  by_contra hcon
  simp only [not_exists] at hcon
  let f : m.ord.ToType → {x : Pos m l // x.node = [] ∧ p.val x ≠ none} :=
    fun ξ => ⟨rootPos hml b i hb hr hi ξ, rfl, hcon ξ⟩
  have hf : Function.Injective f := fun ξ ξ' h =>
    rootPos_injective hml b i hb hr hi (congrArg Subtype.val h)
  have h1 := Cardinal.mk_le_of_injective hf
  have h2 := p.here [] trivial
  rw [Cardinal.mk_ord_toType] at h1
  change _ < m.ord.card at h2
  rw [Cardinal.card_ord] at h2
  exact (h1.trans_lt h2).false

end Root

end ForcingToolkit.BV.Collapse
