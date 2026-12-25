/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Pulling conditions of `R(m,l)` back along embeddings of coordinates (WP-A item T2 d)

For the first factor of Eskew's Lemma 2.9 (`j(R(m,κ)) = R(m,λ)`; Erdős #739 paper v2,
Javilop/erdos-739-chromatic-interpolation@fc32105, §7) a condition of `R(m,λ)` is represented
at a sample `x` by its trace on `x`, collapsed to the order type of `x`. This module does the
combinatorics of that trace for an arbitrary partial order embedding of coordinates.

* `Emb m κ l`: a partial order embedding `Coord κ → Coord l` that fixes the ordinals `≤ m`
  and preserves regular labels on its domain.
* `Emb.node`, `Emb.pos`: nodes and positions of `R(m,κ)` inside the domain go to nodes and
  positions of `R(m,l)` (`Emb.validNode_iff`, labels compared by `Emb.lt_lab_iff` and
  `Emb.lab_lt_iff`).
* `Emb.pullVal`, `Emb.pull`: the trace of a condition, a condition of `R(m,κ)` once the two
  counting clauses are known; `Emb.pullVal_mono`, `Emb.used_of_pull`, `Emb.card_here_le`.
* `Emb.std`: the inclusion of coordinates for `κ ≤ l`; `Emb.restrictK`: the restriction of a
  condition of `R(m,l)` to `R(m,κ)` (the projection `R(m,λ) → R(m,κ)`).

## Search record (25 Dec 2026, before writing)
* WP-C's `ForcingToolkit.BV.Collapse.Tree` (this repository): `Cond`, `restrict t` (same
  coordinates, labels below `t`), `Subtree` (`embedSub` for subtrees); no change of
  coordinates.
* BZ (SerafimBatzoglou/supercompact-galvin@e1705c5), PaperLib (formal-papers 73c76b4),
  zfc-forcing-lean 4839a99, YesMetaZFC fdf328e: no Foreman–Laver tree (see the search record
  of `Collapse.Tree`).
* Mathlib fc4f59e: `List.IsSuffix.map`, `Cardinal.mk_le_of_injective` (used).
-/
module

public import ForcingToolkit.BV.Collapse.Tree

@[expose] public section
noncomputable section

open Cardinal Ordinal Set

universe u

namespace ForcingToolkit.BV.Collapse

variable {m κ l : Cardinal.{u}}

/-- A partial order embedding of coordinates fixing the ordinals `≤ m` and preserving regular
labels on its domain. -/
structure Emb (m κ l : Cardinal.{u}) where
  /-- the domain -/
  D : Set (Coord κ)
  /-- the map -/
  f : Coord κ → Coord l
  lt_iff : ∀ {α β}, α ∈ D → β ∈ D → (f α < f β ↔ α < β)
  fix : ∀ α, ord α ≤ m.ord → α ∈ D ∧ ord (f α) = ord α
  reg : ∀ α ∈ D, (RegLabel (ord (f α)) ↔ RegLabel (ord α))

namespace Emb

variable (e : Emb m κ l)

theorem le_iff {α β : Coord κ} (hα : α ∈ e.D) (hβ : β ∈ e.D) : e.f α ≤ e.f β ↔ α ≤ β := by
  rw [← not_lt, ← not_lt, e.lt_iff hβ hα]

theorem inj {α β : Coord κ} (hα : α ∈ e.D) (hβ : β ∈ e.D) (h : e.f α = e.f β) : α = β :=
  le_antisymm ((e.le_iff hα hβ).1 h.le) ((e.le_iff hβ hα).1 h.ge)

theorem ord_lt_iff {α β : Coord κ} (hα : α ∈ e.D) (hβ : β ∈ e.D) :
    ord (e.f α) < ord (e.f β) ↔ ord α < ord β := by
  rw [ord_lt_ord, ord_lt_ord, e.lt_iff hα hβ]

theorem lt_mord_iff {α : Coord κ} (hα : α ∈ e.D) : ord (e.f α) < m.ord ↔ ord α < m.ord := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hm : m.ord < κ.ord := hn.trans_lt (ord_lt α)
    let μ : Coord κ := toCoord m.ord hm
    have hμ := e.fix μ (by simp [μ])
    have h₁ : μ ≤ α := by rw [← ord_le_ord]; simpa [μ] using hn
    have h₂ := (e.le_iff hμ.1 hα).2 h₁
    rw [← ord_le_ord, hμ.2] at h₂
    simp [μ] at h₂
    exact absurd h (not_lt.2 h₂)
  · intro h
    rw [(e.fix α h.le).2]
    exact h

theorem mord_lt_iff {α : Coord κ} (hα : α ∈ e.D) : m.ord < ord (e.f α) ↔ m.ord < ord α := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rw [(e.fix α hn).2] at h
    exact absurd h (not_lt.2 hn)
  · intro h
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hn | hn
    · exact absurd ((e.lt_mord_iff hα).1 hn) (not_lt.2 h.le)
    · have hm : m.ord < κ.ord := h.trans (ord_lt α)
      let μ : Coord κ := toCoord m.ord hm
      have hμ := e.fix μ (by simp [μ])
      have h₁ : μ < α := by rw [← ord_lt_ord]; simpa [μ] using h
      have h₂ := (e.lt_iff hμ.1 hα).2 h₁
      rw [← ord_lt_ord, hμ.2] at h₂
      simp [μ] at h₂
      exact absurd hn (ne_of_gt h₂)

/-! ### Nodes and positions -/

/-- The image of a node. -/
def node (s : Node κ) : Node l := s.map fun c => (e.f c.1, e.f c.2)

/-- A node with all coordinates in the domain. -/
def InNode (s : Node κ) : Prop := ∀ c ∈ s, c.1 ∈ e.D ∧ c.2 ∈ e.D

theorem InNode.tail {c : Coord κ × Coord κ} {s : Node κ} (h : e.InNode (c :: s)) :
    e.InNode s := fun d hd => h d (List.mem_cons_of_mem c hd)

@[simp] theorem node_nil : e.node [] = [] := rfl

@[simp] theorem node_cons (c : Coord κ × Coord κ) (s : Node κ) :
    e.node (c :: s) = (e.f c.1, e.f c.2) :: e.node s := rfl

theorem lt_lab_iff {s : Node κ} (hs : e.InNode s) {α : Coord κ} (hα : α ∈ e.D) :
    ord (e.f α) < lab m l (e.node s) ↔ ord α < lab m κ s := by
  cases s with
  | nil => exact e.lt_mord_iff hα
  | cons c s => exact e.ord_lt_iff hα (hs c List.mem_cons_self).1

theorem lab_lt_iff {s : Node κ} (hs : e.InNode s) {α : Coord κ} (hα : α ∈ e.D) :
    lab m l (e.node s) < ord (e.f α) ↔ lab m κ s < ord α := by
  cases s with
  | nil => exact e.mord_lt_iff hα
  | cons c s => exact e.ord_lt_iff (hs c List.mem_cons_self).1 hα

theorem lab_le_iff {s : Node κ} (hs : e.InNode s) {α : Coord κ} (hα : α ∈ e.D) :
    lab m l (e.node s) ≤ ord (e.f α) ↔ lab m κ s ≤ ord α := by
  rw [← not_lt, ← not_lt, e.lt_lab_iff hs hα]

theorem validNode_iff {s : Node κ} (hs : e.InNode s) :
    ValidNode m l (e.node s) ↔ ValidNode m κ s := by
  induction s with
  | nil => exact Iff.rfl
  | cons c s ih =>
    obtain ⟨b, i⟩ := c
    have hb := (hs (b, i) List.mem_cons_self).1
    have hi := (hs (b, i) List.mem_cons_self).2
    have ht := hs.tail
    simp only [node_cons, ValidNode]
    rw [ih ht, e.lab_lt_iff ht hb, e.reg b hb, e.lt_lab_iff ht hi]

/-- A position with all coordinates in the domain. -/
def InPos (Q : Pos m κ) : Prop := e.InNode Q.node ∧ Q.b ∈ e.D ∧ Q.i ∈ e.D ∧ Q.ξ ∈ e.D

/-- The image of a position. -/
def pos (Q : Pos m κ) (h : e.InPos Q) : Pos m l where
  node := e.node Q.node
  b := e.f Q.b
  i := e.f Q.i
  ξ := e.f Q.ξ
  valid := (e.validNode_iff h.1).2 Q.valid
  lab_le := (e.lab_le_iff h.1 h.2.1).2 Q.lab_le
  reg := (e.reg Q.b h.2.1).2 Q.reg
  i_lt := (e.lt_lab_iff h.1 h.2.2.1).2 Q.i_lt
  ξ_lt := (e.lt_lab_iff h.1 h.2.2.2).2 Q.ξ_lt

theorem node_injective {s t : Node κ} (hs : e.InNode s) (ht : e.InNode t)
    (h : e.node s = e.node t) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons _ _ => simp at h
  | cons c s ih => cases t with
    | nil => simp at h
    | cons d t =>
      simp only [node_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
      have hc := hs c List.mem_cons_self
      have hd := ht d List.mem_cons_self
      rw [ih hs.tail ht.tail h₃, Prod.ext (e.inj hc.1 hd.1 h₁) (e.inj hc.2 hd.2 h₂)]

theorem pos_injective {Q Q' : Pos m κ} (h : e.InPos Q) (h' : e.InPos Q')
    (hq : e.pos Q h = e.pos Q' h') : Q = Q' := by
  have h₁ := congrArg Pos.node hq
  have h₂ := congrArg Pos.b hq
  have h₃ := congrArg Pos.i hq
  have h₄ := congrArg Pos.ξ hq
  simp only [pos] at h₁ h₂ h₃ h₄
  exact Pos.ext (e.node_injective h.1 h'.1 h₁) (e.inj h.2.1 h'.2.1 h₂)
    (e.inj h.2.2.1 h'.2.2.1 h₃) (e.inj h.2.2.2 h'.2.2.2 h₄)

/-! ### Traces of conditions -/

open Classical in
/-- The preimage of a coordinate, if it is in the image of the domain. -/
def inv (v : Coord l) : Option (Coord κ) :=
  if hv : ∃ α ∈ e.D, e.f α = v then some hv.choose else none

theorem inv_eq_some {v : Coord l} {α : Coord κ} : e.inv v = some α ↔ α ∈ e.D ∧ e.f α = v := by
  unfold inv
  split_ifs with hv
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hv.choose_spec
    · rintro ⟨hα, rfl⟩
      exact e.inj hv.choose_spec.1 hα hv.choose_spec.2
  · simp only [false_iff]
    exact fun h => hv ⟨α, h⟩

open Classical in
/-- The trace of a condition of `R(m,l)` on the image of `e`, read in `R(m,κ)`. -/
def pullVal (c : Cond m l) (Q : Pos m κ) : Option (Coord κ) :=
  if h : e.InPos Q then (c.val (e.pos Q h)).bind e.inv else none

theorem pullVal_eq_some {c : Cond m l} {Q : Pos m κ} {α : Coord κ} :
    e.pullVal c Q = some α ↔ ∃ h : e.InPos Q, α ∈ e.D ∧ c.val (e.pos Q h) = some (e.f α) := by
  unfold pullVal
  split_ifs with h
  · simp only [Option.bind_eq_some_iff, inv_eq_some]
    constructor
    · rintro ⟨v, hv, hα, rfl⟩; exact ⟨h, hα, hv⟩
    · rintro ⟨_, hα, hv⟩; exact ⟨_, hv, hα, rfl⟩
  · simp only [false_iff, not_exists]
    exact fun h' => absurd h' h

theorem pullVal_lt {c : Cond m l} {Q : Pos m κ} {α : Coord κ} (h : e.pullVal c Q = some α) :
    ord α < ord Q.b := by
  obtain ⟨hQ, hα, hv⟩ := e.pullVal_eq_some.1 h
  have := c.val_lt _ _ hv
  simp only [pos] at this
  exact (e.ord_lt_iff hα hQ.2.1).1 this

theorem pullVal_mono {c d : Cond m l} (hdc : d ≤ c) {Q : Pos m κ} {α : Coord κ}
    (h : e.pullVal c Q = some α) : e.pullVal d Q = some α := by
  obtain ⟨hQ, hα, hv⟩ := e.pullVal_eq_some.1 h
  exact e.pullVal_eq_some.2 ⟨hQ, hα, (Cond.le_def.1 hdc) _ _ hv⟩

theorem inPos_of_pullVal {c : Cond m l} {Q : Pos m κ} (h : e.pullVal c Q ≠ none) :
    e.InPos Q := by
  by_contra hn
  exact h (by simp [pullVal, hn])

theorem pullVal_ne_none {c : Cond m l} {Q : Pos m κ} (h : e.pullVal c Q ≠ none) :
    c.val (e.pos Q (e.inPos_of_pullVal h)) ≠ none := by
  obtain ⟨α, hα⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hQ, _, hv⟩ := e.pullVal_eq_some.1 hα
  rw [hv]; simp

/-- A node used by the trace has a used image. -/
theorem used_of_pull {c : Cond m l} {t : Node κ} (h : Used m κ (e.pullVal c) t) :
    Used m l c.val (e.node t) := by
  obtain ⟨Q, hQ, ht⟩ := h
  exact ⟨e.pos Q (e.inPos_of_pullVal hQ), e.pullVal_ne_none hQ, ht.map _⟩

/-- The counting clause at a node, bounded by the positions of the image node. -/
theorem card_here_le (c : Cond m l) (s : Node κ) :
    #{Q : Pos m κ // Q.node = s ∧ e.pullVal c Q ≠ none} ≤
      #{P : Pos m l // P.node = e.node s ∧ c.val P ≠ none} := by
  refine Cardinal.mk_le_of_injective (f := fun Q => ⟨e.pos Q.1 (e.inPos_of_pullVal Q.2.2),
    by simp [pos, Q.2.1], e.pullVal_ne_none Q.2.2⟩) ?_
  intro Q Q' h
  exact Subtype.ext (e.pos_injective (e.inPos_of_pullVal Q.2.2) (e.inPos_of_pullVal Q'.2.2)
    (congrArg Subtype.val h))

/-- The children clause at a node, bounded by the used children of the image node. -/
theorem card_child_le (c : Cond m l) (s : Node κ) :
    #{d : Coord κ × Coord κ // Used m κ (e.pullVal c) (d :: s)} ≤
      #{d : Coord l × Coord l // Used m l c.val (d :: e.node s)} := by
  have hin : ∀ d : Coord κ × Coord κ, Used m κ (e.pullVal c) (d :: s) → d.1 ∈ e.D ∧ d.2 ∈ e.D := by
    rintro d ⟨Q, hQ, hsuf⟩
    exact (e.inPos_of_pullVal hQ).1 d (hsuf.subset List.mem_cons_self)
  refine Cardinal.mk_le_of_injective (f := fun d => ⟨(e.f d.1.1, e.f d.1.2),
    e.used_of_pull d.2⟩) ?_
  intro d d' h
  have h' := congrArg Subtype.val h
  simp only [Prod.mk.injEq] at h'
  have h₁ := hin d.1 d.2
  have h₂ := hin d'.1 d'.2
  exact Subtype.ext (Prod.ext (e.inj h₁.1 h₂.1 h'.1) (e.inj h₁.2 h₂.2 h'.2))

/-- The trace as a condition of `R(m,κ)`, given the two counting clauses. -/
def pull (c : Cond m l)
    (here : ∀ s, ValidNode m κ s →
      #{Q : Pos m κ // Q.node = s ∧ e.pullVal c Q ≠ none} < (lab m κ s).card)
    (child : ∀ s, ValidNode m κ s →
      #{d : Coord κ × Coord κ // Used m κ (e.pullVal c) (d :: s)} < (lab m κ s).card) :
    Cond m κ where
  val := e.pullVal c
  val_lt _ _ h := e.pullVal_lt h
  here := here
  child := child

/-! ### The standard inclusion and the restriction to `R(m,κ)` -/

/-- The inclusion of coordinates `Coord κ → Coord l` for `κ ≤ l`. -/
def std (hκl : κ ≤ l) : Emb m κ l where
  D := univ
  f α := toCoord (ord α) ((ord_lt α).trans_le (Cardinal.ord_le_ord.2 hκl))
  lt_iff _ _ := by rw [← ord_lt_ord, ← ord_lt_ord (x := _ ), ord_toCoord, ord_toCoord]
  fix α _ := ⟨trivial, ord_toCoord _ _⟩
  reg α _ := by rw [ord_toCoord]

@[simp] theorem std_ord (hκl : κ ≤ l) (α : Coord κ) : ord ((std (m := m) hκl).f α) = ord α := by
  simp [std]

theorem std_inNode (hκl : κ ≤ l) (s : Node κ) : (std (m := m) hκl).InNode s :=
  fun _ _ => ⟨mem_univ _, mem_univ _⟩

theorem std_lab (hκl : κ ≤ l) (s : Node κ) :
    lab m l ((std (m := m) hκl).node s) = lab m κ s := by
  cases s with
  | nil => rfl
  | cons c s => exact std_ord hκl c.1

/-- The restriction of a condition of `R(m,l)` to `R(m,κ)`. -/
def restrictK (hκl : κ ≤ l) (c : Cond m l) : Cond m κ :=
  (std (m := m) hκl).pull c
    (fun s _ => ((std hκl).card_here_le c s).trans_lt (by
      rw [← std_lab hκl s]
      exact c.here _ (((std hκl).validNode_iff (std_inNode hκl s)).2 ‹_›)))
    (fun s _ => ((std hκl).card_child_le c s).trans_lt (by
      rw [← std_lab hκl s]
      exact c.child _ (((std hκl).validNode_iff (std_inNode hκl s)).2 ‹_›)))

theorem restrictK_mono (hκl : κ ≤ l) {c d : Cond m l} (h : d ≤ c) :
    restrictK hκl d ≤ restrictK hκl c :=
  Cond.le_def.2 fun _ _ hv => (std hκl).pullVal_mono h hv

end Emb

end ForcingToolkit.BV.Collapse
