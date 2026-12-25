/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Centered ideals from a lifted embedding (toolkit piece G5, part 3)

The last step ("Deriving the ideal") of Lemma `gap` in Erdős #739 paper v2
(Javilop/erdos-739-chromatic-interpolation@fc32105), in the Boolean-valued language of
SerafimBatzoglou/supercompact-galvin@e1705c5. Work over the forcing `R` (to the
intermediate model `V[G][F]`) times a ground order `C` (the remaining quotient, as a
term forcing): `pairOrder R C`. A lift of the embedding gives Boolean values
`b_Ẋ = ‖κ ∈ j*(Ẋ)‖` in `RO(R × C)`. The paper uses that `Ẋ ↦ b_Ẋ` preserves
complements and joins of length `< κ`, kills small sets and sends the whole space to
one; `LiftHom` records exactly these facts. Then:

* `LiftHom.forcedIdeal`: the kernel, `p ⊩ Ẋ ∈ J` iff `(p, c) ⊩ b_Ẋ = 0` for all `c`, is
  forced to be a proper, uniform, `κ`-complete ideal.
* `LiftHom.forcedCentered`: if `C` is `κ`-centered then the kernel witnesses `C(κ)` in
  the extension (labels: `ξ` labels `Ẋ` when some `c` in the `ξ`-th centered family
  meets `b_Ẋ`); this is the paper's last paragraph.
* `LiftFilter.toLiftHom`: BZ's `LiftFilter` (Silver's criterion for an ultrapower by a
  `κ`-complete ultrafilter `D`, `WeakBounds/Lift.lean`) yields a `LiftHom`, with
  `b_Ẋ = G.test (Ẋ ∘ e)` for a representative `e` of `κ` that avoids every small set.

The paper's tower embeddings (Eskew, Lemma 2.7/2.9) are direct limits, not single
ultrapowers; a tower version of `LiftFilter` only has to produce a `LiftHom`
(see `E739/LargeCardinal/Stubs.lean`, WP-A item T2).

## Search record (25 Dec 2026, before writing)
* BZ `WeakBounds/Lift.lean`: `LiftFilter`, `test`, `witness`, `conflict`, `decide`,
  `up`, `inter`, `derive_measure` (the ultrafilter case, via a closed auxiliary order).
  Reused, not re-proved. No ideal (non-ultrafilter) version and no centered quotient.
* `gh search code`: "Silver criterion" 0, "centered ideal" 1 (irrelevant),
  "generic ultrapower" (YesMetaZFC `Ideal/GenericUltrapower.lean`: precipitousness, a
  different representation, no centering), "derive_measure" only BZ.
* PaperLib v4.36.0 `Forcing/GenericUltrafilter.lean`, `Cardinal/IdealSaturation.lean`:
  saturation and generic ultrafilters for PaperLib posets; no lifting of embeddings.
-/
module

public import ForcingToolkit.BV.LargeCardinal.ForcedIdeal
public import WeakBounds.Lift

@[expose] public section
noncomputable section

open Cardinal Set Filter

universe u

namespace ForcingToolkit.BV

open WeakBounds.Forcing Propagation

variable {P X : Type u} {R : Frame P}

lemma Includes.down {p q : P} {a b : SubName R X} (h : Includes R p a b) (hq : R.le q p) :
    Includes R q a b :=
  fun r hr => h r (R.trans hr hq)

/-- `⋀ⱼ ¬ȧⱼ ⊆ ¬⋁ⱼ ȧⱼ` at every condition. -/
lemma includes_meet_compl_join {J : Type u} (a : J → SubName R X) (p : P) :
    Includes R p (meet (fun j => complName (a j))) (complName (join a)) := by
  intro q _ x hx r hr hj
  obtain ⟨z, hz, j, hzj⟩ := hj r (R.refl r)
  exact hx j z (R.trans hz hr) hzj

/-- A `κ`-complete Boolean homomorphism from names for subsets of `X` over `R` into the
regular open algebra of `R × C`, killing small sets: the values `b_Ẋ` of Lemma `gap`. -/
structure LiftHom (R : Frame P) (C : Type u) [Preorder C] (κ : Cardinal.{u}) (X : Type u) where
  val : SubName R X → Truth (pairOrder R C)
  top : ∀ t, (val (ground R Set.univ)).holds t
  conflict : ∀ a t, (val a).holds t → (val (complName a)).holds t → False
  decide : ∀ a t, ∃ t', (pairOrder R C).le t' t ∧
    ((val a).holds t' ∨ (val (complName a)).holds t')
  up : ∀ t a b, Includes R t.1 a b → (val a).holds t → (val b).holds t
  inter : ∀ (J : Type u), #J < κ → ∀ (a : J → SubName R X) t,
    (∀ j, (val (a j)).holds t) → (val (meet a)).holds t
  small : ∀ s : Set X, #s < κ → ∀ t, ¬(val (ground R s)).holds t

namespace LiftHom

variable {C : Type u} [Preorder C] {κ : Cardinal.{u}} (b : LiftHom R C κ X)

/-- The kernel: `p ⊩ Ẋ ∈ J` iff `(p, c) ⊩ b_Ẋ = 0` for every `c`. -/
def null (a : SubName R X) : Truth R where
  holds p := ∀ c, (b.val a).neg.holds (p, c)
  down hq h c := (b.val a).neg.down (p := (_, c)) (q := (_, c)) ⟨hq, le_rfl⟩ (h c)
  regular := by
    intro p h c t ht hta
    obtain ⟨z, hz, hzn⟩ := h t.1 ht.1
    exact hzn t.2 (z, t.2) ⟨R.refl z, le_rfl⟩ ((b.val a).down ⟨hz, le_rfl⟩ hta)

/-- If `b_Ẋ = 0` below `t` then `b_{¬Ẋ}` holds at `t`. -/
lemma compl_of_neg {a : SubName R X} {t : P × C} (h : (b.val a).neg.holds t) :
    (b.val (complName a)).holds t := by
  apply (b.val (complName a)).regular
  intro t' ht'
  obtain ⟨t'', ht'', hd⟩ := b.decide a t'
  refine ⟨t'', ht'', hd.resolve_left fun ha => ?_⟩
  exact h t'' ((pairOrder R C).trans ht'' ht') ha

theorem forcedIdeal [Nonempty C] : ForcedIdeal R κ X b.null := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p h
    obtain ⟨c⟩ := ‹Nonempty C›
    exact h c (p, c) ((pairOrder R C).refl _) (b.top (p, c))
  · intro p a a' hab ha' c t ht hta
    exact ha' c t ht (b.up t a a' (Includes.down hab ht.1) hta)
  · intro s hs p c t _ hts
    exact b.small s hs t hts
  · intro J hJ a p ha c t ht hta
    have hc (j : J) : (b.val (complName (a j))).holds t :=
      b.compl_of_neg ((b.val (a j)).neg.down ht (ha j c))
    have hm := b.inter J hJ (fun j => complName (a j)) t hc
    exact b.conflict _ t hta (b.up t _ _ (includes_meet_compl_join a t.1) hm)

/-- Finitely many labels can be realized at one condition. -/
lemma exists_witnesses {F : Points κ → Set C} (ξ : Points κ) (G : Finset (SubName R X)) (p : P)
    (h : ∀ a ∈ G, (close R (fun q => ∃ c ∈ F ξ, (b.val a).holds (q, c))).holds p) :
    ∃ q, R.le q p ∧ ∀ a ∈ G, ∃ c ∈ F ξ, (b.val a).holds (q, c) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨p, R.refl p, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a G _ ih =>
    obtain ⟨q₁, hq₁, hw⟩ := ih (fun a' ha' => h a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨q₂, hq₂, c, hcF, hc⟩ := h a (Finset.mem_insert_self a G) q₁ hq₁
    refine ⟨q₂, R.trans hq₂ hq₁, fun a' ha' => ?_⟩
    rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact ⟨c, hcF, hc⟩
    · obtain ⟨c', hc'F, hc'⟩ := hw a' ha'
      exact ⟨c', hc'F, (b.val a').down (p := (q₁, c')) (q := (q₂, c')) ⟨hq₂, le_rfl⟩ hc'⟩

/-- **Deriving the ideal** (Lemma `gap`, last step): if `C` is `κ`-centered, the kernel
of `b` witnesses `C(κ)` in the extension by `R`. -/
theorem forcedCentered [Nonempty C] (hκ : ℵ₀ ≤ κ) (F : Points κ → Set C)
    (hcov : ∀ c, ∃ ξ, c ∈ F ξ)
    (hcen : ∀ ξ (s : Finset C), s.Nonempty → (↑s : Set C) ⊆ F ξ → ∃ d, ∀ c ∈ s, d ≤ c) :
    ForcedCenteredIdeal R κ X b.null := by
  classical
  refine ⟨b.forcedIdeal, fun a ξ => close R (fun q => ∃ c ∈ F ξ, (b.val a).holds (q, c)),
    ?_, ?_⟩
  · intro a p hpos q hq
    have hnot : ¬(b.null a).holds q := fun h => hpos q hq h
    simp only [null, not_forall] at hnot
    obtain ⟨c, hc⟩ := hnot
    simp only [Truth.neg, not_forall, not_not] at hc
    obtain ⟨t, ht, hta⟩ := hc
    obtain ⟨ξ, hξ⟩ := hcov t.2
    refine ⟨t.1, ht.1, ξ, fun z hz => ⟨z, R.refl z, t.2, hξ, ?_⟩⟩
    exact (b.val a).down ⟨hz, le_rfl⟩ hta
  · intro G hG ξ p hp q hq hnull
    obtain ⟨q', hq', hw⟩ := b.exists_witnesses ξ G q
      (fun a ha => (close R _).down hq (hp a ha).2)
    choose! c hcF hc using hw
    obtain ⟨d, hd⟩ := hcen ξ (G.image c) (hG.image c) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_coe.mp hy |> Finset.mem_image.mp
      exact hcF a ha)
    have hall (a : G) : (b.val a.val).holds (q', d) :=
      (b.val a.val).down ⟨R.refl q', hd _ (Finset.mem_image_of_mem c a.property)⟩
        (hc a.val a.property)
    have hfin : #G < κ := (lt_aleph0_of_finite G).trans_le hκ
    have hm := b.inter G hfin (fun a => a.val) (q', d) hall
    exact hnull d (q', d) ⟨hq', le_rfl⟩ hm

end LiftHom

/-- BZ's `LiftFilter` for an ultrapower by a `κ`-complete ultrafilter `D` on `I`, with a
representative `e : I → X` that avoids every set of size `< κ` on a `D`-large set,
gives the Boolean values `b_Ẋ = G.test (Ẋ ∘ e)`. -/
def LiftFilter.toLiftHom {I C : Type u} [Preorder C] {κ : Cardinal.{u}} {D : Ultrafilter I}
    (G : LiftFilter R (pairOrder R C) D Prod.fst) (hD : CompleteAt κ D) (e : I → X)
    (he : ∀ s : Set X, #s < κ → ∀ᶠ i in (D : Filter I), e i ∉ s) : LiftHom R C κ X where
  val a := G.test (fun i => a (e i))
  top t := G.witness (G.contains t) (Eventually.of_forall fun _ => mem_univ _)
  conflict _ _ ha hb := G.conflict ha hb
  decide a t := G.decide (fun i => a (e i)) t
  up t _ _ h := G.up (fun hd => hd.1) t _ _ (fun q hq i => h q hq (e i))
  inter _ hJ a t ha := G.inter hD hJ (fun j i => a j (e i)) t ha
  small s hs t hts := G.conflict hts
    (G.witness (a := complName (fun i => ground R s (e i))) (G.contains t)
      ((he s hs).mono fun _ hi _ _ hm => hi hm))

end ForcingToolkit.BV
