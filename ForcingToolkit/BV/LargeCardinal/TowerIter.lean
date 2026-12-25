/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0 license.

# Lifting a tower embedding through a two-step iteration (WP-A item T2 (d), part 2)

Eskew's Lemma 2.9 (Erdős #739 paper v2, Javilop/erdos-739-chromatic-interpolation@fc32105,
§5) lifts the tower embedding through `P * Q̇` in two steps: the `j(P)`-generic `Ĝ` lifts
`j` to `V[G]`, and a filter `K̂ ⊆ j(Q)` built in `V[Ĝ]`, generic over `M[Ĝ]` and containing
`j '' K`, lifts it to `V[G][K]`. This file proves the second step in BZ's language
(SerafimBatzoglou/supercompact-galvin@e1705c5): the two-step iteration is BZ's
`OrderName.iter` (`WeakBounds/Terms.lean`), and

* `IterLift G A π₂`: the `T`-name `K̂` for a filter on `j(A)`, read through the first lift
  `G`: it contains `j(π₂ c)`, is directed and meets every dense set of `M[Ĝ]` given at a
  stage, with the comparisons forced by `G`-accepted conditions.
* `IterLift.lift`: then `Ĝ * K̂` is a `TowerLift` for `A.iter` (the product of the two
  lifts, closed upwards).

* `E29.of_iter`: a `TowerFactor` for the first step and an `IterLift` over it give `E29`.

What remains of Eskew 2.9 is to build `K̂` (master conditions from `(κ,λ)`-niceness, as in
BZ's `OrderName.generic_master`, and `λ` dense sets) and the first factor for
`j(R(m,κ)) = R(m,λ)`.

## Search record (25 Dec 2026, before writing)
* BZ `WeakBounds/Terms.lean`: `OrderName`, `iter`, `Term`, `eval` (term projection),
  `generic_master` (master names); used. BZ lifts through iterations by forcing the second
  generic with a closed term order (`AdmitsLifts`), not by building it; no analogue of this
  file there.
* `gh search code --language lean`: "two-step iteration" generic 0, "iteration" lift
  embedding 0 (outside BZ).
-/
module

public import ForcingToolkit.BV.LargeCardinal.TowerLift
public import WeakBounds.Terms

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

/-- Locality of an event: reading `x ∩ m` instead of `x` changes nothing. -/
local syntax "loc" : tactic
macro_rules
  | `(tactic| loc) => `(tactic| first
      | rfl
      | (simp (disch := stage_le) only [Rep.at_inter, inter_Iio_inter_Iio]))

variable {κ l : Cardinal.{u}} {P C C' : Type u} {R : Frame P} {T : Frame C} {𝒯 : Tower κ l}

/-- The second step of a lift through `P * Q̇`: a `T`-name for a filter on `j(A)`, read
through the first lift `G` (Eskew 2.9, the filter `K̂`). -/
structure IterLift {π₁ : C → P} (G : TowerLift R T 𝒯 π₁) (A : OrderName R C')
    (π₂ : C → C') where
  accepts : Rep l C' → Truth T
  contains : ∀ c γ, (accepts (γ, fun _ => π₂ c)).holds c
  directed : ∀ {c u v}, (accepts u).holds c → (accepts v).holds c →
    ∃ d, T.le d c ∧ ∃ k, (accepts k).holds d ∧ ∃ p, (G.accepts p).holds d ∧
      ∀ᶠ x in (𝒯.measure (max (max k.1 p.1) (max u.1 v.1)) : Filter (Set (Points l))),
        (A.le (k.at x) (u.at x)).holds (p.at x) ∧ (A.le (k.at x) (v.at x)).holds (p.at x)
  generic : ∀ (γ : Points l) (D : Set (Points l) → C' → Truth R),
    (∀ y p c', ∃ q, R.le q p ∧ ∃ c'', (A.le c'' c').holds q ∧ (D y c'').holds q) →
    ∀ c, ∃ d, T.le d c ∧ ∃ w, (accepts w).holds d ∧ ∃ p, (G.accepts p).holds d ∧
      ∀ᶠ x in (𝒯.measure (max γ (max w.1 p.1)) : Filter (Set (Points l))),
        (D (x ∩ Iio γ) (w.at x)).holds (p.at x)

namespace IterLift

variable {π₁ : C → P} {G : TowerLift R T 𝒯 π₁} {A : OrderName R C'} {π₂ : C → C'}
  (K : IterLift G A π₂)

/-- `Ĝ * K̂`: representatives above a pair of accepted ones. -/
def accepts' (w : Rep l (P × C')) : Truth T :=
  close T (fun t => ∃ a, (G.accepts a).holds t ∧ ∃ b, (K.accepts b).holds t ∧
    ∀ᶠ x in (𝒯.measure (max w.1 (max a.1 b.1)) : Filter (Set (Points l))),
      A.iter.le (a.at x, b.at x) (w.at x))

theorem lift_directed {c : C} {u v : Rep l (P × C')} (hu : (K.accepts' u).holds c)
    (hv : (K.accepts' v).holds c) :
    ∃ d, T.le d c ∧ ∃ w, (K.accepts' w).holds d ∧ 𝒯.Below A.iter w u ∧
      𝒯.Below A.iter w v := by
  obtain ⟨d, hd, a, ha, b, hb, hab⟩ := hu c (T.refl c)
  obtain ⟨z, hz, a', ha', b', hb', hab'⟩ := hv d hd
  obtain ⟨z₁, hz₁, k₂, hk₂, p, hp, hk₂e⟩ := K.directed ((K.accepts b).down hz hb) hb'
  obtain ⟨z₂, hz₂, k₁, hk₁, e₁, e₂⟩ :=
    G.directed ((G.accepts a).down (T.trans hz₁ hz) ha) ((G.accepts a').down hz₁ ha')
  obtain ⟨z₃, hz₃, k, hk, e₃, e₄⟩ := G.directed hk₁ ((G.accepts p).down hz₂ hp)
  set μ := max (max u.1 v.1) (max (max a.1 b.1) (max (max a'.1 b'.1)
    (max (max k₂.1 p.1) (max k₁.1 k.1)))) with hμ
  let w : Rep l (P × C') := (μ, fun x => (k.at x, k₂.at x))
  have hwat (x : Set (Points l)) : w.at x = (k.at x, k₂.at x) := by
    simp only [w, Rep.at]
    rw [inter_Iio_inter_Iio (by stage_le), inter_Iio_inter_Iio (by stage_le)]
  refine ⟨z₃, T.trans hz₃ (T.trans hz₂ (T.trans hz₁ (T.trans hz hd))), w, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨t, T.refl t, k, (G.accepts k).down ht hk, k₂,
      (K.accepts k₂).down (T.trans ht (T.trans hz₃ hz₂)) hk₂,
      Eventually.of_forall fun x => ?_⟩
    rw [hwat]
    exact A.iter.refl _
  all_goals
    have E₁ := 𝒯.ev_up (ε := μ) (by stage_le) (fun _ => by loc) hab
    have E₂ := 𝒯.ev_up (ε := μ) (by stage_le) (fun _ => by loc) hab'
    have E₃ := 𝒯.ev_up (ε := μ) (by stage_le) (fun _ => by loc) hk₂e
    have F₁ := e₁.at (ε := μ) (by stage_le)
    have F₂ := e₂.at (ε := μ) (by stage_le)
    have F₃ := e₃.at (ε := μ) (by stage_le)
    have F₄ := e₄.at (ε := μ) (by stage_le)
    refine Tower.Below.of (ε := μ) (by stage_le)
      ((((((E₁.and E₂).and E₃).and F₁).and F₂).and F₃).and F₄ |>.mono ?_)
    rintro x ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, f₁⟩, f₂⟩, f₃⟩, f₄⟩
    rw [hwat]
  · refine ⟨R.trans f₃ (R.trans f₁ h₁.1), ?_⟩
    exact A.trans ((A.le _ _).down f₄ h₃) ((A.le _ _).down (R.trans f₃ f₁) h₁.2)
  · refine ⟨R.trans f₃ (R.trans f₂ h₂.1), ?_⟩
    exact A.trans ((A.le _ _).down f₄ h₄) ((A.le _ _).down (R.trans f₃ f₂) h₂.2)

theorem lift_generic (γ : Points l) (A' : Set (Points l) → P × C' → Prop)
    (hA' : ∀ y p, ∃ q, A.iter.le q p ∧ A' y q) (c : C) :
    ∃ d, T.le d c ∧ ∃ w, (K.accepts' w).holds d ∧
      ∀ᶠ x in (𝒯.measure (max γ w.1) : Filter (Set (Points l))), A' (x ∩ Iio γ) (w.at x) := by
  -- The names `D y c''`: some condition above one in the generic pairs with `c''` in `A'`.
  obtain ⟨d, hd, w₂, hw₂, p, hp, hDe⟩ := K.generic γ
    (fun y c'' => close R (fun q => ∃ q', R.le q q' ∧ A' y (q', c'')))
    (by
      intro y p c'
      obtain ⟨⟨q, c''⟩, ⟨hq, hc⟩, hA⟩ := hA' y (p, c')
      exact ⟨q, hq, c'', hc, fun q₁ hq₁ => ⟨q₁, R.refl q₁, q, hq₁, hA⟩⟩) c
  set γ₂ := max γ (max w₂.1 p.1) with hγ₂
  -- Meet, in `Ĝ`, a witness or a condition incompatible with `p`.
  obtain ⟨d', hd', w₁, hw₁, hEe⟩ := G.generic γ₂
    (fun y q => ¬ (close R (fun q => ∃ q', R.le q q' ∧ A' (y ∩ Iio γ) (q', w₂.at y))).holds
        (p.at y) ∨ (∃ q', R.le q q' ∧ A' (y ∩ Iio γ) (q', w₂.at y)) ∨
        ¬ ∃ r, R.le r q ∧ R.le r (p.at y))
    (by
      intro y q₀
      by_cases hg : (close R (fun q => ∃ q', R.le q q' ∧ A' (y ∩ Iio γ) (q', w₂.at y))).holds
          (p.at y)
      · by_cases hc : ∃ r, R.le r q₀ ∧ R.le r (p.at y)
        · obtain ⟨r, hr₁, hr₂⟩ := hc
          obtain ⟨r', hr', hA⟩ := hg r hr₂
          exact ⟨r', R.trans hr' hr₁, Or.inr (Or.inl hA)⟩
        · exact ⟨q₀, R.refl q₀, Or.inr (Or.inr hc)⟩
      · exact ⟨q₀, R.refl q₀, Or.inl hg⟩) d
  obtain ⟨d'', hd'', k₁, hk₁, f₁, f₂⟩ := G.directed hw₁ ((G.accepts p).down hd' hp)
  set μ := max γ₂ (max w₁.1 k₁.1) with hμ
  -- At stage `μ`, almost every sample has a witness above `w₁`.
  have key : ∀ᶠ x in (𝒯.measure μ : Filter (Set (Points l))),
      R.le (k₁.at x) (w₁.at x) ∧
        ∃ q', R.le (w₁.at x) q' ∧ A' (x ∩ Iio γ) (q', w₂.at x) := by
    have E₁ := 𝒯.ev_up (ε := μ) (by stage_le) (fun _ => by loc) hDe
    have E₂ := 𝒯.ev_up (ε := μ) (by stage_le) (fun _ => by loc) hEe
    have F₁ := f₁.at (ε := μ) (by stage_le)
    have F₂ := f₂.at (ε := μ) (by stage_le)
    refine (((E₁.and E₂).and F₁).and F₂).mono fun x ⟨⟨⟨h₁, h₂⟩, g₁⟩, g₂⟩ => ⟨g₁, ?_⟩
    simp (disch := stage_le) only [Rep.at_inter, inter_Iio_inter_Iio] at h₂
    rcases h₂ with h₂ | h₂ | h₂
    · exact (h₂ h₁).elim
    · exact h₂
    · exact (h₂ ⟨k₁.at x, g₁, g₂⟩).elim
  have key' : ∀ᶠ x in (𝒯.measure μ : Filter (Set (Points l))),
      R.le (k₁.at (x ∩ Iio μ)) (w₁.at (x ∩ Iio μ)) ∧
        ∃ q', R.le (w₁.at (x ∩ Iio μ)) q' ∧
          A' (x ∩ Iio μ ∩ Iio γ) (q', w₂.at (x ∩ Iio μ)) :=
    key.mono fun x hx => by simpa (disch := stage_le) only [Rep.at_inter, inter_Iio_inter_Iio]
  -- The witness, chosen pointwise.
  classical
  let q' (y : Set (Points l)) : P :=
    if h : ∃ q', R.le (w₁.at y) q' ∧ A' (y ∩ Iio γ) (q', w₂.at y) then h.choose else w₁.at y
  have hq' {y : Set (Points l)} (h : ∃ q', R.le (w₁.at y) q' ∧ A' (y ∩ Iio γ) (q', w₂.at y)) :
      R.le (w₁.at y) (q' y) ∧ A' (y ∩ Iio γ) (q' y, w₂.at y) := by
    simp only [q', h, ↓reduceDIte]
    exact h.choose_spec
  let w : Rep l (P × C') := (μ, fun y => (q' y, w₂.at y))
  refine ⟨d'', T.trans hd'' (T.trans hd' hd), w, ?_, ?_⟩
  · intro t ht
    refine ⟨t, T.refl t, k₁, (G.accepts k₁).down ht hk₁, w₂,
      (K.accepts w₂).down (T.trans ht (T.trans hd'' hd')) hw₂, ?_⟩
    refine 𝒯.ev_up (ε := max w.1 (max k₁.1 w₂.1)) (m := μ) (by stage_le)
      (Q := fun x => A.iter.le (k₁.at x, w₂.at x) (w.at x)) (fun _ => by loc) ?_
    refine key'.mono fun x ⟨h₁, h₂⟩ => ?_
    obtain ⟨h₃, -⟩ := hq' h₂
    have e₁ : k₁.at (x ∩ Iio μ) = k₁.at x := Rep.at_inter _ (by stage_le) _
    have e₂ : w₂.at (x ∩ Iio μ) = w₂.at x := Rep.at_inter _ (by stage_le) _
    refine ⟨?_, ?_⟩
    · change R.le (k₁.at x) (q' (x ∩ Iio μ))
      rw [← e₁]
      exact R.trans h₁ h₃
    · change (A.le (w₂.at x) (w₂.at (x ∩ Iio μ))).holds (k₁.at x)
      rw [e₂]
      exact A.refl _ _
  · refine 𝒯.ev_up (ε := max γ w.1) (m := μ) (by stage_le)
      (Q := fun x => A' (x ∩ Iio γ) (w.at x)) (fun _ => by loc) ?_
    refine key'.mono fun x ⟨_, h₂⟩ => ?_
    obtain ⟨-, h₃⟩ := hq' h₂
    change A' (x ∩ Iio γ) (q' (x ∩ Iio μ), w₂.at (x ∩ Iio μ))
    rwa [inter_Iio_inter_Iio (by stage_le)] at h₃

/-- `Ĝ * K̂` lifts the tower embedding through the two-step iteration `A.iter`. -/
def lift : TowerLift A.iter T 𝒯 (fun c => (π₁ c, π₂ c)) where
  accepts := K.accepts'
  contains c γ := fun d hd => ⟨d, T.refl d, (γ, fun _ => π₁ c), (G.accepts _).down hd
    (G.contains c γ), (γ, fun _ => π₂ c), (K.accepts _).down hd (K.contains c γ),
    Eventually.of_forall fun _ => A.iter.refl _⟩
  directed := K.lift_directed
  generic := K.lift_generic

end IterLift

/-- Eskew 2.9 in two steps: a tower factor for the first forcing (when `T` is `j(P)` itself,
e.g. `j(R(m,κ)) = R(m,λ)`) and a second-step filter built over it give the conclusion `E29`
for the two-step iteration. -/
theorem E29.of_iter {π₁ : C → P} {A : OrderName R C'} {π₂ : C → C'}
    (F : TowerFactor R T 𝒯 π₁) (K : IterLift F.lift A π₂) :
    E29 A.iter T 𝒯 (fun c => (π₁ c, π₂ c)) :=
  ⟨K.lift⟩

end ForcingToolkit.BV
