# lean-forcing-toolkit

Reusable Lean 4 pieces for forcing, large cardinals and related real analysis that we had to write
because, after searching, they existed nowhere else. Everything that already exists is imported from its
source (Mathlib, google-deepmind/formal-papers, DRMacIver/topology-by-example, SerafimBatzoglou/supercompact-galvin,
xccElephant/zfc-forcing-lean, lanxinge/YesMetaZFC, ...), never copied.

## Layout

The toolkit is a monorepo with one Lake package per sub-directory, because the bases use different toolchains:

| Package | Toolchain | Built on | Contents |
|---|---|---|---|
| `ForcingToolkit/CTM` | Lean 4.37.0-rc1 | DRMacIver/topology-by-example | countable transitive model pieces (reals and dimension inside models). First module: `ForcingToolkitCTM.Hausdorff.DyadicCode` (Hausdorff dimension through dyadic codes); see `ForcingToolkit/CTM/README.md` |
| `ForcingToolkit/BV` | Lean 4.36.0 | supercompact-galvin, formal-papers PaperLib, zfc-forcing-lean | large-cardinal, Radin and collapse pieces |

## Rule for adding a module

A module is added only if it does not exist anywhere else. Each module header records the searches made
(libraries checked and search terms) showing that it was not found. If it exists, depend on it instead.

## Modules (BV package)

Build: `cd ForcingToolkit/BV && lake exe cache get && lake build` (Lean 4.36.0, Mathlib `fc4f59e`).
CI: `.github/workflows/bv.yml` (build, sorry scan, axiom audit).

### `ForcingToolkit.BV.Collapse.Tree`

The Foreman–Laver tree of collapses `R(m,l)` (Definition 4.1 of the Erdős #739 paper,
`Javilop/erdos-739-chromatic-interpolation@fc32105`) as a partial order in `Type u`, with the
combinatorial core of its Lemma 4.2: unions of fewer than `m` agreeing conditions
(`Cond.iUnion`, `Cond.exists_lowerBound_directed`), compatibility iff agreement
(`Cond.compat_iff_agree`), the level count (`Cond.card_dom_lt`), restriction to labels below `t`
as a projection (`Cond.exists_le_restrict_eq`), size bounds (`Cond.card_low_lt`, `Cond.card_le`)
and the `l`-chain condition for Mahlo `l` (`Cond.card_antichain_lt`). The search record is in the
module header.

### `ForcingToolkit.BV.Collapse.Subtree`

The subtree of `R(m,l)` at a node `c` of label `κ` as a copy of `R(κ,l)` (`Cond.sub`,
`Cond.embedSub`), `Cond.sub` as a projection (`Cond.exists_le_sub_eq`), and the product
projection `p ↦ (p.restrict t, p.sub)` for `t ≤ lab c` (`Cond.exists_le_restrict_sub`,
`Cond.exists_le_pairLE`): the first projection in the proof of Lemma 5.1 of the #739 paper.

### `ForcingToolkit.BV.Collapse.BZ`

`R(m,l)` as a forcing `Frame` of supercompact-galvin (`frame`): for Mahlo `l` and regular `m`,
`chainBound`, `keepsRegular`, `preserves_of_lt` (cardinals `≥ l`); `directedBelow`,
`closedBelow`, `distributes`, `preserves_of_le` (cardinals `≤ m`); `R(m,l)` forces `l = m⁺`
(`not_preserves`, `forces_eq_succ`, from the root collapses `exists_onto_root`); and the product
projection as a `Projects` statement (`projects_pair`).

### `ForcingToolkit.BV.Collapse.Root`

One-position extensions (`Cond.single`, `Cond.exists_le_val_eq`) and the root positions
`([], b, i, ξ)` that carry the generic functions `m → b` (`rootPos`, `Cond.exists_rootPos_free`).

### `ForcingToolkit.BV.LargeCardinal` (WP-A; over SerafimBatzoglou/supercompact-galvin@e1705c5)

Written in BZ's Boolean-valued forcing language (`Frame`, `Truth`, `SubName`, `LiftFilter`).

* `Huge`: huge cardinals in measure form over BZ samples (`Huge κ l`, `Huge.ofMeasure`), `<l`-supercompactness
  (`scBelow`), inaccessibility of both cardinals, and `TwoHuge.toHuge` from BZ's two-huge hypothesis.
* `Tower`: almost-huge towers in measure form (`Tower κ l`, `AlmostHuge`; Kanamori 24.11, Eskew 2.7), `Huge.tower`
  (a huge cardinal is almost huge with the same target), and the derived normal measure `Huge.normal`.
* `TowerLift`: lifting tower embeddings (direct-limit version of BZ's `LiftFilter`/`Factor`): `Tower.order`,
  `TowerLift` with BZ's lemmas, `TowerLift.toLiftHom`/`forcedCentered` (the centered ideal of Lemma `gap`), and
  `TowerFactor.lift`; the statement `E29` (Eskew 2.9) is still to be proved.
* `TowerLos`: representation facts for tower ultrapowers (pressing down, ordinals and subsets of `j '' δ` are
  represented, `j κ ≤ l`, isomorphisms and regularity reflect), shared by the remaining tower arguments.
* `CollapsePull`: conditions of the Foreman–Laver collapse `R(m,l)` pulled back along partial embeddings of
  coordinates; the restriction `R(m,λ) → R(m,κ)` (`Emb.restrictK`).
* `TowerSample`: tower samples as coordinate embeddings (nice samples, regular labels in order-type form,
  normality for pairs, nodes and positions).
* `TowerIter`: lifting a tower embedding through BZ's two-step iteration `OrderName.iter` from a lift of the first
  step and a generic filter for the second built in the extension (`IterLift.lift`, the two-step part of Eskew 2.9).
* `Centered`: centered sets and `μ`-centered frames (`CenteredBy`), antichain bound
  `CenteredBy.chainBound`, cardinal preservation `CenteredBy.preserves` (via BZ `chain_preserves`),
  and `CenteredIdealOn κ X`, the property `C(κ)` of the #739 paper (§3) on a ground type.
* `ForcedIdeal`: ideals in a forcing extension as Boolean membership (`ForcedIdeal`,
  `ForcedCenteredIdeal` = `C(κ)` in the extension), the ideal generated by a ground family
  (`genMem`), and `ForcedCenteredIdeal.of_records` (ground records as labels).
* `Preserve`: Lemma `preserve` of the paper (Foreman; Tsukuura, Lemma 3.2, case ν = ω):
  `preserve`, `preserve_records`, `preserve_succ` (κ = μ⁺ = 2^μ): a μ-centered forcing keeps the
  generated ideal a `C(κ)` witness.
* `IdealFromLift`: the last step of Lemma `gap` ("Deriving the ideal"): a κ-complete Boolean
  homomorphism `LiftHom` into `RO(R × C)` has a kernel that is forced to be a `C(κ)` ideal when `C`
  is κ-centered (`LiftHom.forcedCentered`); BZ's `LiftFilter` yields such a homomorphism
  (`LiftFilter.toLiftHom`).

## Licence

Apache-2.0. See LICENSE.

Status: work in progress; modules are added as they are written and checked in CI.
