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

## Licence

Apache-2.0. See LICENSE.

Status: work in progress; modules are added as they are written and checked in CI.
