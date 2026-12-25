# ForcingToolkitCTM

Lean 4.37.0-rc1, Mathlib `d747d52`: the same pins as
DRMacIver/topology-by-example@`bc1c08a`, which provides the countable transitive
models this package is meant to be used with.

## Modules

### `ForcingToolkitCTM.Hausdorff.DyadicCode`

Hausdorff dimension through dyadic codes, on `ℝ` and `ℝ × ℝ`, with Mathlib's
`dimH` and `hausdorffMeasure`. A code is a sequence of finite sets of closed
dyadic cells; it has exponent `b` if level `n ≥ 1` has at most `2^{bn}` cells.

| Declaration | Statement |
|---|---|
| `code_of_dimH_lt_line`, `code_of_dimH_lt_plane` | if `dimH s < b`, then `s` lies in the limsup set of a dyadic code of exponent `b` |
| `code_of_measure_zero` | general form: a `μH[b]`-null set lies in the limsup set of a code of exponent `b`, for any cell system in which a set of diameter `≤ 2^{-m}` meets at most `K` cells of level `m` |
| `dimH_limsup_le`, `dimH_line_code_le`, `dimH_plane_code_le` | the limsup set of a code of (eventual) exponent `b` has dimension `≤ b`; derived from the Hausdorff–Cantelli lemma below |
| `cover1`, `cover2`, `ediam_cell1`, `ediam_cell2` | a set of diameter `≤ 2^{-m}` meets at most 3 (resp. 9) dyadic cells of level `m`; diameters of cells |

Reused, not re-proved: the Hausdorff–Cantelli lemma
`Papers.arxiv_2306_00847.hausdorffMeasure_limsup_eq_zero_of_summable_diam`
(google-deepmind/formal-papers-2023@`b881300`, Apache-2.0).
- Its upstream package is pinned to Lean 4.36.0 with `warningAsError`, so it is
  vendored unchanged under `ForcingToolkitCTM/Vendor/`, keeping its full name.
- Attribution is in the file header and in `NOTICE`.

**Search record (25 Dec 2026).** The two directions above were looked for and not
found as public, reusable statements in:

| Library | Pin | What it has |
|---|---|---|
| Mathlib | `fc4f59e`, `d747d52` | `hausdorffMeasure_le_liminf_tsum`, `hausdorffMeasure_of_dimH_lt`, `dimH_le_of_hausdorffMeasure_ne_top`; nothing on dyadic codes |
| google-deepmind/formal-papers (PaperLib) | | `DyadicBoxDimension` covers box dimension only; `RestrictedProjectionCovering` has private dyadic lemmas tied to its own problem |
| google-deepmind/formal-papers-2023 | | the Hausdorff–Cantelli lemma, which is reused here |
| EgoFakeFantasy/InfinitaryCombinatorics, lanxinge/YesMetaZFC | | no `dimH` at all (code search) |
| DRMacIver/topology-by-example | `bc1c08a` | `dimH` only in statements of open problems and in one textbook chapter |
| xccElephant/zfc-forcing-lean, Flypitch and its Lean 4 ports | | set theory only |

GitHub code search (`gh search code`, Lean) found no other match for any of these queries:
- `dimH limsup dyadic`
- `dimH_lt cover dyadic`
- `dimH limsupSet`
- `net measure dyadic hausdorff`
- `exists cover dyadic hausdorffMeasure zero`
- `Hausdorff Cantelli`

## Build

```
lake exe cache get
lake build
```

CI is `.github/workflows/ctm.yml` at the repository root. It:
- uses the official Lean 4.37.0-rc1 release, with its checksum pinned;
- rejects `sorry`, `admit` and `axiom` declarations;
- checks that the main theorems use only `propext`, `Classical.choice` and `Quot.sound`;
- runs `leanchecker --fresh`.

**Local checks so far.** The module was compiled on Lean 4.36.0 / Mathlib `fc4f59e`, with zero warnings. For that build the vendored lemma was replaced by a stub with the identical signature. On that toolchain the axioms are standard (the stub aside). The first build on 4.37.0-rc1 / `d747d52` is the CI run.
