# lean-forcing-toolkit

Reusable Lean 4 pieces for forcing, large cardinals and related real analysis that we had to write
because, after searching, they existed nowhere else. Everything that already exists is imported from its
source (Mathlib, google-deepmind/formal-papers, DRMacIver/topology-by-example, SerafimBatzoglou/supercompact-galvin,
xccElephant/zfc-forcing-lean, lanxinge/YesMetaZFC, ...), never copied.

## Layout

The toolkit is a monorepo with one Lake package per sub-directory, because the bases use different toolchains:

| Package | Toolchain | Built on | Contents |
|---|---|---|---|
| `ForcingToolkit/CTM` | Lean 4.37.0-rc1 | DRMacIver/topology-by-example | countable transitive model pieces (reals and dimension inside models) |
| `ForcingToolkit/BV` | Lean 4.36.0 | supercompact-galvin, formal-papers PaperLib, zfc-forcing-lean | large-cardinal, Radin and collapse pieces |

## Rule for adding a module

A module is added only if it does not exist anywhere else. Each module header records the searches made
(libraries checked and search terms) showing that it was not found. If it exists, depend on it instead.

## Licence

Apache-2.0. See LICENSE.

Status: work in progress; modules are added as they are written and checked in CI.
