# Higher Algebra in Lean

We formalize Jacob Lurie’s [*Higher Algebra*, September 18, 2017](https://www.math.ias.edu/~lurie/papers/HA.pdf)
in Lean 4. The [source catalog](catalog/items.csv) lists the numbered items in
source order. Each item has matching paths for its [statement](HASpec/README.md)
and [proof](HABook/README.md).

[Progress](#formalization-progress) · [Contribute](#contribute) · [Build and check](#build-and-check) · [Library structure](#one-package-four-libraries)

## Formalization progress

[![Higher Algebra statement reviews and verified Lean proofs over time](https://raw.githubusercontent.com/higher-category-formalization/synthetic-and-analytic-higher-categories/main/okf/generated/ha.svg)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/generated/progress.md#higher-algebra-in-lean)

The [Hub report](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/generated/progress.md#higher-algebra-in-lean)
gives the counts and exact revision behind the chart. This repository’s
`main` can be ahead of the revision selected by the Hub.

Both curves use the full catalog. **Reviewed** counts items in the
`reviewed`, `linked` and `verified` states. **Verified** counts only
`verified` items. See the [review criteria](docs/reviews.md#records).
For example, follow HA 1.1.1.1 from its [statement](HASpec/Ch01/S01/S01/I001.lean)
to its [proof](HABook/Ch01/S01/S01/I001.lean) and [review record](metadata/1.1.1.1.json).

## Contribute

- **Check a passage.** Compare a [reported discrepancy](https://github.com/higher-category-formalization/.github/blob/main/profile/REVIEW-HA.md)
  with the cited edition and reply on the linked issue. Include the page,
  the claim you checked and your reasoning.
- **Work in Lean.** [Track 04](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
  is active. Start with the Hub’s [ready Track 04 Lean work units](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues?q=is%3Aissue+is%3Aopen+label%3Atrack%3A04-ha+label%3Alane%3Alean+label%3Akind%3Awork-unit+label%3Astatus%3Aready).
  Check prerequisites and [claim one on the Hub](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/parallel-workflow.md#github-claims)
  before editing. Individual holds and the [Rzk library pause](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/30) remain in force.

The [catalog guide](catalog/README.md) explains citation evidence.
Use [provisional classifications](docs/triage.md) to locate statements inside
remarks, examples and definitions. Contributors can revise a reading with evidence.

The project's original work and Lin's contributed [catalog data](catalog/README.md)
are available under the [MIT License](LICENSE). The cited books and upstream
dependencies retain their own terms.

## Build and check

On an item branch, use `python tools/verify.py --worker --base BASE_SHA`.
Use the accepted base commit for BASE_SHA. All new modules are checked
through temporary imports inside `.lake/`. No generated Git files need
to change. See [parallel integration](docs/changes.md) for the merge process.

Use Git, Python 3.10+ and Lean 4.36.0. From this checkout run

```sh
python -B -m unittest discover -s tests
python tools/verify.py --static
python -B tests/acceptance.py
python tools/verify.py
```

The first two commands need no Lean dependencies. The third builds synthetic
examples in a temporary package using only the Lean toolchain. The final
command may download [HTT and ten locked dependencies](docs/dependencies.md)
on a fresh checkout. It builds the four roots, checks installed dependency
versions, import boundaries, axioms, [declaration correspondence](docs/correspondence.md)
and [review digests](docs/reviews.md). A plain Lake build omits the audits.
The bootstrap does not import all of HTT. [HACheck/Smoke.lean](HACheck/Smoke.lean)
is an infrastructure test, excluded from book coverage.

Inspect one item with `python tools/items.py 1.1.4.5`. After a successful
full run, see `.lake/ha-coverage.csv` and `.lake/ha-status.json`. Use
`--require-verified REF` for a specific delivery. A normal passing build
permits unfinished items.

## One package, four libraries

| Layer | Purpose | Local dependencies of individual modules |
| --- | --- | --- |
| [HigherAlgebra](HigherAlgebra/README.md) | Reusable API by subject and mathematical dependency | HigherAlgebra only. Subject-local Defs files may import only other Defs files locally. |
| [HASpec](HASpec/README.md) | Independently reviewed source statements | HASpec and subject-local Defs files |
| [HABook](HABook/README.md) | Proofs of the source statements and comparisons | HASpec, HigherAlgebra and HABook |
| [HACheck](HACheck/Smoke.lean) | Regression tests | Individual modules from all layers |

[Library design and ownership](docs/library.md) explains where to put a shared
API, how to trace its consumers and how to split work without editing an index.
HASpec and HABook keep the same numbered paths from the catalog.

The integrator generates the four public roots on the combined tree.
Library users can import just the
implementation they need. Individual files cannot import any project root
or the upstream aggregates Mathlib, LeanFormalizations or HigherToposTheory.
The audit uses actual module origins, so a different declaration namespace
does not opt a file out. It allows only `propext`, `Classical.choice`
and `Quot.sound` as reported by Lean's axiom collector.

A named theorem of the reviewed target witnesses the source claim. For
an exact match, a second check compares the fully quantified type by
definitional equality. See the [quantum-topology precedent](https://github.com/formal-math-library/quantum-topology/blob/4934c65/library/Check/R0001.lean).
Here the source is a proposition with no placeholder proof. Checking a type
does not validate the translation or close unproved assumptions.

See [AGENTS.md](AGENTS.md) and [role checks](docs/changes.md) before
working in parallel. The [GitHub workflow](.github/workflows/checks.yml)
checks structure and unit tests on PRs and offers a manual Lean fixture.
Integration still requires the full local check on the combined revision.
No shared builder or cache publisher is activated here.
