# Contributor guide

Before planning or claiming, check [scope exceptions](docs/scope-decisions.csv) and live Hub decisions.
Leave ordinary items unmarked. Record only maintainer decisions, one row per
edition, `ref` from `catalog/items.csv` and affected clause (`aspect`).
Use `deferred` for postponement, `external` for an outside premise or
`excluded` for omission. Give the reason and link the Hub decision.
Update or remove a row when superseded. Preserve proof status and unaffected clauses.
Follow the Hub [Book stack handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/staging.md#book-stack-handoff) for dependent drafts.

Read the current [Hub goals](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories#current-project-goals)
and [Track 04](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/29)
before work. Track 04 is active for Lean. Respect individual holds and the
[Rzk library pause](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/30).
[Provisional classifications](docs/triage.md) guide inspection. A citation,
classification or generated row never grants a work claim or coverage credit.
Keep the [accepted dependency baseline](docs/dependencies.md) stable.

Before each nontrivial proof or new prerequisite, [search HTT for reusable
declarations](docs/dependencies.md#find-reusable-htt-results), including work
on paused, deferred and partially formalized items. Check the exact statement
at the HA pin and record what it discharges for the HA consumer. Respect
existing holds and ownership.

## Lean work units

- Choose a `lane:lean` and `track:04-ha` work unit with `status:ready`.
  Check the live prerequisites and competing providers. Wait for
  [Hub claim confirmation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/parallel-workflow.md#github-claims)
  before editing. Record the session, branch, UTC lease, role, exact paths,
  public names, HA base and provider revisions. Use an isolated worktree
  and build directory. Reserve
  shared definitions and common lemmas once, with named consumers. Coordinate
  with their owner. Distribute independent work by file, public name and
  consumer. Keep [shared interfaces stable](docs/library.md#stable-interfaces).
- Use the same suffix in HASpec and HABook. For example, 1.1.1.9 maps to
  `Ch01/S01/S01/I009.lean`, and A.1.2 to `AppA/S01/I002.lean`.
  Follow [library design and ownership](docs/library.md) for HigherAlgebra.
  Use subject-local `Defs.lean` files only for shared interfaces. Search
  pinned dependencies and outstanding work before introducing new names.
  Trace the consumers of existing modules before changing them.
- Begin [blind back-translation](docs/reviews.md#blind-back-translation)
  on a fixed draft while it builds or after compilation. Check every
  hypothesis, universe and clause against the elaborated statement before
  independent approval. Freeze the reviewed revision and its definition
  dependencies. Proof workers must not change the target. A necessary
  correction gets a separate review and a check of affected consumers.
  Independent reviewers may [scope a repeat review](docs/reviews.md#scope-a-repeat-review)
  to the actual change. Digest checks remain mandatory.
- Prove a named result against the target. Record exact, specialized,
  equivalent, conditional and corrected formulations distinctly. Verify
  source fidelity separately from Lean correctness. Keep original errata
  visible. Never use a refuted statement as an available theorem.
- No placeholder proofs, custom axioms or warning suppression. Do not edit
  the lock, shared generated files or coverage totals in an item PR.
  For a changed module run `lake build +HABook.Ch01.S01.S01.I009`
  with the appropriate module name. Run `python tools/verify.py --worker --base BASE_SHA`.
  This builds and audits all current leaves without editing the four public roots.
  Do not regenerate or commit roots on a worker branch.
- The integrator runs `python tools/roots.py --write` once on the combined
  tree, runs `python tools/verify.py` without the worker flag,
  commits the generated files and records evidence on that exact revision.
  Independent review and the Hub gates remain necessary. No deployment or
  change to Hub pins follows from a local pass.
- Follow [the review schema](docs/reviews.md) and run the
  [role and path check](docs/changes.md) against the accepted base before root
  generation. Require `python tools/verify.py --require-verified REF` for
  each item proposed as complete. A green metadata workflow is insufficient.
