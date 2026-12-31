# Dependency baseline

This checkout uses Lean 4.36.0. It pins
[HigherToposTheory at 4d9f02a3e](https://github.com/higher-category-formalization/higher-topos-theory/tree/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe)
as its only direct dependency. That is the snapshot used for the comparison
of the 248 HTT items cited by HA. The upstream
[manifest](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/lake-manifest.json)
locks ten packages, including Shared at `add9228c0df77a23adcc9653d123929c556bdde1`
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Retain those exact revisions even if the upstream development branches advance.

## Stable HA baseline

Use the accepted HA checkout's lock throughout a work unit. The Hub's
separate HTT mount can move independently. Propose a coordinated refresh
for a concrete blocked consumer, a correctness or compatibility fix, or
demonstrable consolidation. Check the actual import and hypotheses with
the existing pin first. Record the benefit and affected consumers.

Before a refresh, check storage for both compressed and extracted outputs,
temporary build space and the last usable baseline. Arrange retention of
the pinned release before rotating cache generations. Confirm availability
without downloading an archive just to check its presence. Coordinate
with the builder operator before any shared job or cleanup. Preserve active
builds and rollback artifacts.

For an approved cache restore, check provenance, platform, toolchain,
commit, tree, configuration and archive digest. A digest alone cannot
authenticate an unsigned release. If a suitable trusted archive is missing,
use a local build of the required imports or report the resource gap.
Keep the existing pin until the replacement passes integration checks.

## Find reusable HTT results

An HTT ledger row can stay `planned` even after several of its clauses have
Lean proofs. A pause or scope decision concerns specific work. Read the
existing results without restarting the paused task. Follow the Hub
[worker preflight](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/work.md#worker-preflight)
for the exact HA goal and each new prerequisite.

1. Start with [catalog/edges.csv](../catalog/edges.csv) for explicit citations.
   Search the pinned HTT checkout by type and alternative names even when
   there is no citation. Read both `lean_declarations` and `notes` in
   `docs/ledger.csv`, then inspect the declaring module and its examples.
   Check [scope decisions](https://github.com/higher-category-formalization/higher-topos-theory/blob/main/docs/scope-decisions.csv)
   and [the scope discussion](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5290)
   separately. A proposal alone changes no proof status.
2. Search [HTT pull requests](https://github.com/higher-category-formalization/higher-topos-theory/pulls)
   and [Hub issues](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues)
   by reference, module and mathematical term. Include drafts, closed PRs,
   handoffs and relevant branch revisions. Compare with HTT main and the
   revision in HA’s manifest. A merged result can still be newer than the pin.
3. Test the closest result in a small Lean client importing its specific
   module. Apply it with the HA statement’s universes and hypotheses. Record
   the revision, declaration, consumer and first remaining premise in the
   existing work unit. Preserve attribution. If a needed result is only on
   another revision, link it and coordinate with its owner or request a
   [baseline refresh](#stable-ha-baseline). Keep the item’s lock unchanged.

For example, from the HA root with dependencies present, trace HA 1.3.2.5
to a usable part of HTT 5.5.8.21.

```sh
htt=.lake/packages/HigherToposTheory
git -C "$htt" rev-parse HEAD
grep '^1\.3\.2\.5,HTT,' catalog/edges.csv
grep '^5\.5\.8\.21,' "$htt/docs/ledger.csv"
git -C "$htt" grep -n 'theorem projective_iff_preservesSimplicialColimits' -- HigherToposTheory
```

### Examples at the baseline above

- **Projectivity.** [HTT 5.5.8.21](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/HigherToposTheory/Chapter5/AbelianSimplicialProjectivity.lean#L249-L255)
  supplies `AbelianSimplicialProjectivity.projective_iff_preservesSimplicialColimits`
  in the `HigherToposTheory` namespace. [HA #185](https://github.com/higher-category-formalization/higher-algebra/blob/4945e39a6e9e172d87cf0ca1e2a5472293442bbb/HABook/Ch01/S03/S02/I005.lean#L17-L24)
  uses it for the set-valued Hom clause of [HA 1.3.2.5](../HASpec/Ch01/S03/S02/I005.lean).
  The space-valued assertion for the ordinary nerve needs a separate argument.
  [HTT #2652](https://github.com/higher-category-formalization/higher-topos-theory/pull/2652)
  also contains a test for degreewise Hom to invert normalized quasi-isomorphisms.
  That later result alone does not identify derived mapping spaces.
- **Presentable categories.** For HA §4.8, search beyond direct citations.
  [HTT 5.5.3.9](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/HigherToposTheory/Chapter5/PresentableColimitPreservingFunctors.lean#L76-L90)
  already gives `isIndAccessible_and_admitsSmallColimits_funLL` for categories
  of colimit-preserving functors. The later
  [exists_universal_tensorProduct](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/HigherToposTheory/Chapter5/PresentableTensorProduct.lean#L1326-L1340)
  gives the binary universal property. It is absent from this pin and leaves
  the coherent symmetric monoidal structure in all arities to be supplied.

## Evidence for this revision

- The [Book root run](https://github.com/higher-category-formalization/higher-topos-theory/actions/runs/51994750911)
  passed its Python and root generation checks. It does not run the Lean build.
- The [public cache manifest](https://pub-61199f833e894b3a98ffa1e00018d306.r2.dev/higher-topos-theory/v4.36.0/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/manifest.json)
  reports that root, build and audit passed on Linux x86_64. Its commit, Git tree
  and configuration digests matched the local checkout. The receipt is unsigned.
  The HA bootstrap does not install this archive or rebuild the full HTT library.
- The inherited package revisions, Lake configuration digest and Lean toolchain
  are unchanged from the previous baseline. Lake resolved all eleven Git
  packages. The four HA libraries built with warnings treated as errors,
  and the declaration audit passed without importing the HTT aggregate.
- Compared with [the previous snapshot](https://github.com/higher-category-formalization/higher-topos-theory/tree/49aa15618acb953ee3f1f2df92f300e5260f7d8f),
  four cited HTT items moved from planned to proved (5.5.3.8, 7.2.2.11,
  7.2.2.12 and 7.3.4.7). The eight citation rows that reference them
  now reflect those statuses. HTT 5.4.1.2 remains partial. The cited
  refutations are unchanged. Review hypotheses before using these results.

| Input | Digest |
| --- | --- |
| Git tree | `52cba7fb6193b8a8e1242e01819600dd5ed587eb` |
| HTT lake-manifest.json, SHA-256 | `52dca5ed8fa70d6098b444fa9465e33e4a2bb13cb8871868e3942071d918c972` |
| HTT lakefile.toml, SHA-256 of file name, NUL byte and content | `b91ecbdb83d3e4841192a0ccf09779e19b38e2ddc4bfa6ff156a2808d0e7203a` |
| HTT docs/ledger.csv, SHA-256 | `2e5002e6a1b517a7ffe2f6cc727a1645f75cc50e1f40143ab6a9a5f003077229` |

## Refresh procedure for maintainers

For a normal checkout use the committed manifest and run the repository
verification command. Lake can fetch missing Git checkouts. Import only
individual HTT modules when a future item needs them.

To change the baseline, first select a verified upstream commit. Compare
the toolchain, the lock and the affected source statements, including changes
to refutations. Update the full commit in `lakefile.toml` and regenerate the
lock from this package. To skip automatic Mathlib binary downloads during
the update, set `MATHLIB_NO_CACHE_ON_UPDATE=1` for this command only.

```sh
lake update HigherToposTheory
```

Review the complete manifest diff. Recheck the affected HA items and verify
the combined tree before integration. Keep the HA build directory separate
from the HTT dependency's build directory. Never run the HTT archive
installer against the HA package root.
