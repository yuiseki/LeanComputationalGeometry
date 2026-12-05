# Submission candidates for Leaps in Bounds

Prepared for review; no pull request has been opened. Everything is on the
`develop` branch of the fork `yuiseki/leaps-in-bounds`, on top of upstream
`819c422` (2026-11-28). Upstream asks for one topic per pull request, so the
commits below are grouped into the pull requests they would make; each group
can be cherry-picked onto upstream `main` on its own (B and D depend on A's
`HeilbronnStrips.lean`, E on the crossing module of C).

## Common facts

- Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`), as pinned by `formal/`.
- Axioms: every certified theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound` (`#print axioms`, and the replay in
  `scripts/check_lean.lean`). No `sorry`, `admit`, custom axiom or
  `native_decide`; `decide +kernel` is used for finite checks.
- Independent verification: `python scripts/verify_certificates.py --dry-run
  <ids>` compiles each proof, replays every declaration of the proof modules
  through the kernel on top of the trusted statements, checks the theorem's
  type against the statement built from the certificate's numbers, and checks
  the axioms. `python scripts/check_certificates.py --allow-pending --new
  <files>` and `sh scripts/build.sh check` are the CI checks. All pass; the
  new certificates show as awaiting verification, as expected until a
  maintainer runs the checkers.
- Palomar: not needed. Every proof builds inside `formal/` against the
  trusted statements, so the certificates are verifiable here rather than
  attested; a Palomar entry would only duplicate the in-repository check.
- Statements and checkers: unchanged. All new files are under
  `formal/LeapsInBounds/Proofs/` and `certificates/`, plus notes.
- AI use: the proofs, the generators of the finite parts and these notes were
  written by Claude (Opus 5.5), an AI agent, in a session directed by the
  account owner; each certificate's `notes` says so. `submitted_by` is
  `yuiseki`, the account that would open the pull requests.
- License: the repository's Apache-2.0 license; nothing is copied from elsewhere.

## A. Heilbronn in a square: upper bounds (`3de8333`)

| Constant | Bound | Theorem | Known | Status before |
| --- | --- | --- | --- | --- |
| `heilbronn-square-3`, `-4` | `≤ 1/2` | `square_upper_3`, `square_upper_4` | `= 1/2` (Goldberg 1972) | literature only |
| `heilbronn-square-{9,11,…,35}` | `≤ 1/(n - 1)` | `square_upper_n` | same (Schwartz 1970) | literature only |

Statement: `SquareRadicalUpperBound n [(1, 1)] d`. Proof: three points in a
rectangle of area `A` span at most `A/2` (ordered by `x`, twice the area is
`(x₂ - x₁)(y₃ - y₂) - (x₃ - x₂)(y₂ - y₁)`); pigeonhole on `m` vertical strips
for `2m + 1` points. Known-bound verification, not new bounds; `H(3)` and
`H(4)` become settled with the existing witnesses. Even `n` is not covered
(see the ledger: Goldberg's printed argument fails in convex position).

## B. Heilbronn in a triangle: upper bounds (`3de8333`, `f524ce0`)

| Constant | Bound | Theorem | Known | Status before |
| --- | --- | --- | --- | --- |
| `heilbronn-triangle-3` | `≤ 1` | `triangle_upper_3` | `= 1` | literature only |
| `heilbronn-triangle-{9..36}` | `≤ 0.16053 … 0.031797` | `triangle_upper_n` | none listed | no upper bound |

`Δ(3) ≤ 1` is an explicit trilinear certificate in barycentric coordinates.
The strip bounds are new on the site but weak: they approach `1/(n - 1)` from
above, while `Δ(n) ≤ 1/(n - 2)` follows from triangulating the hull (not
formalized). The maintainer may prefer to record them as trivial; the gap to
the best lower bounds is large (for example `Δ(9) ∈ [43/784, 0.16053]`).

## C. Rectilinear crossing number: lower bounds (`daf7e02`, `5bb47b7`)

| Constant | Bound | Theorem | Known | Status before |
| --- | --- | --- | --- | --- |
| `rectilinear-crossing-5` | `≥ 1` | `RectilinearCrossingSmall.lower_5` | `= 1` | no verified lower bound |
| `rectilinear-crossing-6` | `≥ 3` | `RectilinearCrossingSmall.lower_6` | `= 3` | no verified lower bound |

First verified lower bounds in the family; with the existing witnesses both
constants are settled. `5bb47b7` adds `crossing_iff` (crossings are
determined by orientations) and a verified crossing counter with Lean upper
bounds for `n = 5, 6`; it exposes `D`, `sg`, `gpClause`, `crossCond` in the
module of `daf7e02`, which changes that module's hash, so both should go in
the same pull request.

## D. Verified checkers and general facts (`c5306f6`, `def89fc`, `11f79d5`, `1f6a8d0`)

No certificates. `HeilbronnCheck` (Lean-verified lower-bound checker with
`decide +kernel`), `HeilbronnRecords` (all 68 certified Heilbronn lower
bounds rechecked by it, about 68 s), `TripleCheck`, `NoThreeInLineCheck`,
`HeilbronnBasic` (invariance, monotonicity, existence of an optimum). Useful
to the project only if the maintainer wants Lean-side checkers; otherwise it
stays in the fork. `HeilbronnRecords` adds about 70 s to a full build.

## Not claimed

- No improved lower bound for any Heilbronn, crossing or no-three-in-line
  constant was found (search results are in the ledger and the family notes).
- Nothing here is a new discovery except the strip bounds of B, which are
  elementary.
