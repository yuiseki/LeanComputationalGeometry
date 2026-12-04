# Circle-in-circle external certificates

These are candidate lower-bound certificates for the fixed Leaps in Bounds
snapshot `a6ae5665c5c18bafae09da57a4693987a29082e7`. A portable proof draft now
compiles directly in that snapshot's Lean environment while remaining in this
repository. It imports the external statement and its existing basic geometric
lemmas, then proves the angular argument without importing this library. The
proof was installed in an isolated worktree of that snapshot and all three
certificates passed Leaps' official ingestion checker. No source checkout or
upstream branch was changed, and no pull request was opened. The records below
are therefore verified integration artifacts, but remain unsubmitted.

## Candidate claims

| Constant | Exact value | Installed theorem | Construction / lower-bound route |
|---|---|---|---|
| `circle-in-circle-4` | `1 + √2` | `LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_four` | Square construction for the matching upper bound; general angular lower bound, specialized to four centers |
| `circle-in-circle-6` | `3` | `LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_six` | Regular hexagon construction; the angular bound gives the matching lower bound |
| `circle-in-circle-7` | `3` | `LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_seven` | Center plus radius-2 regular hexagon; the general angular bound specializes to three |

The portable declarations in
`research/LeapsCircleInCircleAngularDraft.lean` have the exact public types:

```lean
LeapsInBounds.CircleInCircle.RadicalLowerBound 4 [(1, 1), (1, 2)] 1
LeapsInBounds.CircleInCircle.RadicalLowerBound 6 [(3, 1)] 1
LeapsInBounds.CircleInCircle.RadicalLowerBound 7 [(3, 1)] 1
```

## Certificate records

The `module` and `theorem` values below match the installed module and passed
the external certificate ingestion workflow. These records are materialized
by `scripts/verify_leaps_circle_in_circle_certificates.sh` in a worktree at
the fixed snapshot.

```yaml
constant: circle-in-circle-4
bound: lower
value: '1+\sqrt{2}'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleLeanCertificate
  theorem: LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_four
submitted_by: yuiseki
date: 2026-12-04
notes: The angular lower-bound proof was formalized in Lean by YuiClaw and adapted from the fixed Leaps in Bounds snapshot; it proves the registered RadicalLowerBound statement directly.
```

```yaml
constant: circle-in-circle-6
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleLeanCertificate
  theorem: LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_six
submitted_by: yuiseki
date: 2026-12-04
notes: The angular lower-bound proof was formalized in Lean by YuiClaw and adapted from the fixed Leaps in Bounds snapshot; it proves the registered RadicalLowerBound statement directly.
```

```yaml
constant: circle-in-circle-7
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleLeanCertificate
  theorem: LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_seven
submitted_by: yuiseki
date: 2026-12-04
notes: The angular lower-bound proof was formalized in Lean by YuiClaw and adapted from the fixed Leaps in Bounds snapshot; it proves the registered RadicalLowerBound statement directly.
```

The matching upper bounds already have exact geometric witnesses in the fixed
Leaps snapshot. This draft focuses on the lower certificates, where a witness
cannot establish optimality. N=4 and N=6 use the general angular bound; N=7
uses its `n ≥ 6` specialization. The complete proof file was checked with
`lake env lean` from the fixed external `formal/` project after building
`LeapsInBounds.Proofs.CircleInCircleBasic`. `RadicalLowerBound` statement
identity is also checked by `research/LeapsInBoundsCompatCheck.lean`. The
reproducible verification command (after installing the snapshot's Python
requirements) is:

```bash
LEAPS_PYTHON=/path/to/leaps/.venv/bin/python \
  systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  -p CPUQuota=400% -- bash scripts/verify_leaps_circle_in_circle_certificates.sh \
  /path/to/leaps-in-bounds-at-a6ae5665c5c18bafae09da57a4693987a29082e7
```

On 2026-12-04, and again on 2026-12-05, the structural check recognized all
three as new lower bounds, and `verify_certificates.py ... --dry-run --base
HEAD` reported `Lean: 3 of 3 ok` and `3 of 3 certificates passed`. On
2026-12-05, the fixed snapshot's complete default `lake build` also succeeded
with `Build completed successfully (18530 jobs)`.
That upstream build emitted existing warnings in unrelated modules (module
system imports and linter warnings); the added module compiled without a
warning. The official check builds the proof
module, compares each theorem with the trusted generated statement, replays
proof declarations through the kernel, and checks the allowed axiom set. The
fixed snapshot's `lean-toolchain` is v4.36.0 and was not modified.
