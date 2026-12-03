# Circle-in-circle external certificate drafts

These are candidate lower-bound certificates for the fixed Leaps in Bounds
snapshot `a6ae5665c5c18bafae09da57a4693987a29082e7`. They are drafts for a
future upstream proof port; no external file is changed and no pull request is
opened. The proofs in this repository use this library's internal geometry
development, which the Leaps certificate checker does not import. The YAML
records below therefore identify the intended public claim and theorem name,
but are not yet ingestible certificates until the proof module is ported into
Leaps' `formal/` project and passes its certificate checker.

## Candidate claims

| Constant | Exact value | Local theorem | Construction / lower-bound route |
|---|---|---|---|
| `circle-in-circle-4` | `1 + √2` | `LeapsInBoundsCompat.radicalLowerBound_four` | Square construction for the matching upper bound; general angular lower bound, specialized to four centers |
| `circle-in-circle-6` | `3` | `LeapsInBoundsCompat.radicalLowerBound_six` | Regular hexagon construction; the angular bound gives the matching lower bound |
| `circle-in-circle-7` | `3` | `LeapsInBoundsCompat.radicalLowerBound_seven` | Center plus radius-2 regular hexagon; lower bound follows from the six-disk lower bound and monotonicity |

Each local declaration has the corresponding public type:

```lean
LeapsInBoundsCompat.RadicalLowerBound 4 [(1, 1), (1, 2)] 1
LeapsInBoundsCompat.RadicalLowerBound 6 [(3, 1)] 1
LeapsInBoundsCompat.RadicalLowerBound 7 [(3, 1)] 1
```

## Draft certificate records

The `module` and `theorem` values below are proposed names in the external
project. They must be replaced with the actual ported declarations before
these records can be submitted.

```yaml
constant: circle-in-circle-4
bound: lower
value: '1+\sqrt{2}'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCirclePacking
  theorem: LeapsInBounds.Proofs.CircleInCirclePacking.lower_four
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Port and independently check the angular lower-bound proof before submission.
```

```yaml
constant: circle-in-circle-6
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCirclePacking
  theorem: LeapsInBounds.Proofs.CircleInCirclePacking.lower_six
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Port and independently check the angular lower-bound proof before submission.
```

```yaml
constant: circle-in-circle-7
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCirclePacking
  theorem: LeapsInBounds.Proofs.CircleInCirclePacking.lower_seven
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Port and independently check the six-to-seven monotonicity proof before submission.
```

The matching upper bounds already have exact geometric witnesses in the fixed
Leaps snapshot. This draft focuses on the lower certificates, where a witness
cannot establish optimality. N=4 and N=6 use the local general angular bound;
N=7 reuses the N=6 lower bound. `RadicalLowerBound` statement identity is
checked against the fixed external source in
`research/LeapsInBoundsCompatCheck.lean`. That identity check does not verify a
future external proof module.
