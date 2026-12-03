# Circle-in-circle external certificate drafts

These are candidate lower-bound certificates for the fixed Leaps in Bounds
snapshot `a6ae5665c5c18bafae09da57a4693987a29082e7`. A portable proof draft now
compiles directly in that snapshot's Lean environment while remaining in this
repository. It imports the external statement and its existing basic geometric
lemmas, then proves the angular argument without importing this library. No
external file is changed and no pull request is opened. The proof has not yet
been installed as a module in Leaps' `formal/` project or run through its
certificate ingestion workflow, so these records remain drafts.

## Candidate claims

| Constant | Exact value | Local theorem | Construction / lower-bound route |
|---|---|---|---|
| `circle-in-circle-4` | `1 + √2` | `LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_four` | Square construction for the matching upper bound; general angular lower bound, specialized to four centers |
| `circle-in-circle-6` | `3` | `LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_six` | Regular hexagon construction; the angular bound gives the matching lower bound |
| `circle-in-circle-7` | `3` | `LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_seven` | Center plus radius-2 regular hexagon; the general angular bound specializes to three |

The portable declarations in
`research/LeapsCircleInCircleAngularDraft.lean` have the exact public types:

```lean
LeapsInBounds.CircleInCircle.RadicalLowerBound 4 [(1, 1), (1, 2)] 1
LeapsInBounds.CircleInCircle.RadicalLowerBound 6 [(3, 1)] 1
LeapsInBounds.CircleInCircle.RadicalLowerBound 7 [(3, 1)] 1
```

## Draft certificate records

The `module` and `theorem` values below match the portable file's namespace and
declaration names. The file still must be added to the external project and
validated by its certificate ingestion workflow before submission.

```yaml
constant: circle-in-circle-4
bound: lower
value: '1+\sqrt{2}'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleAngularDraft
  theorem: LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_four
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Install the checked proof module and run the external certificate workflow before submission.
```

```yaml
constant: circle-in-circle-6
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleAngularDraft
  theorem: LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_six
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Install the checked proof module and run the external certificate workflow before submission.
```

```yaml
constant: circle-in-circle-7
bound: lower
value: '3'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleAngularDraft
  theorem: LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_seven
submitted_by: yuiseki
source: graham-1968
notes: Draft only. Install the checked proof module and run the external certificate workflow before submission.
```

The matching upper bounds already have exact geometric witnesses in the fixed
Leaps snapshot. This draft focuses on the lower certificates, where a witness
cannot establish optimality. N=4 and N=6 use the general angular bound; N=7
uses its `n ≥ 6` specialization. The complete proof file was checked with
`lake env lean` from the fixed external `formal/` project after building
`LeapsInBounds.Proofs.CircleInCircleBasic`. `RadicalLowerBound` statement
identity is also checked by `research/LeapsInBoundsCompatCheck.lean`. The
external certificate ingestion workflow remains unverified.
