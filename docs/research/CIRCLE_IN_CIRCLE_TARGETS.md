# Circle-in-circle: external targets and evidence ledger

## Fixed external source

Repository: [`daniel-munro/leaps-in-bounds`](https://github.com/daniel-munro/leaps-in-bounds). The source snapshot below is commit [`a6ae5665c5c18bafae09da57a4693987a29082e7`](https://github.com/daniel-munro/leaps-in-bounds/commit/a6ae5665c5c18bafae09da57a4693987a29082e7), resolved from its `main` ref on 2026-12-03. These links pin the interface used in this research plan:

* [`CircleInCircle.lean`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/formal/LeapsInBounds/Statements/CircleInCircle.lean)
* [`Radical.lean`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/formal/LeapsInBounds/Statements/Radical.lean)
* [`circle_in_circle.py`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/scripts/certificates/families/circle_in_circle.py)
* [`circle-in-circle.csv`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/literature/bounds/circle-in-circle.csv)
* [`coverage.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/literature/coverage.yml)
* [`circle-in-circle.md`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/notes/circle-in-circle.md)
* [`certificates/README.md`](https://github.com/daniel-munro/leaps-in-bounds/blob/a6ae5665c5c18bafae09da57a4693987a29082e7/certificates/README.md)

## Trusted statement and witness boundary

`LeapsInBounds.CircleInCircle.Plane` is `EuclideanSpace ℝ (Fin 2)`. `IsPacking R c` means:

1. `0 ≤ R`;
2. every closed unit disk centered at `c i` is a subset of the closed radius-`R` disk centered at zero;
3. open unit disks at distinct indices are disjoint.

`LowerBound n a` quantifies over every real `R`, every `Fin n → Plane` configuration, and every `IsPacking R c`, concluding `a ≤ R`. `UpperBound n a` exhibits a configuration with `IsPacking a c`. `RadicalLowerBound` and `RadicalUpperBound` specialize these to `radical terms d`, where `radical` is a finite sum of rational multiples of square roots divided by a natural-number denominator.

The existing family checker reads `format: points`, requires the declared number of centers and `R ≥ 1`, then checks each center's squared distance from zero is at most `(R - 1)^2` and each pair's squared distance is at least `4`. This is an exact upper-bound witness checker. It does not prove lower bounds or optimality. The external statement is trusted and is not to be changed.

## Registered literature rows at the fixed SHA

The table below transcribes all lower- and upper-bound rows in `literature/bounds/circle-in-circle.csv`; a dash means the CSV has no row of that kind at this snapshot. These are registered literature values and provenance, not claims that each row has a Lean proof here. `≈` values are decimal approximations in the source.

| n | Registered lower rows | Registered upper rows |
|---:|---|---|
| 1 | 1 (trivial via Friedman) | 1 (trivial via Friedman) |
| 2 | 2 (trivial via Friedman) | 2 (trivial via Friedman) |
| 3 | $1+2\sqrt3/3$ (Graham 1968) | $1+2\sqrt3/3$ (Kravitz 1967) |
| 4 | $1+\sqrt2$ (Graham 1968) | $1+\sqrt2$ (Kravitz 1967) |
| 5 | $1+1/\sin(\pi/5)$ (Graham 1968) | $1+1/\sin(\pi/5)$ (Kravitz 1967) |
| 6 | 3 (Graham 1968) | 3 (Kravitz 1967) |
| 7 | 3 (Graham 1968) | 3 (Kravitz 1967) |
| 8 | $1+1/\sin(\pi/7)$ (Pirl 1969) | $1+1/\sin(\pi/7)$ (Kravitz 1967) |
| 9 | $1+1/\sin(\pi/8)$ (Pirl 1969) | $1+1/\sin(\pi/8)$ (Kravitz 1967) |
| 10 | ≈3.813025631 (Pirl 1969) | ≈3.813025632 (Pirl 1969); $1+2\sqrt2$ (Kravitz 1967) |
| 11 | $1+1/\sin(\pi/9)$ (Melissen 1994b); ≈3.81392 (Pirl 1969) | $1+1/\sin(\pi/9)$ (Kravitz 1967) |
| 12 | ≈4.029601930 (Fodor 2000); ≈3.81392 (Pirl 1969) | ≈4.029601931 (Kravitz 1967) |
| 13 | $2+\sqrt5$ (Fodor 2003); $1+1/\sin(\pi/9)$ (Pirl 1969) | $2+\sqrt5$ (Kravitz 1967) |
| 14 | ≈4.328428554 (Fodor 2003-14); ≈3.9985 (Pirl 1969) | ≈4.328428555 (Goldberg 1971, via Packomania); ≈4.3738 (Kravitz 1967) |
| 15 | $1+\sqrt{6+2/\sqrt5+4\sqrt{1+2/\sqrt5}}$ (Michael 2026); $2+\sqrt5$ (Pirl 1969) | same radical value (Kravitz 1967) |
| 16 | ≈4.615425594873 (Michael 2026); $2+\sqrt5$ (Pirl 1969) | ≈4.615425595 (Goldberg 1971, via Packomania); ≈4.7013 (Kravitz 1967) |
| 17 | ≈4.792033748 (Nor 2026); $2+\sqrt5$ (Pirl 1969) | ≈4.792033749 (Reis 1975); $1+\sqrt2+\sqrt6$ (Kravitz 1967); $1+4\cos(\pi/11)$ (Pirl 1969); ≈4.8085 (Goldberg 1971) |
| 18 | $1+\sqrt2+\sqrt6$ (Nor 2026); ≈4.4722 (Pirl 1969) | $1+\sqrt2+\sqrt6$ (Kravitz 1967) |
| 19 | $1+\sqrt2+\sqrt6$ (Fodor 1999); $1+1/\sin(\pi/11)$ (Pirl 1969) | $1+\sqrt2+\sqrt6$ (Bateman–Erdős 1951) |
| 20 | ≈5.122320736 (Nor 2026); ≈4.69 (Pirl 1969) | ≈5.122320737 (Goldberg 1971, via Packomania); ≈5.1786 (Kravitz 1967) |
| 21 | ≈4.8535 (Pirl 1969) | ≈5.252317476 (Reis 1975) |
| 22 | — | ≈5.439718960 (Reis 1975) |
| 23 | — | ≈5.545204223 (Reis 1975) |
| 24 | — | ≈5.651661092 (Reis 1975) |
| 25 | — | ≈5.76084478 (Reis 1975); ≈5.752824331 (Graham et al. 1998) |
| 26 | — | ≈5.828176537 (Graham et al. 1998) |
| 27 | — | ≈5.906397848 (Graham et al. 1998) |
| 28 | — | ≈6.014938098 (Graham et al. 1998) |
| 29 | — | ≈6.138597905 (Graham et al. 1998) |
| 30 | — | ≈6.197741071 (Graham et al. 1998) |
| 31 | — | $1+2\sqrt7$ (Graham et al. 1998) |
| 32 | — | ≈6.429462971 (Graham et al. 1998) |
| 33 | — | ≈6.486703124 (Graham et al. 1998) |
| 34 | — | ≈6.610957091 (Graham et al. 1998) |
| 35 | — | ≈6.697171092 (Graham et al. 1998) |
| 36 | — | ≈6.746753794 (Lubachevsky–Graham 1997, via Graham et al. 1998) |

The CSV may contain multiple historical rows of different strength; the table preserves them rather than silently selecting one. Any comparison or claim of “best known” must evaluate the expressions and inspect the cited source, not merely choose the most recently written row.

## What is already certified at the snapshot

`notes/circle-in-circle.md` reports that the upper bounds for `n = 1..36` have Packomania point witnesses. Exact witnesses at the listed optimal values are available for `n = 1,2,3,4,6,7,18,19`; other entries use rounded coordinates/radii (and `n = 13` also uses rounded coordinates because of nested radicals). These certify the stated upper values, not matching lower bounds. The same note says lower bounds for `n = 1,2,3` are proved in the external `CircleInCircleBasic.lean`; it gives a second-moment inequality that is valid for all `n` but optimal only through `n = 3`.

`literature/coverage.yml` marks this family `complete` and lists the reviewed source set, while recording gaps in access to the Fodor 2003 paper and Reis 1973 report. “Complete” is a literature-coverage status, not a proof-status flag. The CSV has no registered lower-bound row for `n = 22..36` at this SHA.

## Internal proof targets

| Target | External value | Work in this library | Evidence required |
|---|---|---|---|
| `n = 1` | `R(1) = 1` | Feasibility and lower bound, including arbitrary real `R` | Both directions of the packing iff theorem |
| `n = 2` | `R(2) = 2` | Exact two-center construction and lower bound | General optimality theorem and checked configuration |
| `n = 3` | `R(3) = 1 + 2√3/3` | Equilateral centers and lower bound | Both feasibility and universal lower bound |
| `n = 4` | `R(4) = 1 + √2` | Square centers; general angular lower-bound framework | Exact radical adapter and upper witness |
| `n = 5` | `R(5) = 1 + 1/sin(π/5)` | Regular pentagon and matching lower bound | Exact plain `LowerBound` / `UpperBound` adapters; the trigonometric value is kept outside the external radical syntax |
| `n = 6` | `R(6) = 3` | Regular hexagon and matching lower bound | Exact radical adapter and upper witness |
| `n = 7` | `R(7) = 3` | Center plus a radius-2 regular hexagon; monotonic lower bound from six | Exact radical adapter and upper witness |
| all `n ≥ 2` | angular registered bounds | Unit-disk maximin reduction and angular-distance estimate | General theorem; state `sin`/angle hypotheses explicitly |
| all `n ≥ 1` | area and moment registered bounds | Arbitrary-domain area bound and inner-product moment identity | Measurability/finite-volume hypotheses and separate equality cases |

The fixed-snapshot plain `LowerBound` and `UpperBound` adapters are now present for every
`n = 1..7`. For `n = 4,6,7`, the radical-form statements are also proved. The `n = 5`
optimal value remains exact internally and in the plain external statements; no unsupported
claim is made that its trigonometric expression has the fixed radical syntax.
Candidate N=4,6,7 lower-certificate records and the required external proof-port boundary are
documented in [CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md](CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md).
They are explicitly non-submittable until the proof declarations are ported into the fixed Leaps
project and pass its independent certificate checker.

### Formalization status update (2026-12-03)

Commit `8bee454` connects the cyclic-direction angle bound and the disk pair-distance bound to the
attained `unitDiskMaxSeparation`, proving the general feasibility lower bound
`1 + 2 / max 1 (2 * sin (π/n)) ≤ R` for every `n ≥ 2`. The pair-distance argument handles
configurations containing the origin separately. Commit `d26b6fe` also proves the classical
specializations `1 + 1/sin(π/n) ≤ R` for `2 ≤ n ≤ 6` and `3 ≤ R` for `n ≥ 6`. Commit `86e8766`
proves the exact global optimum for `n = 4`, including the square construction. Exact optima for
`n = 1..7` are now all formalized: `n = 5` uses a regular pentagon (commit `7c3f981`), and
`n = 6,7` use a regular hexagon and a central disk plus that hexagon (commits `3689057`, `1b19bd1`).
The `n = 1..3` exact theorems predate this update. These are formalization milestones for classical
bounds, not new packing records.

The all-`n` tasks formalize known bounds. They do not claim a new numerical record. In particular, `n = 15` has a nested-radical expression not directly represented by the external `radical` syntax (a sum of rational multiples of square roots); `n = 5`'s trigonometric expression also needs a proved algebraic conversion or a conservative rational bound before it can be emitted through that interface.

Although the registered CSV has no lower-bound row for `n = 22..36` at the fixed SHA, the
formal area theorem yields rational corollaries from `Nat.sqrt n`: `R ≥ 4` for `n ≥ 22`, `R ≥ 5`
for `n ≥ 25`, and `R ≥ 6` for `n ≥ 36`. These are certified consequences of the general area
bound, not claims of new literature results.

The fixed formal snapshot at `a6ae5665c5c18bafae09da57a4693987a29082e7` pins Lean and Mathlib
`v4.36.0`; this repository pins `v4.35.0` to remain compatible with its sibling libraries.
The statement modules were built at the pinned external SHA in a temporary v4.36.0 environment.
`research/LeapsInBoundsCompatCheck.lean` compares the actual imported constants with the local
mirror; six `rfl` checks for `IsPacking`, both plain bounds, `radical`, and both Radical bounds
pass. `LeapsInBounds.lean` remains dependency-free in the main project. Two cold full-root builds
were OOM-killed at the systemd scope's 8 GiB memory cap, even when CPU affinity was restricted.
After fetching the pinned Mathlib cache and building each of the 139 external source modules as an
individual target, the ordinary full `lake build` succeeded on 2026-12-04 at the fixed SHA
(18,528 jobs, exit code 0). The external build reported existing linter and module-system warnings;
no external source files were changed. Thus both the statement-level identity check and full project
build are verified, while the full build required staged cache warming to fit this host's resource
limit.

## General formal lower bounds compared with current records

The formally proved general bounds in this repository are the area bound `R(n) ≥ √n`, the
moment bound `R(n) ≥ 1 + √(2(n−1)/n)`, and the angular bound
`R(n) ≥ 1 + 2 / max(1, 2 sin(π/n))` for `n ≥ 2`. Comparing these exact expressions gives the
strongest of this set as follows: `R(1) ≥ 1`; for `n = 2..5`, the angular bound
`1 + 2/(2 sin(π/n))`; for `n = 6..9`, `R(n) ≥ 3`; and for `n = 10..36`, the area bound
`R(n) ≥ √n`. The moment bound is no stronger in these ranges. The formula selection is an
arithmetic comparison of the already-proved inequalities; the Lean theorems remain the source of
the bounds. For `n = 8..36`, compare these with the current best-known Packomania radii listed
above: the lower bounds are respectively `3` for `8,9`, then `√10, √11, …, √36`. Packomania's
table is a best-known construction table, not a lower-bound proof. At the fixed Leaps snapshot,
there are no registered lower-bound rows for `n = 22..36`; the general formal area theorem still
supplies `√n` for each of them.

The following comparison uses the current Packomania `ratio` column (the unit-disk container
radius), read on 2026-12-03, and the strongest general lower bound proved here. The displayed lower
decimal is only for visual comparison; the exact theorem is `3` or `√n` as specified above.

| n | Current best-known upper `R` | Formal general lower bound |
|---:|---:|---:|
| 8 | 3.3047648710 | 3 |
| 9 | 3.6131259298 | 3 |
| 10 | 3.8130256314 | √10 ≈ 3.162 |
| 11 | 3.9238044002 | √11 ≈ 3.317 |
| 12 | 4.0296019301 | √12 ≈ 3.464 |
| 13 | 4.2360679775 | √13 ≈ 3.606 |
| 14 | 4.3284285549 | √14 ≈ 3.742 |
| 15 | 4.5213569647 | √15 ≈ 3.873 |
| 16 | 4.6154255949 | 4 |
| 17 | 4.7920337483 | √17 ≈ 4.123 |
| 18 | 4.8637033051 | √18 ≈ 4.243 |
| 19 | 4.8637033051 | √19 ≈ 4.359 |
| 20 | 5.1223207370 | √20 ≈ 4.472 |
| 21 | 5.2523174750 | √21 ≈ 4.583 |
| 22 | 5.4397189591 | √22 ≈ 4.690 |
| 23 | 5.5452042226 | √23 ≈ 4.796 |
| 24 | 5.6516610918 | √24 ≈ 4.899 |
| 25 | 5.7528243309 | 5 |
| 26 | 5.8281765369 | √26 ≈ 5.099 |
| 27 | 5.9063978474 | √27 ≈ 5.196 |
| 28 | 6.0149380974 | √28 ≈ 5.292 |
| 29 | 6.1385979040 | √29 ≈ 5.385 |
| 30 | 6.1977410709 | √30 ≈ 5.477 |
| 31 | 6.2915026221 | √31 ≈ 5.568 |
| 32 | 6.4294629709 | √32 ≈ 5.657 |
| 33 | 6.4867031236 | √33 ≈ 5.745 |
| 34 | 6.6109570900 | √34 ≈ 5.831 |
| 35 | 6.6971710918 | √35 ≈ 5.916 |
| 36 | 6.7467537934 | 6 |

The strongest lower bounds currently registered in the fixed CSV for `n = 8..21` are the Pirl,
Melissen, Fodor, and 2026 entries shown in the snapshot table above. They substantially exceed
the general bounds for most of that range, so the formal general theory is a baseline rather than
a competitive record bound there. For `n = 22..36`, the gap between the formal `√n` lower bound
and the known construction upper bounds remains open; the three integer consequences `R ≥ 4`
(`n ≥ 22`), `R ≥ 5` (`n ≥ 25`), and `R ≥ 6` (`n ≥ 36`) are exact corollaries, not rounded
numerical claims.

## 2026 computer-assisted results and evidence status

As of 2026-12-03, a paper and supplementary verification materials titled *Equal circles in a
circle: optimal radii for 15, 16, 17, 18, and 20 circles* are publicly available. They claim
matching optimality proofs for `n = 15,16,17,18,20`, using finite subdivisions and exact rational
certificates, and give approximate optimum radii matching the constructions in the table. The
author's accompanying post says the proofs were computer-assisted and involved GPT-6 Astra with
human steering, checking, and rewriting. The paper maps its computations to supplementary Python
and C++ verification programs. This is meaningful public proof evidence, but this audit found no
peer-review or journal-publication status stated in those materials; therefore this ledger labels
these five results **public computer-assisted prepublication claims**, not peer-reviewed results
and not Lean-verified results. The `Michael 2026` / `Nor 2026` labels in the fixed external CSV are
the registry's provenance strings and are not by themselves a review-status classification.

Sources: [the paper and supplementary-material index](https://nor-git.pages.dev/circle-packing/),
[the paper PDF](https://nor-git.pages.dev/circle-packing/paper.pdf),
[the author's October 2026 explanation](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/),
and the [current Packomania equal-circle table](https://www.packomania.com/cci/). Packomania's
2026 update log separately notes an announced computer-assisted proof for `n = 15`; it should not
be mistaken for independent validation of all five cases.

### N = 8..36 proof-status ledger

| n range / cases | Literature evidence in this audit | Status of the best-known radius | LeanComputationalGeometry status |
|---|---|---|---|
| 8–10 | The fixed CSV attributes matching classical lower/upper values to Pirl/Kravitz. | Classical matching bounds are registered. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 11–14 | Matching bounds are registered to Melissen/Fodor and earlier construction sources. | Classical matching bounds are registered. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 15–18, 20 | The fixed CSV has matching 2026 lower entries and classical construction upper entries; the separate 2026 paper provides exact-rational computer-assisted claims and runnable verification materials. | Public computer-assisted prepublication claims; review status not established by the inspected materials. | No case-specific lower-bound proof or import of those certificates. |
| 19 | Fodor's lower result and Bateman–Erdős upper configuration are registered with the same exact radius. | Classical matching bounds are registered. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 21 | Pirl lower entry is about `4.8535`, while the current listed construction upper is about `5.2523`. | The audited sources do not establish matching bounds. | Only the generic lower-bound theorems apply. |
| 22–36 | The fixed Leaps CSV has no lower-bound rows; current Packomania supplies construction upper values. | Best-known constructions only in the sources inspected here; absence of a CSV row is not evidence of novelty or nonexistence of another proof. | Generic area, moment, and angular lower bounds apply; no individual optimality theorem. |

“Registered” means recorded in the pinned Leaps source snapshot, not independently re-proved in this
repository. “Classical matching bounds” records the cited literature attribution and registry
agreement; a full primary-source audit of every historical proof is still outstanding. Exact
optimality is formalized in Lean here only for `n = 1..7`.

The following per-size ledger makes the requested N=8..36 status explicit. `CSV` refers to the
fixed external snapshot above; Packomania upper values are the best-known construction radii
recorded in the preceding comparison table. The “review evidence” column distinguishes published
classical results from public 2026 computer-assisted claims; it does not imply that every historic
proof has been rechecked line by line in this audit.

### Per-size ledger update (2026-12-04)

| N | Best lower evidence / CSV | Best upper construction / CSV | Review evidence | Strongest general Lean lower bound here | Lean status and concrete gap |
|---:|---|---|---|---|---|
| 8 | `1 + 1/sin(π/7)` / registered | 3.3047648710 / registered | Pirl 1969, published | 3 | Only generic bound formalized; port matching lower/upper proof |
| 9 | `1 + 1/sin(π/8)` / registered | 3.6131259298 / registered | Pirl 1969, published | 3 | Only generic bound formalized; port matching proof |
| 10 | ≈3.813025631 / registered | 3.813025632 / registered | Pirl 1969, published | `√10` | Only generic bound formalized; formalize exact optimum |
| 11 | `1 + 1/sin(π/9)` / registered | 3.9238044002 / registered | Melissen 1994b / Kravitz construction, published | `√11` | Only generic bound formalized; formalize matching proof |
| 12 | ≈4.029601930 / registered | 4.029601931 / registered | Fodor 2000 / Kravitz construction, published | `√12` | Only generic bound formalized; formalize matching proof |
| 13 | `2 + √5` / registered | 4.2360679775 / registered | Fodor 2003 / Kravitz construction, published | `√13` | Only generic bound formalized; formalize matching proof |
| 14 | ≈4.328428554 / registered | 4.3284285549 / registered | Fodor 2003 / Goldberg construction, published | `√14` | Only generic bound formalized; formalize matching proof |
| 15 | ≈4.521356964 / registered | 4.5213569647 / registered | Public 2026 computer-assisted claim; peer review not established in inspected material | `√15` | No case-specific formal proof; independently replay/port exact certificate |
| 16 | ≈4.615425594873 / registered | 4.615425595 / registered | Public 2026 computer-assisted claim; peer review not established in inspected material | 4 | No case-specific formal proof; independently replay/port exact certificate |
| 17 | ≈4.792033748 / registered | 4.792033749 / registered | Public 2026 computer-assisted claim; peer review not established in inspected material | `√17` | No case-specific formal proof; independently replay/port exact certificate |
| 18 | `1 + √2 + √6` / registered | same / registered | Public 2026 computer-assisted claim; peer review not established in inspected material | `√18` | No case-specific formal proof; independently replay/port exact certificate |
| 19 | `1 + √2 + √6` / registered | same / registered | Fodor 1999 / Bateman–Erdős 1951, published | `√19` | Only generic bound formalized; formalize matching proof |
| 20 | ≈5.122320736 / registered | 5.1223207370 / registered | Public 2026 computer-assisted claim; peer review not established in inspected material | `√20` | No case-specific formal proof; independently replay/port exact certificate |
| 21 | ≈5.122320736 inherited from N=20's public 2026 claim (CSV's own row: ≈4.8535) | 5.2523174750 / registered | Pirl 1969 lower and Reis 1975 construction are published; stronger inherited value depends on the unreviewed 2026 claim | `√21` | Gap is at most ≈5.1223–5.2523 if the N=20 certificate replays; replay it and improve the lower bound |
| 22 | ≈5.122320736 inherited by monotonicity from N=20's public 2026 claim; no CSV lower row | 5.4397189591 / registered | Reis 1975 construction; inherited lower is public computer-assisted evidence, not peer-reviewed in inspected sources | `√22` | Recheck inherited claim; absence of registry row is not a literature nonexistence claim |
| 23 | ≈5.122320736 inherited by monotonicity from N=20's public 2026 claim; no CSV lower row | 5.5452042226 / registered | Reis 1975 construction; inherited lower is public computer-assisted evidence, not peer-reviewed in inspected sources | `√23` | Same evidence gap; recheck inherited claim and audit sources |
| 24 | ≈5.122320736 inherited by monotonicity from N=20's public 2026 claim; no CSV lower row | 5.6516610918 / registered | Reis 1975 construction; inherited lower is public computer-assisted evidence, not peer-reviewed in inspected sources | `√24` | Same evidence gap; recheck inherited claim and audit sources |
| 25 | ≈5.122320736 inherited by monotonicity from N=20's public 2026 claim; no CSV lower row | 5.7528243309 / registered (stronger row than 5.76084478) | Graham et al. 1998 construction; inherited lower remains a public computer-assisted claim | 5 | Same evidence gap; recheck inherited claim and audit sources |
| 26 | ≈5.122320736 inherited by monotonicity from N=20's public 2026 claim; no CSV lower row | 5.8281765369 / registered | Graham et al. 1998 construction; inherited lower remains a public computer-assisted claim | `√26` | Same evidence gap; recheck inherited claim and audit sources |
| 27 | `√27` from the formal area theorem; no CSV lower row | 5.9063978474 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√27` | No case-specific optimum proof; improve the general bound or establish optimality |
| 28 | `√28` from the formal area theorem; no CSV lower row | 6.0149380974 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√28` | No case-specific optimum proof; improve the general bound or establish optimality |
| 29 | `√29` from the formal area theorem; no CSV lower row | 6.1385979040 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√29` | No case-specific optimum proof; improve the general bound or establish optimality |
| 30 | `√30` from the formal area theorem; no CSV lower row | 6.1977410709 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√30` | No case-specific optimum proof; improve the general bound or establish optimality |
| 31 | `√31` from the formal area theorem; no CSV lower row | `1 + 2√7` / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√31` | No case-specific optimum proof; improve the general bound or establish optimality |
| 32 | `√32` from the formal area theorem; no CSV lower row | 6.4294629709 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√32` | No case-specific optimum proof; improve the general bound or establish optimality |
| 33 | `√33` from the formal area theorem; no CSV lower row | 6.4867031236 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√33` | No case-specific optimum proof; improve the general bound or establish optimality |
| 34 | `√34` from the formal area theorem; no CSV lower row | 6.6109570900 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√34` | No case-specific optimum proof; improve the general bound or establish optimality |
| 35 | `√35` from the formal area theorem; no CSV lower row | 6.6971710918 / registered | Graham et al. 1998 construction; formal area result is the strongest lower bound recorded here | `√35` | No case-specific optimum proof; improve the general bound or establish optimality |
| 36 | 6 from the formal area theorem; no CSV lower row | 6.7467537934 / registered | Lubachevsky–Graham 1997 construction; formal area result is the strongest lower bound recorded here | 6 | No case-specific optimum proof; improve the general bound or establish optimality |

`moment_separation_bound_eq_iff_boundary_centroid_equidistant` now characterizes equality in the
general moment inequality: given the stated separation and radius bounds, equality is equivalent
to all points lying on the boundary, zero centroid, and all distinct pairs having distance `δ`.
The companion `no_large_equidistant_configuration_in_plane` proves that this common-distance
condition cannot hold for `n ≥ 4` in the plane when `δ > 0`.

### Per-value research ledger (`N = 8..36`)

This table expands the grouped status above so each requested cardinality has an explicit
research state. Registered lower values and provenance are in the fixed-CSV table; Packomania
construction radii and the strongest formal general lower bounds are in the comparison table.
The fixed Leaps `coverage.yml` and source records distinguish cited published proofs from
computer-assisted claims. Decimal bounds are rounded source values and should not be read as an
exact gap when a source proves optimality. For `N = 22..36`, “no registry lower row” describes
only the pinned CSV, not the whole literature.

Source records used for these classifications include Pirl's [1969 journal paper](https://doi.org/10.1002/mana.19690400110),
Melissen's [11-circle proof](https://doi.org/10.1007/BF01263647), Fodor's [12-circle paper](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.41/no.2/9.html)
and [13-circle paper](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.44/no.2/b44h2fod.pdf),
Ekanayake–LaFountain's [independent 14-circle proof](https://ijpam.uniud.it/online_issue/202451/10%20Ekanayake-LaFountain.pdf),
Michael's [pinned Lean repository](https://github.com/peleg773/circle-packing-lean/tree/d2a2d68281b7b2e1fd4e1258ade2013c1318d139),
and nor's [paper and verification-material index](https://nor-git.pages.dev/circle-packing/).
The review labels for the 2026 results follow the fixed Leaps coverage audit, which reports them
as not peer reviewed at that snapshot.

| N | Strongest lower evidence in this audit | Registered/construction upper | Proof evidence and review status in this audit | Lean status here | Concrete remaining question |
|---:|---|---|---|---|---|
| 8 | Pirl 1969, `1 + 1/sin(π/7)` | Kravitz 1967, same expression | Pirl's journal paper proves the optimum for `n ≤ 10`; a separate 2026 Zenodo checker claim exists but was excluded from the registry because only its author had replayed it | General bounds only | Formalize the classical case; independently replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24235151) if useful |
| 9 | Pirl 1969, `1 + 1/sin(π/8)` | Kravitz 1967, same expression | Pirl's journal paper proves the optimum; the separate 2026 checker claim is not independently replayed in the fixed audit | General bounds only | Formalize the classical case; independently replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24247460) if useful |
| 10 | Pirl 1969, approximately `3.813025631` | Pirl 1969, approximately `3.813025632`; Kravitz construction also listed | Pirl proves the optimum; the tiny displayed decimal difference is rounding, not an open optimality gap. A separate 2026 checker claim is not independently replayed | General bounds only | Formalize Pirl's case; optionally replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24426068) |
| 11 | Melissen 1994b, `1 + 1/sin(π/9)`; Pirl 1969 also listed | Kravitz 1967, same expression | Melissen's journal paper proves the matching bound and identifies two optimal configurations | General bounds only | Formalize the exact case |
| 12 | Fodor 2000, approximately `4.029601930`; Pirl 1969 also listed | Kravitz 1967, approximately `4.029601931` | Fodor proves the optimum; the registered decimals are rounded values of the exact bound/configuration | General bounds only | Formalize the exact case |
| 13 | Fodor 2003, `2 + √5`; Pirl 1969 also listed | Kravitz 1967, `2 + √5` | Fodor's journal theorem proves the exact optimum | General bounds only | Formalize the exact case |
| 14 | Fodor 2003-14, approximately `4.328428554` | Goldberg 1971 via Packomania, approximately `4.328428555` | Fodor's journal result is recorded via its zbMATH review; Ekanayake–LaFountain (2024) independently prove the optimum. Decimal difference is rounding | General bounds only | Formalize either published lower-bound proof |
| 15 | Michael 2026 nested radical; Pirl 1969 also listed | Kravitz 1967, same nested radical | Public computer-assisted proofs by Michael (Lean), nor (exact arithmetic), and Zii Fave (Lean); not peer reviewed as of the fixed audit | General bounds only; external Lean proof/certificates not imported | Independently replay a certificate or formalize a checker in this repository |
| 16 | Michael 2026, approximately `4.615425594873`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `4.615425595` | Public computer-assisted proofs (Michael's Lean and nor's exact-arithmetic checker); not peer reviewed as of the fixed audit | General bounds only; external Lean proof/certificates not imported | Independently replay a certificate or formalize a checker here |
| 17 | Nor 2026, approximately `4.792033748`; Pirl 1969 also listed | Reis 1975, approximately `4.792033749`; other constructions listed | Public exact-rational computer-assisted proof by nor; not peer reviewed as of the fixed audit | General bounds only; certificate not imported | Independently replay or formalize its checker |
| 18 | Nor 2026, `1 + √2 + √6`; Pirl 1969 also listed | Kravitz 1967, same expression | Public exact-rational proof by nor and a separate external Lean proof by Michael; the 2026 results are not peer reviewed | General bounds only; external proof/certificate not imported | Formalize an independent proof here or replay the exact-rational certificate |
| 19 | Fodor 1999, `1 + √2 + √6`; Pirl 1969 also listed | Bateman–Erdős 1951, same expression | Fodor's journal result proves the matching exact optimum | General bounds only | Formalize the exact case |
| 20 | Nor 2026, approximately `5.122320736`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `5.122320737` | Public exact-rational computer-assisted proof by nor; not peer reviewed as of the fixed audit | General bounds only; certificate not imported | Independently replay or formalize its checker |
| 21 | Pirl 1969, approximately `4.8535` | Reis 1975, approximately `5.252317476` | Pinned registry shows a visible lower/upper gap; primary source status not audited | General bounds only | Find or prove a stronger lower bound and determine optimality |
| 22 | No direct CSV row; `R(22) ≥ R(21) ≳ 4.8535` by monotonicity from Pirl's `n=21` bound | Reis 1975, approximately `5.439718960` | No exact optimum established in audited sources; lower bound follows from the published `n=21` result and monotonicity | General bounds only | Formalize monotonicity transfer; investigate whether a stronger specific lower bound is known |
| 23 | No direct CSV row; `R(23) ≥ R(21) ≳ 4.8535` by monotonicity | Reis 1975, approximately `5.545204223` | No exact optimum established in audited sources; lower bound follows from the published `n=21` result and monotonicity | General bounds only | Formalize monotonicity transfer; investigate stronger specific bounds |
| 24 | No direct CSV row; area bound `R ≥ √24` is stronger than inherited `R(21) ≳ 4.8535` | Reis 1975, approximately `5.651661092` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 25 | No direct CSV row; area bound `R ≥ 5` | Graham et al. 1998, approximately `5.752824331` (also a Reis 1975 construction listed) | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 26 | No direct CSV row; area bound `R ≥ √26` | Graham et al. 1998, approximately `5.828176537` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 27 | No direct CSV row; area bound `R ≥ √27` | Graham et al. 1998, approximately `5.906397848` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 28 | No direct CSV row; area bound `R ≥ √28` | Graham et al. 1998, approximately `6.014938098` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 29 | No direct CSV row; area bound `R ≥ √29` | Graham et al. 1998, approximately `6.138597905` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 30 | No direct CSV row; area bound `R ≥ √30` | Graham et al. 1998, approximately `6.197741071` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 31 | No direct CSV row; area bound `R ≥ √31` | Graham et al. 1998, `1 + 2√7` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 32 | No direct CSV row; area bound `R ≥ √32` | Graham et al. 1998, approximately `6.429462971` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 33 | No direct CSV row; area bound `R ≥ √33` | Graham et al. 1998, approximately `6.486703124` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 34 | No direct CSV row; area bound `R ≥ √34` | Graham et al. 1998, approximately `6.610957091` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 35 | No direct CSV row; area bound `R ≥ √35` | Graham et al. 1998, approximately `6.697171092` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |
| 36 | No direct CSV row; area bound `R ≥ 6` | Lubachevsky–Graham 1997 via Graham et al. 1998, approximately `6.746753794` | No exact optimum or case-specific lower proof located; general area bound is formalized here | General bounds only | Investigate whether sharper lower bounds are known |

For every row, the strongest formal general lower bound in this library is `3` for `N = 8,9`
and `√N` for `N = 10..36`, as shown in the comparison table. For `N = 22,23`, the registered
Pirl `N=21` lower bound transfers by monotonicity and is stronger than `√N`; for `N ≥ 24`, `√N`
is stronger. The pinned CSV has no direct lower row for `N = 22..36`. No case-specific theorem
for `N = 8..36` is present in this library. These are limits of this formalization and source
snapshot, not claims that no stronger proof or source exists.

## Candidate routes to stronger general bounds

This is a formalization-priority assessment, not a claim that any route below has already been
formalized here.

| Method | Mathematical route and likely payoff | Existing connection | Main formalization cost / boundary issue | Priority |
|---|---|---|---|---|
| Oler finite packing inequality | For a finite set with separation at least `2` in a compact convex planar region `C`, scaling Oler's unit-separation inequality gives `n ≤ Area(C)/(2√3) + Perimeter(C)/4 + 1`. Apply it to the radius-`b` disk of admissible centers (`b = R−1`) to get a quadratic lower bound on `R` with the correct asymptotic density constant. | `erodedRegion`, compact maximin, and Mathlib area tools are already present. | Formalize the finite-set inequality and perimeter term, or the elementary simplicial-complex proof of Folkman–Graham; then evaluate area/perimeter for the center container. Compact convexity and low-cardinality degeneracies need explicit cases. | Highest next general-bound target. |
| Pirl angular/radial estimates | Combine cyclic angular gaps with radial constraints to improve on the simple minimum-angle bound for selected `n`. | `AngularOrder`, `RadialDistance`, and exact circle geometry are available; Pirl's [1969 unit-disk minimum-distance paper](https://onlinelibrary.wiley.com/doi/abs/10.1002/mana.19690400110) is the classical source, and the [2026 five-case paper](https://nor-git.pages.dev/circle-packing/paper.pdf) gives a detailed related radial/angular workflow. | Case splits depend on radial types and cyclic order; a reusable theorem is harder than the current all-`n` angle bound. | High for specialized bounds after Oler. |
| Delaunay triangulation and convex-hull area | Sum triangle area or angle constraints over a Delaunay triangulation of the centers, retaining boundary edges explicitly. This can use the existing empty-circle predicates and hull machinery. | `Delaunay.lean`, exact predicates, and polygon area modules already exist. | Cocircular degeneracies require a triangulation convention; packing constraints apply to edges, while useful lower bounds need control of triangle shape and boundary contribution. | Medium; promising for equality/certificate analysis. |
| Voronoi cells | Bound each center's clipped Voronoi cell area from separation, then sum cell areas to cover the center domain. | `Voronoi.lean` and `VoronoiCover.lean` already handle cells and finite convex-polygon coverage. | Unbounded cells and cells clipped by the container boundary do not have the same regular hexagon estimate as interior cells; a rigorous boundary correction is essential. | Medium, after a saturation/boundary decomposition. |
| Contact graph and planar degree counts | Use tangency edges, planarity, and degree restrictions to constrain rigid optimal configurations and certify small cases. | Exact distance predicates and planar subdivision infrastructure are available. | A planar edge bound alone is too weak for a finite packing; non-contact pairs and container contacts must be included, and degeneracies need robust graph extraction. | Medium for small-N rigidity, low as a standalone universal bound. |
| Exact interval branch-and-bound | Partition radial intervals and cyclic orders, exclude boxes by rational necessary conditions, then certify coverage and a finite terminal list. | The rational upper-witness checker is a useful arithmetic starting point; the 2026 public proof package illustrates a complete externally verified workflow. | A lower-bound checker must also verify exhaustive coverage, sound interval enclosures, and termination. This is a substantial new certificate format and should remain separate from the existing upper-witness checker. | Research project; do not conflate with the current checker. |
| SDP / SOS | Encode polynomial consequences of squared-distance and radius inequalities and seek dual certificates. | No existing SDP/SOS dependency or certificate kernel exists in this library. | Real-algebraic preprocessing, exact rational dual certificates, and a small trusted checker would all be new infrastructure. | Exploratory only; no dependency should be added before a concrete certificate exists. |

Oler's inequality is stated for compact convex planar `X` with area `A(X)` and perimeter `P(X)` as
`ρ(X) ≤ (2/√3) A(X) + P(X)/2 + 1` at minimum separation `1`. The scale-two specialization
above follows by applying it to `(1/2) • C`: area scales by `1/4`, perimeter by `1/2`, and
distances by `1/2`. A primary source with this statement and an elementary simplicial-complex
proof is Folkman and Graham, “A Packing Inequality for Compact Convex Subsets of the Plane,”
[Canadian Mathematical Bulletin 12 (1969)](https://doi.org/10.4153/CMB-1969-096-7). This makes Oler
the clearest next P9 target, while its perimeter theorem remains a genuine prerequisite rather
than something implied by the current area bound.
