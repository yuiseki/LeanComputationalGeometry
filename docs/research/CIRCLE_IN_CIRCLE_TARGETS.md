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
| `n = 5` | `R(5) = 1 + 1/sin(π/5)` | Regular pentagon and matching lower bound | Exact internal trigonometric theorem; determine whether external radical syntax can express it |
| `n = 6` | `R(6) = 3` | Regular hexagon and matching lower bound | Exact radical adapter and upper witness |
| `n = 7` | `R(7) = 3` | Center plus a radius-2 regular hexagon; monotonic lower bound from six | Exact radical adapter and upper witness |
| all `n ≥ 2` | angular registered bounds | Unit-disk maximin reduction and angular-distance estimate | General theorem; state `sin`/angle hypotheses explicitly |
| all `n ≥ 1` | area and moment registered bounds | Arbitrary-domain area bound and inner-product moment identity | Measurability/finite-volume hypotheses and separate equality cases |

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
pass. `LeapsInBounds.lean` remains dependency-free in the main project. Two later full-root builds
were OOM-killed at the systemd scope's 8 GiB memory cap, including one run pinned to a single CPU.
The actual statement modules and six definitional identity checks pass, but a successful full
external build is not verified in this environment.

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

`moment_separation_bound_eq_iff_boundary_centroid_equidistant` now characterizes equality in the
general moment inequality: given the stated separation and radius bounds, equality is equivalent
to all points lying on the boundary, zero centroid, and all distinct pairs having distance `δ`.
The companion `no_large_equidistant_configuration_in_plane` proves that this common-distance
condition cannot hold for `n ≥ 4` in the plane when `δ > 0`.

### Per-value research ledger (`N = 8..36`)

This table expands the grouped status above so each requested cardinality has an explicit
research state. Registered lower values and provenance are in the fixed-CSV table; Packomania
construction radii and the strongest formal general lower bounds are in the comparison table.
“Review status not audited” means this work has not verified the cited primary paper's
publication or proof status; it is not a claim that the result is unreviewed. For `N = 22..36`,
“no registry lower row” describes only the pinned CSV, not the whole literature.

| N | Strongest registered lower evidence | Registered/construction upper | Proof evidence and review status in this audit | Lean status here | Concrete remaining question |
|---:|---|---|---|---|---|
| 8 | Pirl 1969, `1 + 1/sin(π/7)` | Kravitz 1967, same expression | Classical attribution; primary proof/review status not audited | General bounds only | Recheck primary lower-bound source and formalize the case if needed |
| 9 | Pirl 1969, `1 + 1/sin(π/8)` | Kravitz 1967, same expression | Classical attribution; primary proof/review status not audited | General bounds only | Recheck primary source and exact case proof |
| 10 | Pirl 1969, approximately `3.813025631` | Pirl 1969, approximately `3.813025632`; Kravitz construction also listed | Close registry decimals do not establish exact equality; primary proof/review status not audited | General bounds only | Establish the exact relation between the cited lower and upper certificates |
| 11 | Melissen 1994b, `1 + 1/sin(π/9)`; Pirl 1969 also listed | Kravitz 1967, same expression | Classical attribution; primary proof/review status not audited | General bounds only | Recheck sources and formalize the exact case if needed |
| 12 | Fodor 2000, approximately `4.029601930`; Pirl 1969 also listed | Kravitz 1967, approximately `4.029601931` | Decimal entries are not machine-checked equality; primary proof/review status not audited | General bounds only | Verify exact source statements and a certified lower proof |
| 13 | Fodor 2003, `2 + √5`; Pirl 1969 also listed | Kravitz 1967, `2 + √5` | Matching exact expressions registered; source access/proof audit incomplete | General bounds only | Inspect primary lower-bound proof and formalize it |
| 14 | Fodor 2003-14, approximately `4.328428554` | Goldberg 1971 via Packomania, approximately `4.328428555` | Near-matching decimals registered; primary proof audit incomplete | General bounds only | Verify the exact value/certificate behind the rounded entries |
| 15 | Michael 2026 nested radical; Pirl 1969 also listed | Kravitz 1967, same nested radical | Public computer-assisted prepublication claim with exact-rational verification materials; review status not established | General bounds only; certificate not imported | Audit certificate independently or formalize its checker |
| 16 | Michael 2026, approximately `4.615425594873`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `4.615425595` | Public computer-assisted prepublication claim; review status not established | General bounds only; certificate not imported | Verify its finite certificate independently |
| 17 | Nor 2026, approximately `4.792033748`; Pirl 1969 also listed | Reis 1975, approximately `4.792033749`; other constructions listed | Public computer-assisted prepublication claim; review status not established | General bounds only; certificate not imported | Verify its finite certificate independently |
| 18 | Nor 2026, `1 + √2 + √6`; Pirl 1969 also listed | Kravitz 1967, same expression | Public computer-assisted claim and exact matching classical construction recorded; 2026 review status not established | General bounds only; certificate not imported | Audit classical lower proof and newer certificate independently |
| 19 | Fodor 1999, `1 + √2 + √6`; Pirl 1969 also listed | Bateman–Erdős 1951, same expression | Matching exact classical expressions registered; primary proof audit incomplete | General bounds only | Inspect and formalize lower-bound proof |
| 20 | Nor 2026, approximately `5.122320736`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `5.122320737` | Public computer-assisted prepublication claim; review status not established | General bounds only; certificate not imported | Verify its finite certificate independently |
| 21 | Pirl 1969, approximately `4.8535` | Reis 1975, approximately `5.252317476` | Pinned registry shows a visible lower/upper gap; primary source status not audited | General bounds only | Find or prove a stronger lower bound and determine optimality |
| 22 | No lower row in pinned CSV | Reis 1975, approximately `5.439718960` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 23 | No lower row in pinned CSV | Reis 1975, approximately `5.545204223` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 24 | No lower row in pinned CSV | Reis 1975, approximately `5.651661092` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 25 | No lower row in pinned CSV | Graham et al. 1998, approximately `5.752824331` (also a Reis 1975 construction listed) | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 26 | No lower row in pinned CSV | Graham et al. 1998, approximately `5.828176537` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 27 | No lower row in pinned CSV | Graham et al. 1998, approximately `5.906397848` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 28 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.014938098` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 29 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.138597905` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 30 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.197741071` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 31 | No lower row in pinned CSV | Graham et al. 1998, `1 + 2√7` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 32 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.429462971` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 33 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.486703124` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 34 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.610957091` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 35 | No lower row in pinned CSV | Graham et al. 1998, approximately `6.697171092` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |
| 36 | No lower row in pinned CSV | Lubachevsky–Graham 1997 via Graham et al. 1998, approximately `6.746753794` | No case-specific lower-bound source verified in this audit | General bounds only | Search primary literature and certify a useful lower bound |

For every row, the strongest formal general lower bound is `3` for `N = 8,9` and `√N` for
`N = 10..36`, as shown in the comparison table. No case-specific theorem for `N = 8..36` is
present in this library. These questions are open tasks for this audit, not claims that no proof
or source exists.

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
