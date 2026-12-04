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
| 21 | ≈4.8535 (Pirl 1969; the public N=20 2026 exact lower claim gives a stronger inherited bound, numerically ≈5.1223) | ≈5.252317476 (Reis 1975) |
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
N=4,6,7 lower-certificate records and the external proof-port boundary are documented in
[CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md](CIRCLE_IN_CIRCLE_CERTIFICATE_DRAFTS.md). The portable
proof module has been installed in an isolated worktree at the fixed Leaps snapshot, and the
official structural checker plus Lean certificate checker both pass for all three. The records
are ready for review or submission; no external PR or source-checkout edit was made.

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
radius), read on 2026-12-04, and the strongest general lower bound proved here. The displayed lower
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

The strongest lower bounds registered in the fixed CSV for `n = 8..21` are the Pirl, Melissen,
Fodor, and 2026 entries shown above. They substantially exceed the general bounds for most of
that range, so the formal general theory is a baseline rather than a competitive record bound
there. The public N=20 exact lower claim also transfers by monotonicity through N=26; for N=27..36,
the formal `√n` area bound is stronger. These lower bounds still leave gaps to the registered
construction upper bounds. The integer consequences `R ≥ 4` (`n ≥ 22`), `R ≥ 5` (`n ≥ 25`), and
`R ≥ 6` (`n = 36`) are proved together by
`circleInCircle_lower_bounds_22_to_36`, not inferred from rounded numerical comparisons. More
generally, `circleInCircle_integer_lower_bound_of_sq_le` converts any natural-square witness
`m^2 ≤ n` into the rational bound `m ≤ R`, while `circleInCircle_rational_lower_bound_of_sq_le`
accepts any scaled integer-square witness. `circleInCircle_milli_lower_bound` instantiates this
with `p = Nat.sqrt (n * 10^6)` and `q = 1000`; it proves the following exact rational consequences
for the requested range. The entries are fractions, so none relies on decimal floating-point
rounding.

| n | Certified lower bound for `R` |
|---:|---:|
| 22 | 4690/1000 |
| 23 | 4795/1000 |
| 24 | 4898/1000 |
| 25 | 5000/1000 |
| 26 | 5099/1000 |
| 27 | 5196/1000 |
| 28 | 5291/1000 |
| 29 | 5385/1000 |
| 30 | 5477/1000 |
| 31 | 5567/1000 |
| 32 | 5656/1000 |
| 33 | 5744/1000 |
| 34 | 5830/1000 |
| 35 | 5916/1000 |
| 36 | 6000/1000 |

## 2026 computer-assisted results and evidence status

As of 2026-12-04, a paper and supplementary verification materials titled *Equal circles in a
circle: optimal radii for 15, 16, 17, 18, and 20 circles* are publicly available. They claim
matching optimality proofs for `n = 15,16,17,18,20`, using finite subdivisions and exact rational
certificates, and give approximate optimum radii matching the constructions in the table. The
author's accompanying post says the proofs were computer-assisted and involved GPT-6 Astra with
human steering, checking, and rewriting. The paper maps its computations to supplementary Python
and C++ verification programs. The PDF and author materials remain public; the author PDF itself
does not state a journal venue or submission status. AI Proof Watch records the result as published
on its platform on 2026-11-12 and last revised 2026-11-23, but that is an archive record rather than
evidence of journal peer review. As of this audit, no journal publication or peer-review record was
located. This ledger therefore labels the five results **public computer-assisted claims with
unestablished journal review status**, not Lean-verified results. The `Michael 2026` / `Nor 2026`
labels in the fixed external CSV are provenance strings, not review-status classifications.

Sources: [the paper and supplementary-material index](https://nor-git.pages.dev/circle-packing/),
[the paper PDF](https://nor-git.pages.dev/circle-packing/paper.pdf),
[the author's October 2026 explanation](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/),
the [AI Proof Watch record and its revision history](https://aiproofwatch.com/updates/equal-circles-in-a-circle-optimal-radii-for-15-16-17-18-and-20-circles-d610dafa),
and the [current Packomania equal-circle table](https://www.packomania.com/cci/cci.html) (last
updated 2026-11-30). Packomania's update log separately notes an announced computer-assisted proof
for `n = 15`; it should not be mistaken for independent validation of all five cases.

### N = 8..36 proof-status ledger

| n range / cases | Literature evidence in this audit | Status of the best-known radius | LeanComputationalGeometry status |
|---|---|---|---|
| 8–10 | Later primary papers attribute matching Pirl results; their accounts differ on whether `n = 10` was proved or its optimum configuration found. Pirl's full text was not inspected. | Classical matching bounds are registered; decimal mismatch at `n=10` is rounding. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 11–14 | Accessible primary text supports Melissen `n=11`, Fodor `n=12,13`, and the independent Ekanayake–LaFountain `n=14` proof; Fodor's original `n=14` text was not located. | Classical matching bounds are registered. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 15–18, 20 | The fixed CSV has matching 2026 lower entries and classical construction upper entries; the separate 2026 paper provides exact-rational computer-assisted claims and runnable verification materials. | Public computer-assisted prepublication claims; review status not established by the inspected materials. | No case-specific lower-bound proof or import of those certificates. |
| 19 | Fodor's lower result and Bateman–Erdős upper configuration are registered with the same exact radius. | Classical matching bounds are registered. | The generic lower bound is formalized; exact optimum is not re-proved here. |
| 21 | Pirl's registered lower row is about `4.8535`; monotonicity also transfers the public N=20 claimed exact lower bound (numerically ≈`5.1223`). The listed construction upper is about `5.2523`. | The inherited stronger lower bound is computer-assisted and not peer-reviewed in the inspected material; matching bounds are not established. | Only the generic lower-bound theorems are formalized here. |
| 22–26 | No direct Leaps lower rows; the public N=20 claimed exact lower bound transfers by monotonicity (numerically ≈`5.1223`). | Upper constructions are registered. The inherited lower evidence is computer-assisted and not peer-reviewed in the inspected material. | General bounds apply; no individual optimality theorem. |
| 27–36 | No direct Leaps lower rows; the formal area bound `R(n) ≥ √n` is stronger than the inherited N=20 claim. | Registered upper constructions; no exact optimum established in the sources inspected here. | General bounds apply; no individual optimality theorem. |

"Registered" means recorded in the pinned Leaps source snapshot, not independently re-proved in this
repository. The primary-text audit above covers the cited classical evidence for `n = 8..14,19`,
with the stated access and attribution limits. It does not audit every source behind the full
`n = 8..36` table: in particular, proof status for `n = 15..18,20` remains the separate
computer-assisted review-status question, while a broader proof/source audit for `n = 21..36`
remains open. Exact optimality is formalized in Lean here only for `n = 1..7`.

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
Melissen's [11-circle proof](https://doi.org/10.1007/BF01263647) (the accessible author copy is [here](https://www.academia.edu/125463335/Densest_packings_of_eleven_congruent_circles_in_a_circle)), Fodor's [12-circle paper](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.41/no.2/9.html)
and [13-circle paper](https://www.maths.tcd.ie/EMIS/journals/BAG/vol.44/no.2/b44h2fod.pdf),
Fodor's 14-circle paper as listed on [his university publication page](https://www.math.u-szeged.hu/~fodorf/publikaciok.htm)
(Studies Univ. Zilina Math. Ser. 16 (2003), no. 1, 25–34; a full text or DOI was not located in this audit),
Ekanayake–LaFountain's [independent 14-circle proof](https://ijpam.uniud.it/online_issue/202451/10%20Ekanayake-LaFountain.pdf), and Fodor's [19-circle paper](https://doi.org/10.1023/A:1005091317243),
Goldberg's classical construction table for `n = 14, 16, 17, 20` ([1971 paper](https://doi.org/10.2307/2688222)), Reis's construction results ([1975 paper](https://doi.org/10.1080/0025570X.1975.11976434)), Kravitz's early constructions ([1967 paper](https://doi.org/10.1080/0025570X.1967.11975768)),
Graham et al.'s computational construction paper ([1998 full text](https://fanchung.ucsd.edu/ron/papers/98_01_circles.pdf)), and Lubachevsky–Graham's [1997 curved-hexagonal construction paper](https://fanchung.ucsd.edu/ron/papers/97_02_curved_hexagonal.pdf),
Michael's [pinned Lean repository](https://github.com/peleg773/circle-packing-lean/tree/d2a2d68281b7b2e1fd4e1258ade2013c1318d139),
and nor's [paper and verification-material index](https://nor-git.pages.dev/circle-packing/).
The review labels for the 2026 results follow the fixed Leaps coverage audit, which reports them
as not peer reviewed at that snapshot.

The accessible primary-text evidence supports the following distinctions. Fodor's 2003 paper says
Pirl proved optimality for `n ≤ 9` and found the optimal configuration for `n = 10`; Fodor's 1999
paper's abstract attributes optimal packings through `n = 10` to Pirl. Thus the literature
attributes the matching `n = 8..10` result to Pirl, but this audit did not inspect Pirl's full
article text and does not resolve that difference in wording. The 1998 Graham et al. paper is a
construction/algorithm paper, not the source used here for a lower-bound proof attribution.
Melissen's accessible article text states that it proves the conjectured `n = 11` optimality;
Fodor's primary papers state and prove the `n = 12`, `13`, and `19` cases. For `n = 14`, the
original Fodor text remains unavailable in this audit, while the independent 2024 paper states and
proves its Theorem 4.1 characterizing the optimum. This closes the proof-evidence audit for the
listed cases without claiming that every original historical source was retrieved. The `n = 27..36` rows are deliberately
worded as “not located in the inspected sources”: the pinned registry and the cited construction
paper do not establish that no sharper result exists. The 2026 `n = 15..20` statuses are likewise
snapshot-specific; this audit does not infer current peer-review status from the age or public
availability of a preprint.

For `n = 21..36`, the primary-source audit distinguishes reported constructions from lower-bound
proofs. Graham et al. (1998, Section 4) call these “best known” packings: they say `n = 21..24`
come from Reis, their own packing for `n = 25` improves Reis's, and their algorithms produce the
listed packings through `n = 65`; the paper describes repeated stochastic searches and does not
claim a global optimality proof for these cases. For `n = 36`, Lubachevsky–Graham (1997) report
the `h(3) - 1` curved-hexagonal variant found by their billiards simulation, not a lower-bound
proof.
One survey-level statement reports optimal packings through `n = 30` and at `n = 36`, but its
cited Nurmela–Östergård paper is [*More Optimal Packings of Equal Circles in a Square*](https://doi.org/10.1007/PL00009472): both its title and problem definition specify a **square container**. Those results do not apply to this circle-container problem. The rows below therefore retain circle-container bounds and mark missing case-specific lower proofs as not found in the inspected sources, rather than importing square-container optimality claims.

| N | Strongest lower evidence in this audit | Registered/construction upper | Proof evidence and review status in this audit | Lean status here | Concrete remaining question |
|---:|---|---|---|---|---|
| 8 | Pirl 1969, `1 + 1/sin(π/7)` | Kravitz 1967, same expression | The 1999 Fodor paper attributes optimal packings through `n = 10` to Pirl; Fodor's 2003 historical account says Pirl proved through 9 and found the `n = 10` optimum. Pirl's article text was not inspected. A separate 2026 Zenodo checker claim was not independently replayed | General bounds only | Formalize the classical case; independently replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24235151) if useful |
| 9 | Pirl 1969, `1 + 1/sin(π/8)` | Kravitz 1967, same expression | Fodor's 2003 paper attributes proof through `n = 9` to Pirl; the article itself was not inspected. The separate 2026 checker claim is not independently replayed | General bounds only | Formalize the classical case; independently replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24247460) if useful |
| 10 | Pirl 1969, approximately `3.813025631` | Pirl 1969, approximately `3.813025632`; Kravitz construction also listed | Later primary literature attributes the optimum to Pirl, though Fodor 2003 phrases this as finding the optimal configuration; the tiny displayed decimal difference is rounding, not an open gap. A separate 2026 checker claim is not independently replayed | General bounds only | Formalize the classical case; optionally replay [Hendren's 2026 certificate](https://doi.org/10.5281/zenodo.24426068) |
| 11 | Melissen 1994b, `1 + 1/sin(π/9)`; Pirl 1969 also listed | Kravitz 1967, same expression | Melissen's accessible article states that it proves the conjectured optimum and identifies two optimal configurations | General bounds only | Formalize the exact case |
| 12 | Fodor 2000, approximately `4.029601930`; Pirl 1969 also listed | Kravitz 1967, approximately `4.029601931` | Fodor's primary paper says it exhibits the densest packing and proves it is Kravitz's conjectured optimum; registry decimals are rounded | General bounds only | Formalize the exact case |
| 13 | Fodor 2003, `2 + √5`; Pirl 1969 also listed | Kravitz 1967, `2 + √5` | Fodor's primary paper states the exact minimum radius and proves the optimal configurations | General bounds only | Formalize the exact case |
| 14 | Fodor 2003-14, approximately `4.328428554` | Goldberg 1971 via Packomania, approximately `4.328428555` | Fodor's original paper is listed bibliographically but its full text was not located. The independent 2024 Ekanayake–LaFountain paper proves its Theorem 4.1 for the optimum; decimal difference is rounding | General bounds only | Formalize the independent published lower-bound proof |
| 15 | Michael 2026 nested radical; Pirl 1969 also listed | Kravitz 1967, same nested radical | Public computer-assisted proofs by Michael (Lean), nor (exact arithmetic), and Zii Fave (Lean); not peer reviewed as of the fixed audit | General bounds only; external Lean proof/certificates not imported | Independently replay a certificate or formalize a checker in this repository |
| 16 | Michael 2026, approximately `4.615425594873`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `4.615425595` | Public computer-assisted proofs (Michael's Lean and nor's exact-arithmetic checker); not peer reviewed as of the fixed audit | General bounds only; external Lean proof/certificates not imported | Independently replay a certificate or formalize a checker here |
| 17 | Nor 2026, approximately `4.792033748`; Pirl 1969 also listed | Reis 1975, approximately `4.792033749`; other constructions listed | Public exact-rational computer-assisted proof by nor; not peer reviewed as of the fixed audit | General bounds only; certificate not imported | Independently replay or formalize its checker |
| 18 | Nor 2026, `1 + √2 + √6`; Pirl 1969 also listed | Kravitz 1967, same expression | Public exact-rational proof by nor and a separate external Lean proof by Michael; the 2026 results are not peer reviewed | General bounds only; external proof/certificate not imported | Formalize an independent proof here or replay the exact-rational certificate |
| 19 | Fodor 1999, `1 + √2 + √6`; Pirl 1969 also listed | Bateman–Erdős 1951, same expression | Fodor's journal abstract explicitly says the paper exhibits the densest packing for 19; the registered matching value is exact | General bounds only | Formalize the exact case |
| 20 | Nor 2026, approximately `5.122320736`; Pirl 1969 also listed | Goldberg 1971 via Packomania, approximately `5.122320737` | Public exact-rational computer-assisted proof by nor; not peer reviewed as of the fixed audit | General bounds only; certificate not imported | Independently replay or formalize its checker |
| 21 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`; the CSV row itself is Pirl 1969, approximately `4.8535`) | Reis 1975, approximately `5.252317476` | Graham et al. (1998, §4) identifies this as a Reis construction. No circle-container lower proof for N=21 was located; the inherited stronger value depends on the unreviewed public N=20 computer-assisted claim | General bounds only | Replay the N=20 certificate and improve the lower bound or establish optimality |
| 22 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`); no CSV lower row | Reis 1975, approximately `5.439718960` | Graham et al. (1998, §4) identifies this as a Reis construction, not an optimality proof. No case-specific circle-container lower proof located | General bounds only | Replay the N=20 certificate; investigate stronger bounds |
| 23 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`); no CSV lower row | Reis 1975, approximately `5.545204223` | Graham et al. (1998, §4) identifies this as a Reis construction, not an optimality proof. No case-specific circle-container lower proof located | General bounds only | Replay the N=20 certificate; investigate stronger bounds |
| 24 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`); no CSV lower row (stronger than `√24`) | Reis 1975, approximately `5.651661092` | Graham et al. (1998, §4) identifies this as a Reis construction, not an optimality proof. No case-specific circle-container lower proof located | General bounds only | Replay the N=20 certificate; investigate stronger bounds |
| 25 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`); no CSV lower row (stronger than area bound `5`) | Graham et al. 1998, approximately `5.752824331` (improves on Reis) | Graham et al. (1998, §4) says its N=25 configuration improves Reis's construction; no circle-container lower proof located. The inherited lower evidence remains computer-assisted and unreviewed in inspected material | General bounds only | Replay the N=20 certificate; investigate stronger bounds |
| 26 | Public N=20 exact lower-bound claim inherited by monotonicity (numerically ≈`5.1223`); no CSV lower row (stronger than `√26`) | Graham et al. 1998, approximately `5.828176537` | Reported among the best configurations found by stochastic search; the paper gives no N=26 optimality proof | General bounds only | Replay the N=20 certificate; investigate stronger bounds |
| 27 | No direct CSV row; area bound `R ≥ √27` | Graham et al. 1998, approximately `5.906397848` | Reported as a best-known search result; no N=27 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 28 | No direct CSV row; area bound `R ≥ √28` | Graham et al. 1998, approximately `6.014938098` | Reported as a best-known search result; no N=28 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 29 | No direct CSV row; area bound `R ≥ √29` | Graham et al. 1998, approximately `6.138597905` | Reported as a best-known search result; no N=29 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 30 | No direct CSV row; area bound `R ≥ √30` | Graham et al. 1998, approximately `6.197741071` | Reported as a best-known search result; no N=30 circle-container lower proof located. Reported N=30 optimality results found in this audit concerned square containers | General bounds only | Investigate whether sharper lower bounds are known |
| 31 | No direct CSV row; area bound `R ≥ √31` | Graham et al. 1998, `1 + 2√7` | Reported as a best-known search result (with an exact distance expression); no N=31 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 32 | No direct CSV row; area bound `R ≥ √32` | Graham et al. 1998, approximately `6.429462971` | Reported as a best-known search result; no N=32 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 33 | No direct CSV row; area bound `R ≥ √33` | Graham et al. 1998, approximately `6.486703124` | Reported as a best-known search result; no N=33 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 34 | No direct CSV row; area bound `R ≥ √34` | Graham et al. 1998, approximately `6.610957091` | Reported as a best-known search result; no N=34 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 35 | No direct CSV row; area bound `R ≥ √35` | Graham et al. 1998, approximately `6.697171092` | Reported as a best-known search result; no N=35 circle-container lower proof located | General bounds only | Investigate whether sharper lower bounds are known |
| 36 | No direct CSV row; area bound `R ≥ 6` | Lubachevsky–Graham 1997, approximately `6.746753794` | `h(3) - 1` curved-hexagonal variant from the billiards simulation; the authors describe it as best found, not as a global optimality proof | General bounds only | Investigate whether sharper lower bounds are known |

For every row, the strongest formal general lower bound in this library is `3` for `N = 8,9`
and `√N` for `N = 10..36`, as shown in the comparison table. Monotonicity transfers the public
N=20 lower-bound claim to N=21..26, where it is stronger than `√N`; for `N ≥ 27`, `√N` is
stronger. The pinned CSV has no direct lower row for `N = 22..36`. No case-specific theorem
for `N = 8..36` is present in this library. These are limits of this formalization and source
snapshot, not claims that no stronger proof or source exists.

## Candidate routes to stronger general bounds

This is a formalization-priority assessment, not a claim that any route below has already been
formalized here.

| Method | Mathematical route and likely payoff | Existing connection | Main formalization cost / boundary issue | Priority |
|---|---|---|---|---|
| Oler finite packing inequality | For unit circles in a radius-`R` container, `n ≤ π(R−1)²/(2√3) + π(R−1)/2 + 1`. | `oler_global_bound` proves the Folkman–Graham functional inequality. `generalPosition_oler_bound_by_hull_sides` gives the classical convex-hull form for general-position points with its perimeter written as the cyclic hull-side length sum. `oler_bound_in_disk` removes general position by perturbation and a limit, including `n = 0,1,2`. `oler_unit_circle_packing_bound` proves the circle specialization for all cardinalities, and `oler_unit_circle_packing_radius_gt_rational_threshold` gives exact rational strict bounds for `n = 22,…,36`. | Extending the direct convex-hull perimeter/Euler specialization to arbitrary degenerate point sets remains open; disk and circle bounds already hold without this extension. | Disk and circle target proved; direct degenerate hull form remains open. |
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
[Canadian Mathematical Bulletin 12 (1969)](https://doi.org/10.4153/CMB-1969-096-7). The global
complex inequality is formalized. A perturbation limit proves its disk-area consequence for
arbitrary finite separated configurations, and scaling gives the unit-circle container bound.
The separate convex-hull perimeter and Euler specialization for degenerate point sets remains open.

### Oler formalization progress

The triangle-angle bridge now includes `pi_div_three_le_angle_of_longest_side`: given a
noncollinear Euclidean triangle and a side at least as long as the other two, its opposite angle is
at least `π/3`. The proof reuses Mathlib's `angle_le_iff_dist_le` and
`pi_div_three_le_angle_of_le_of_le` rather than duplicating the triangle-angle theory.

`LeanComputationalGeometry/Extremal/Packing/Oler.lean` proves Heron's identity directly from the
orientation determinant and Euclidean distances as `heron_identity_of_orient`; the derived
`oler_triangle_inequality_of_points` applies the local triangle estimate to actual point triangles
with ordered side lengths. The lower bound `4 A / √3 + a ≥ b + c` remains available in its
algebraic Heron-hypothesis form as well. The module also proves the quadrilateral side-length
algebra from the area premise `s*t + u*v ≤ 4 A / √3` and sides at least one. The geometric step
deriving that premise from convexity, diagonals, and angles is not yet formalized.
The reusable trigonometric component `sin_pi_div_three_le_of_two_angles` derives both sine bounds
from two lower angle bounds and their sum being at most `π`. The theorem
`oler_quadrilateral_inequality_of_angle_data` combines these estimates with the two-triangle area
formula and side-length algebra, with a right-angle example. Its point-geometry wrapper,
`oler_quadrilateral_inequality_of_diagonal_data`, derives the two angle lower bounds from a shared
longest-diagonal hypothesis in both triangles. The scalar selection lemma
`oler_choose_angle_pair_of_two_triangle_sums` proves that one pair has sum at most `π` from the two
triangle angle-sum identities. The new `quadrilateral_opposite_angle_sum_choice` lifts this to
the actual opposite interior angles of a strictly convex quadrilateral; the alternate pair uses
the angle triangle inequality across the diagonal. The signed-area identity
`orient_sum_eq_of_quadrilateral_diagonal` proves that both diagonal splits have the same signed
double area. Under nonnegative orientation hypotheses,
`oler_quadrilateral_sine_area_eq_orient_of_ccw` identifies one split's sine-area sum with signed
double area, `oler_quadrilateral_sine_area_diagonal_eq` proves the two splits have equal sine-area,
and `oler_quadrilateral_inequality_of_diagonal_data_of_ccw` gives the signed-area local Oler
estimate. `OlerPolygon.lean` derives all four positive orientations and the opposite-angle
selection from the existing `RawPolygon.StrictlyConvex` predicate for a four-vertex ring.
`oler_local_estimate_of_both_diagonals_longest` combines both angle branches and area identities
when both diagonals dominate every side. `oler_local_estimate_of_selected_diagonal` now handles
either single diagonal when it dominates every side and the matching opposite-angle sum is at most
`π`; it does not require the other diagonal to be long. This condition is still restrictive and
has not been derived for general packing cells. The remaining local proof must handle cells
without that condition and derive all needed side constraints from separation. The
unit-square example validates the sufficient condition, while
`Examples.Packing.thinOlerRing_strictlyConvex` gives a strictly convex rational trapezoid whose
two diagonals are both shorter than its long side. Thus no theorem asserting that an arbitrary
convex quadrilateral has a longest diagonal can discharge this hypothesis. The
same trapezoid also has every side at least `1`, while its perimeter exceeds
`4 A / √3 + 2` (where `A` is its area). This formally refutes that perimeter estimate
for arbitrary convex quadrilaterals, even with unit minimum side length; its geometric
hypotheses cannot be dropped. The simplicial-complex counting/Euler argument is now completed:
`PlanarSimplicialComplex.oler_global_bound` proves
`V ≤ (2 / √3) A + P / 2 + χ` for finite complexes with pairwise unit-separated vertices,
including holes, isolated faces, and disconnected components. The two-face deletion derives the
alternate-diagonal comparison from constrained edge-length minimization. A perturbation limit now
proves the disk-area Oler bound for arbitrary configurations, so disk and unit-circle bounds no
longer require the degenerate convex-hull perimeter/Euler specialization. Exact rational thresholds
for `n = 22,…,36` are unconditional for unit-circle packings. The direct convex-hull statement for
arbitrary finite configurations remains open.

At `793deaa`, `exists_planarComplex_of_generalPositionTriangulation` reuses
`exists_triangulation_full` to construct a face-to-face complex with every indexed point as a vertex
and realization equal to the convex hull, under `NoThreeCollinear`. The constructors' triangle
faces and area sum are exposed by `triangles_ofTriangleFamily` and `area_ofTriangleFamily`. At
`2895beb`, disjoint triangle interiors establish injectivity of the triangle-to-carrier map, so the
existing triangulation area sum proves that the complex area equals the convex-hull measure. At
`b7619c5` and `e6f58a9`, the global theorem is applied to get the explicit bridge
`n ≤ (2/√3) * Area(conv hull) + K.perimeter/2 + K.eulerCharacteristic` for separated
general-position input points. These declarations use only the standard three axioms. The perimeter
and Euler terms have not yet been identified with the convex-hull boundary, and no disk lower bound
is claimed. At `e52961b`, `perimeter_eq_sum_singleIncidentEdges` proves that the weighted perimeter
is the length sum of one-triangle edges when all edges belong to a triangle. Triangle-family
complexes satisfy this incidence premise, so the general-position hull bridge now returns that edge
sum explicitly (`899f382`). At `a890d24`, the same construction exposes `F + h + 2 = 2n` and `2E = 3F + B`,
where `B` counts its one-triangle edges. At `c4b3baa`, an audited arithmetic lemma proves
`χ = 1` once `B = h`; establishing that boundary-edge count and matching the edge-length sum to
the convex-hull perimeter remain open, as does handling collinear configurations.

### Folkman–Graham proof review and complex foundation

The primary paper's pages 746–751 have now been checked. Its finite complex is closed under
nonempty faces, and distinct simplexes intersect in a common face. It defines area by summing
2-simplex areas, perimeter as the sum over 1-simplexes of `(2 - e(edge,K)) * length`, where
`e` is the number of incident 2-simplexes, and Euler characteristic as `V - E + F`. The theorem
is proved by choosing, among complexes with the same realization and vertices, one with minimum
total edge length; induction removes a longest edge with incidence 0, 1, or 2. In the two-face
case the common-edge intersection axiom puts the third vertices on opposite sides. The four
remaining edges are shorter than the selected longest edge, and replacing it by the other diagonal
would contradict minimum total length if that diagonal were shorter. Only then can the existing
local quadrilateral estimate apply. This is the needed restriction: the estimate is not asserted
for arbitrary convex quadrilaterals.

`Extremal/Packing/SimplicialComplex.lean` now introduces
`PlanarSimplicialComplex`, a finite family of nonempty affine-independent vertex sets of size at
most three, closed under nonempty subsets and with exact geometric face intersections. Its face
sets include isolated vertices and edges, so the representation is not tied to a convex polygon
or a simply connected realization. It exposes vertex, edge, and triangle sets, the realization,
the sum of triangle areas, and `V - E + F`; face closure proves that triangle edges and vertices
are present. `finite_planarSimplicialComplex` proves that, for a fixed finite indexed point
configuration, only finitely many complexes exist because their finite face set determines all
proof fields. `edgeLength` uses the half-sum over ordered pairs and is proved equal to the
Euclidean endpoint distance on a two-element edge; `edgeLengthSum` sums this over all edges.
`exists_min_edgeLengthSum` now attains a minimum among complexes with the same vertex indices and
the same realization. This is a finite-set argument, not an efficient triangulation algorithm.
`existsUnique_thirdVertex` extracts the unique vertex outside an edge contained in a triangle.
The combinatorial lemma `card_le_two_of_pairwise_negative_products` also proves that
at most two nonzero side labels can be pairwise opposite; this isolates the final counting step
once the geometric sign reversal for incident triangles is established.
`disjoint_triangle_interiors_of_inter_eq_edge` now proves that triangles whose intersection is
exactly a shared side have disjoint interiors, using the strict orientation characterization of
triangle interiors. `PlanarSimplicialComplex.disjoint_triangle_interiors_of_edge_face_pair`
connects that result to the exact geometric intersection axiom for two faces with exactly two
shared indices. The module and public-theorem axiom audit build successfully. The geometric
orientation lemma `orient_lt_zero_of_shared_edge_faces` now proves opposite signs for the two
third vertices. `orient_ne_zero_of_triangle_face` obtains nonzero orientation directly from the
face's stored affine independence, by restricting that independent family to `Fin 3`.
`orient_mul_neg_of_shared_edge_faces` packages the result for either ordering of the two faces.
The separating-functional step uses an explicit determinant identity. The new theorem
`PlanarSimplicialComplex.incidentTriangles_card_le_two` selects the unique third vertex of each
incident face, labels that face by orientation, and derives the global edge-incidence count from
the pairwise negative-product lemma. This proves the 0/1/2 upper bound for incident triangles;
the stronger boundary/interior classification and its use in the deletion induction remain open.
Area/perimeter change formulas, edge flip, induction, and
convex-hull specialization remain unproved. In particular, the area sum is not yet proved equal
to the measure of the realization. Commit `1869c9d` passed the focused module and axiom-audit
build, the full root build (9,206 jobs), and the four-library joint check (9,404 jobs), including
both joint axiom audits and rejection of the false proposition. The joint run matched Lean
`v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `LEAN_NUM_THREADS=1` kept it
within the required 8 GiB/no-swap/400% CPU scope.
The follow-on `finite_planarSimplicialComplex` result is included in `Axioms.lean`. The edge-length
objective and its exact two-vertex interpretation are formalized by `edgeLength`, `edgeLengthSum`,
and `edgeLength_eq_dist`; `exists_min_edgeLengthSum` attains the minimum under equal vertex-index
set and equal geometric-realization constraints. These additions passed the focused module and
public theorem axiom audit, the full root build (9,206 jobs), and a fresh four-library joint check
(9,404 jobs), including both joint axiom audits and rejection of the false proposition. The joint
run matched Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` under the
required resource cap with `LEAN_NUM_THREADS=1`.
For A4, `PlanarSimplicialComplex.exists_longest_edge` now selects a maximum-length edge from any
nonempty edge set. Its axiom guard, focused build, full root build (9,206 jobs), and four-library
check (9,404 jobs, including both joint axiom audits and the false-proposition rejection) passed.
`exists_face_vertices_of_incidentTriangle` identifies the two endpoints and unique third vertex of
an incident face. `exists_two_incident_face_vertices` proves that when an edge has two incident
faces, their third vertices are distinct and have opposite orientation signs. The focused module
and axiom build, full root build (9,206 jobs), and four-library check (9,404 jobs with both audits
and false-proposition rejection) also passed for these extraction results. Proving that the union
is a convex quadrilateral and that flipping the diagonal preserves the complex remains open.

The metric groundwork for the projection part of A4 now lives in `Distance.lean`. The identity
`two_mul_dot_sub_sub` rewrites the edge-direction dot product using three squared distances, and
`dot_sub_endpoint_strict_between` shows that a point distinct from both endpoints and no farther
from either endpoint than the edge length projects strictly between them. Both theorems pass the
public axiom audit and the full root build (9,205 jobs). Their application to third vertices of
incident faces, convexity of the two-face union, and the edge-flip/minimality argument are still
unproved.

The complex now exposes `edgeLength_pair_eq_dist` and
`PlanarSimplicialComplex.triangle_outer_sides_le_of_longest_edge`. The latter uses closure under
faces to make the two outer sides into edges, then applies maximality to compare their lengths
with the incident shared edge. The theorem has an axiom guard, and the full root build including
the audit and examples passed (9,205 jobs). A4 still needs the two-face convexity, flip, and
minimality contradiction.

`PlanarSimplicialComplex.two_incident_third_vertices_project_between` now applies the projection
bound to both third vertices of a two-face edge. It also carries through the opposite orientation
signs and the triangle memberships. The new theorem passes its axiom guard and the full root build
(9,205 jobs). Strict convexity of the resulting quadrilateral and the edge-flip operation remain
unproved.

The determinant identity `orient_mul_sqDist_eq_projected_det` now relates orientations to the
baseline-relative dot-product and signed-area coordinates. It passes the public axiom audit and
the full root build (9,205 jobs), and supplies the algebraic bridge for proving the required
orientation signs from the A4 projection bounds.

The generic result `olerQuadrilateralRing_strictlyConvex_of_projection_bounds` now proves strict
convexity from opposite-side signs and strict interior projections. Its complex-level specialization
`PlanarSimplicialComplex.exists_strictlyConvex_incidentQuadrilateral` applies that result to the
third vertices around a longest edge with two incident faces, choosing their order from their
orientation signs. A rational worked example, the axiom guard, and the full root build pass
(9,205 jobs). The four-library joint check also passed all 9,404 jobs, including both joint axiom
audits, `JointWorld`, and rejection of the deliberately false proposition. A4's edge flip, global
deletion induction, and area/perimeter/Euler change formulas are still open.
