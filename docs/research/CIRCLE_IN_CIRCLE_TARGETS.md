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
pass. `LeapsInBounds.lean` remains dependency-free in the main project. The full external root
library was not built as part of this interface check.
