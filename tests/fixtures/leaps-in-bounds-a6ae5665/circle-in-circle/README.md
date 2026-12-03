# Leaps in Bounds witness fixtures

These three `points` witness files are copied from
`daniel-munro/leaps-in-bounds` commit
`a6ae5665c5c18bafae09da57a4693987a29082e7` and are used as parser/checker
regressions. The N=1 and N=2 records are checked at their registered rational
container radii. The N=4 witness has registered radius `1 + sqrt(2)`, which the
rational converter does not parse; the regression checks the same rational
centers at radius `5/2`. That is a valid, slightly looser upper-bound witness,
not a certificate of the exact radical optimum.
