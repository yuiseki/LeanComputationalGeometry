#!/usr/bin/env bash
# Install and check the N=4,6,7 Lean certificates in an isolated worktree of
# the fixed Leaps in Bounds snapshot. This intentionally modifies that
# worktree only; it never edits the source checkout or submits a PR.
set -euo pipefail

snapshot=$(cd "${1:?usage: $0 PATH/TO/LEAPS-SNAPSHOT}" && pwd)
expected=a6ae5665c5c18bafae09da57a4693987a29082e7
actual=$(git -C "$snapshot" rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "Expected Leaps snapshot $expected, got $actual" >&2
  exit 1
fi

repo=$(cd "$(dirname "$0")/.." && pwd)
proof="$snapshot/formal/LeapsInBounds/Proofs/CircleInCircleLeanCertificate.lean"
cp "$repo/research/LeapsCircleInCircleAngularDraft.lean" "$proof"
sed -i 's/CircleInCircleAngularDraft/CircleInCircleLeanCertificate/g' "$proof"

write_certificate() {
  local n="$1" value="$2" theorem="$3" suffix="$4"
  cat > "$snapshot/certificates/circle-in-circle/circle-in-circle-${n}-lower-${suffix}.yml" <<YAML
constant: circle-in-circle-${n}
bound: lower
value: '${value}'
kind: lean
lean:
  module: LeapsInBounds.Proofs.CircleInCircleLeanCertificate
  theorem: LeapsInBounds.Proofs.CircleInCircleLeanCertificate.${theorem}
submitted_by: yuiseki
date: 2026-12-04
notes: The angular lower-bound proof was formalized in Lean by YuiClaw and adapted from the fixed Leaps in Bounds snapshot; it proves the registered RadicalLowerBound statement directly.
YAML
}

write_certificate 4 '1+\sqrt{2}' radicalLowerBound_four 1-sqrt2
write_certificate 6 '3' radicalLowerBound_six 3
write_certificate 7 '3' radicalLowerBound_seven 3

python=${LEAPS_PYTHON:-python3}
cd "$snapshot"
"$python" scripts/check_certificates.py --allow-pending --new \
  certificates/circle-in-circle/circle-in-circle-4-lower-1-sqrt2.yml \
  certificates/circle-in-circle/circle-in-circle-6-lower-3.yml \
  certificates/circle-in-circle/circle-in-circle-7-lower-3.yml
LEAN_NUM_THREADS=2 "$python" scripts/verify_certificates.py \
  circle-in-circle-4-lower-1-sqrt2 \
  circle-in-circle-6-lower-3 \
  circle-in-circle-7-lower-3 --dry-run --base HEAD
