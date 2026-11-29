#!/bin/sh
# Batch of Heilbronn searches: random starts and perturbed records, n = 8..36.
# Usage: run_batch.sh OUTDIR SECONDS
out=$1; secs=$2; mkdir -p "$out"
for region in square triangle; do
  for n in $(seq 8 36); do
    echo "$region $n random"
    echo "$region $n perturb"
  done
done | xargs -P 12 -L 1 sh -c '
  region=$0; n=$1; mode=$2
  if [ "$mode" = random ]; then extra=""; else extra="--perturb 0.02"; fi
  python3 -u heilbronn_search.py $region $n 100000 7 --records heilbronn_records_2026-11-29.json \
    --time '"$secs"' $extra --out '"$out"'/$region-$n-$mode.json > '"$out"'/$region-$n-$mode.log 2>&1'
