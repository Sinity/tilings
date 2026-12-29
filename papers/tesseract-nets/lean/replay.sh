#!/usr/bin/env bash
# Run from any directory. Use fresh imports even on repeated runs.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,' | grep -F 6be762c4573d467cf3159beda61a8e74cc269a36
echo '198b8e0aade45d965b31082980ce5d87d184523d45cc6a5ca3e997bc70852de8  ../nets.txt' | sha256sum -c -
python3 -IB generate.py | cmp - Blocks.lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
for module in Assembly Certificate Blocks TesseractNets; do
  lean -o "$work/$module.olean" "$module.lean"
done
lean Audit.lean
