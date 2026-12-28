#!/usr/bin/env bash
# Python 3 standard library and Lean 4.37.1 without Mathlib. About ten seconds.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I check.py
sha256sum -c LEAN.sha256
lean lean/Rectangle.lean
