#!/usr/bin/env bash
# Python 3 standard library, one second.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I angles.py
python3 -I figures.py
python3 -I check.py
