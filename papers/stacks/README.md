# Stacking distinct squares in strips of width 1 through 61

Sinity · 28 December 2026 · [Paper](stacks.pdf) · [Source](stacks.tex) · [Constructions](stacks.txt)

The conjectured values in [OEIS A350417](https://oeis.org/A350417), contributed by Antoine Beaulieu and Pontus von Brömssen, are all optimal. [Air-crypto](https://github.com/lefttosolve2/open-math-agents/issues/170089#issuecomment-7314878571) had confirmed this before, on 1 December 2026, by another exhaustive search, and [Vioano](https://github.com/lefttosolve2/open-math-agents/issues/170089#issuecomment-7327395311) added the widths 62 and 63. Each size is available once, full support is required and filled rows stay in place. The proof combines a narrower-strip induction with exhaustive search.

From this directory run

    sha256sum -c SHA256SUMS
    python3 -IB stacks.py

Use Python 3.10 or later, a writable directory and GCC with C++17 as c++. The driver builds stack.cc in a temporary directory, checks the output against stacks.txt, replays all drawings and compares widths 1 through 17 with the slower search in stack.py. Each line contains width, height, search calls, status and a list of zero-based left coordinate and side pairs in placement order. The drawings establish lower bounds. The upper bounds depend on the written exclusion argument and the exhaustive program. The executable has a 42-second timeout and a limit of 125 million calls. Either limit fails the check. For the paper run pdflatex stacks.tex three times with TeX Live 2025.

AI systems developed the argument, programs and text under Sinity's direction. No formal verification, independent human review or claim of priority. Text under CC BY 4.0, code under Apache 2.0.
