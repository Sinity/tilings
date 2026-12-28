# Greedy colours of touching squares

> This paper is now part of [*One square of each size*](../one-square-of-each-size/), as Theorems 7 and 8. This page and the PDF stay as they were.

[Paper (PDF)](greedy-colours.pdf)

Place squares of different sizes one at a time, without overlaps, so that each new square touches an earlier one. Give each square the smallest of the colours 1, 2, 3, … that no earlier square next to it has. Henle and Henle asked for the largest colour that can be forced in this way.

**Theorem 1.** There is no largest colour. The smallest number *N*(*h*) of squares that force the colour *h* ≥ 3 satisfies 3(4/3)^(*h*−3) ≤ *N*(*h*) ≤ *F*<sub>*h*+2</sub> − 1 − (*h* mod 2), where *F* are the Fibonacci numbers. So with *n* squares the largest possible colour is between constant multiples of log *n*.

**Theorem 2.** One square of each side 1, 2, 3, … can tile the plane, in a connected order, so that the greedy rule uses every colour.

Eleven squares are enough for the colour 5 (Figure 1 of the paper). Any such tiling can of course be coloured with four colours if they may be chosen freely.

**These are written proofs. Nothing in this folder is formalized in Lean.** Theorem 2 uses Lemma 1 of [One square of each size](../one-square-of-each-size/), which Lean has checked as `OneSquareOfEachSize.lemma_1` in [`Check/OneSquare.lean`](../../Check/OneSquare.lean).

`python3 squares_check.py` builds the pattern for all *h* ≤ 20 with exact integers and tests it, using only the standard library. The proofs do not depend on it. To build the paper, run `pdflatex greedy-colours.tex` twice in this folder.

## Contributions

Sinity directed the project. AI systems found and checked the arguments, and Claude (Opus 5.6, Anthropic) wrote the paper. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
