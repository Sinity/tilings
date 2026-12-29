# Tiling a torus with few squares, and long detours in the minimum spanning tree

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](squares-and-detours.pdf) · [LaTeX](squares-and-detours.tex) · [Programs](programs/)

The paper treats two questions from MathOverflow in geometry. The two parts can be read independently.

- **Squares** (Section 2, [question 133946](https://mathoverflow.net/questions/133946)). Every positive integer *n* is a sum of at most four squares, but four or fewer squares with integer sides and total area *n* do not always tile a flat torus, and no bounded number does: the areas *n* ≤ *N* that admit such a tiling with at most *K* squares number O*ₖ*(*N*/√log *N*). The first areas that need more than four and more than five squares are 46 and 143, and O(log *n*) squares always suffice. The paper also determines which three or four real numbers are the sides of such a tiling. A decision procedure and the fact that 46 needs more than four squares [were proved earlier in Lean](https://lefttosolve.com/p/mo-133946).
- **Detours** (Section 3, [question 128602](https://mathoverflow.net/questions/128602)). Let δ be the largest number of edges on a path of the minimum spanning tree of many random points in ℝ^*d*, *d* ≥ 2, between a typical point and one of its Delaunay neighbours. Then P(δ ≥ *m*) ≥ *c*/(*m* log *m*), so already the mean is infinite, and the same holds for every spanning tree of the Delaunay graph. For the minimum spanning tree this lower bound [was proved earlier in Lean](https://lefttosolve.com/p/mo-128602). In the plane δ has a finite moment of some positive order, and the smaller quantity κ that motivated the question, the least number of edges on a path between the two points whose edges are all shorter than their distance, has E κ² = ∞.

Open: the exact tail exponents of δ and κ.

## Proof status

**All theorems have written proofs. There is no Lean proof here.** Two statements of Section 2 rest on exhaustive searches by `few-squares.py`: the least numbers of squares for areas up to 143, in particular that 143 is the first area that needs more than five, and the finite check of planes in Proposition 2.2. That 46 needs more than four squares also follows from Proposition 2.2 with a check by hand. The table in Section 3 is a simulation, and no proof depends on it. A separate AI session of the same model family derived all proofs again and tested the results with programs of its own. Its corrections are included. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later. `detours.py` needs NumPy, `few-squares.py` only the standard library.

```sh
for p in few-squares detours; do python3 -B programs/$p.py; done    # about 15 seconds
```

To typeset the paper, run `pdflatex squares-and-detours.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
