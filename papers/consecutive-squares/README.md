# Consecutive squares in disjoint rectangles

[Paper, version 4 (PDF)](paper/consecutive-squares.pdf) · [Statement](Challenge.lean) · [Lean proof](Solution.lean) · [Provenance](formalization.yaml) · [Original question](https://mathoverflow.net/questions/332294) · [Left to Solve submission](https://github.com/lefttosolve2/open-math-agents/pull/331009)

[Hexagon 2612.05604](https://hexagonmath.org/2612.05604) · [Diderot](https://projectdiderot.com/papers/32f9df6c-a97f-4053-973f-44a0c1f9383b) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000118&version=2). Since version 2 the paper prints the proof that Lean checks. The first version cited two theorems from the literature that the proof does not need.

Take exactly one square of each side length from 1 through *n*. Bernardo Recamán Santos asked whether, for some *n* greater than two, these squares can be split into at least two groups, each containing at least two squares and each tiling a rectangle.

**Yes, for every sufficiently large *n*.** The proof is checked in Lean. It gives no practical estimate of the smallest example.

<p align="center"><img src="paper/block.svg" width="420" alt="A block of 25 squares of consecutive sizes, 46 to 70, with pale gaps along the edges"></p>

One building block: every size from 46 to 70 appears once. The pale gaps are later filled with smaller squares.

## How the construction works

A difficulty with filling a gap is that a square of the right size might already be in use. We set aside tiled rectangles with a square attached along one whole edge. Removing that square shortens its rectangle while preserving a valid tiling.

The remaining large sizes are arranged in grids with narrow gaps at the edges, and the gaps are filled with distinct smaller squares taken from perfect squared rectangles. Finally, for each unused size we put one square in the middle of a new board and borrow the surrounding squares from the reserves. The arithmetic of the construction guarantees that each borrowed square is available and requested only once.

## Verification

`Challenge.lean` states the result with real coordinates, and at the end with integer coordinates: each group lies in its rectangle, the squares have pairwise disjoint interiors, and the areas agree. `Solution.lean` proves `Consecutive.all_large` (every sufficiently large *n*) and `OMA.solution` (some *n* > 2). `IntegerCheck.lean` states and proves the first of these with natural-number coordinates (`ConsecutiveInteger.all_large`): by `Integer.lean`, squares with integer sides that tile a rectangle can also be placed at integer coordinates in it. The repository pins Lean and Mathlib 4.37.1.

```sh
lake exe cache get
lake build
lake env comparator comparator.json   # or the Palomar submission workflow
```

On 23 December 2026 we checked all three theorems, `Consecutive.all_large`, `OMA.solution` and `ConsecutiveInteger.all_large`, on our own machine. Comparator compared them with `Challenge.lean` and accepted the proofs with Lean's kernel, and the independent checkers NanoDa and con-ron accepted the exported proofs. They use only `propext`, `Classical.choice` and `Quot.sound`. The single-file version of the same proof also passed the [Left to Solve checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/50759479981).

Sections 8 to 12 of the paper follow the Lean proof and use its constants. They need neither primes in arithmetic progressions nor primitive divisors. A remark at the end of Section 12 sketches what these two theorems would add; it is not in Lean.

`python3 paper/verify.py` independently checks the finite inputs with exact integers and the standard library only: the square templates, the three donor rectangles, and the separation conditions of Sections 7 and 13. For Section 7 it checks the 66 templates per palette used in the proof, and also a second, greedy choice that the proof does not need. It ends with `All finite checks passed.`

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [The small squares cannot stay together](https://github.com/Sinity/connected-squares): in no tiling of the plane by different squares are the squares 1, …, *n* connected for all *n* ≤ 25 at once.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): deleting up to seven tiles never changes the gcd of the sides.

## Sources and contributions

- Bernardo Recamán Santos posed the question in 2019. The definition of `Tiles` and the existential statement are max-otc's Left to Solve formalization.
- Square templates come from Stuart Anderson's catalogues of simple perfect squared squares, orders 27, 28 and 29.
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2) developed the mathematics; Codex agents produced the Lean proof, the checker, the first version of the text and Figures 1 and 2. Claude (Opus 5.6) rewrote Sections 8 to 12 after the Lean proof, revised Sections 1 and 4 to 7, extended the checker and drew Figure 3. No human mathematical review is claimed, and no claim of historical priority is made.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
