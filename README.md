# Tilings by squares, triangles and tesseract nets

Can you tile the plane with one square of each side 1, 2, 3, …? Yes, as Frederick and James Henle proved in 2008. This repository has four papers on questions of this kind: tilings by squares or triangles of different sizes, and squares cut into different squares. Their main theorems are proved in Lean 4; each paper says exactly which. A fifth paper asks how few squares tile a torus. Its second part is about random trees, and all its proofs are written. A sixth paper is about solid tiles of space, made from the nets of the four-dimensional cube.

<p align="center"><img src="papers/one-square-of-each-size/quarter-plane.svg" width="420" alt="The first four steps of a tiling of the quarter-plane. A square board in the corner doubles again and again, and the tiles 1, 2, 3 and 4 sit in the middle of new regions"></p>

One square of each side 1, 2, 3, … fills a quarter of the plane: the finished board doubles again and again, and each time the smallest unused square goes into the middle of a new region. The drawing is not to scale.

## Papers

| Paper | What it proves | In Lean | Published |
|---|---|---|---|
| [**One square of each size**](papers/one-square-of-each-size/) ([PDF](papers/one-square-of-each-size/one-square-of-each-size.pdf)) | One square of each side 1, 2, 3, … tiles a half-plane and a quarter-plane. The squares 1, …, *n* can be connected for all *n* ≤ 18, but not for all *n* ≤ 19. For every large *n* they can be sorted into at least two rectangles, which answers a question of Bernardo Recamán Santos. Also: unbounded regions, prescribed multiplicities, surfaces, all of 1, …, *n* in a small square, and greedy colours of touching squares. | Theorems 1 to 6 and 9 to 13 [up to a few additions](papers/one-square-of-each-size/#what-lean-proves). The two theorems on colours have written proofs | [Hexagon](https://hexagonmath.org/2612.06070), [Diderot](https://projectdiderot.com/papers/4faa54ce-d9e2-42f8-8557-bd189431d2f3), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000097&version=1), all for earlier versions |
| [**How different can the triangles of a tiling be?**](papers/triangles/) ([PDF](papers/triangles/triangles.pdf)) | Equilateral triangles of sides 1, 2, 3, …, each side exactly twice, tile the plane. If every side is used and none more than *M* times, then infinitely many are repeated. Triangles with the same inradius *r* and circumradius *R* must also repeat, if the tiling is edge-to-edge or *r*/*R* ≥ 0.381. | Theorems 1 and 2, and the main statement of Theorem 4: [`Check/Triangles.lean`](Check/Triangles.lean), [`Check/TriangleRepeats.lean`](Check/TriangleRepeats.lean). The theorem on two radii has a written proof | |
| [**Odd squares among the even ones**](papers/odd-squares/) ([PDF](papers/odd-squares/odd-squares.pdf)) | One square of each even side and some odd ones, all different: with one, three or infinitely many odd squares they always tile the plane, with two never, and with an even number only if the odd sides split into two sets with the same sum. All but finitely many sets of five odd squares work. This answers questions of Berkoff, Henle, McDonough and Wesolowski. Also sparse sets of even squares, and three odd squares in a rectangle. | Three odd squares, parts of Theorem 5 and the two filling theorems: [`Check/ThreeOddTiles.lean`](Check/ThreeOddTiles.lean), [`Check/StrongFilling.lean`](Check/StrongFilling.lean), [`Check/MoreTilings.lean`](Check/MoreTilings.lean). The rest has written proofs | |
| [**Odd tiles and the gcd of a perfect squared square**](papers/tile-gcd/) ([PDF](papers/tile-gcd/tile-gcd.pdf)) | A square cut into different squares: if the sides have gcd 1, at least eight are odd. Deleting seven tiles never changes the gcd of the sides; deleting eight can at most double it; deleting nine never multiplies it by 4. | 49 + 14 theorems: [`Challenge/TileGcd.lean`](Challenge/TileGcd.lean), [`Challenge/TilePrimes.lean`](Challenge/TilePrimes.lean) | [Hexagon](https://hexagonmath.org/2612.05700), [Diderot](https://projectdiderot.com/papers/7ed359ec-ebd9-4dba-894c-0181a8d3fdd5), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000020&version=2) |
| [**Tiling a torus with few squares, and long detours in the minimum spanning tree**](papers/squares-and-detours/) ([PDF](papers/squares-and-detours/squares-and-detours.pdf)) | Four or fewer squares with integer sides and total area *n* do not always tile a flat torus, and no bounded number does. The first areas that need more than four and more than five squares are 46 and 143. A separate part shows that in the minimum spanning tree of random points the largest number of edges between a point and one of its Delaunay neighbours has infinite mean. Two questions from MathOverflow. | None in this repository. Written proofs, and [exhaustive searches](papers/squares-and-detours/programs/) for the small areas and for four squares | |
| [**How many blocks can we make from the tesseract nets?**](papers/tesseract-nets/) ([PDF](papers/tesseract-nets/tesseract-nets.pdf)) | The four-dimensional cube has 261 nets, each made of eight cubes. Tomás Correia showed that one copy of each, glued together, gives a tile of space. This paper divides the 261 nets into blocks. Any nonempty selection of whole blocks joins into a tile, in any order. If the cubes of each block have consecutive heights under one common integer linear form, at most 138 blocks are possible, and 138 occur. | Only the construction with 87 blocks of three nets, in integer coordinates: [separate files](papers/tesseract-nets/lean/) that need no Mathlib. The bounds have written proofs and [finite searches](papers/tesseract-nets/verify.py) | |

Each folder in [`papers`](papers/) has the paper, its figures and a page that explains the result, the proof and the Lean statements.

Earlier papers that are now part of others keep their folders and PDFs:

- In *One square of each size*: [version 9](papers/earlier/one-square-v9/), [*The small squares cannot stay together*](papers/connected-squares/) ([Hexagon](https://hexagonmath.org/2612.06334), [Diderot](https://projectdiderot.com/papers/7cafa892-eeb1-494e-ad55-930281f16cb8), [Palomar, version 2](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000081&version=1)), [*Consecutive squares in disjoint rectangles*](papers/consecutive-squares/) ([Hexagon](https://hexagonmath.org/2612.05604), [Diderot](https://projectdiderot.com/papers/32f9df6c-a97f-4053-973f-44a0c1f9383b), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000118&version=2)), [*Greedy colours of touching squares*](papers/greedy-colours/) and [*More tilings by different squares*](papers/earlier/more-tilings/) ([Hexagon](https://hexagonmath.org/2612.06348)).
- In *How different can the triangles of a tiling be?*: [*Every triangle twice*](papers/earlier/triangles-v7/) ([Hexagon](https://hexagonmath.org/2612.06327), [Diderot](https://projectdiderot.com/papers/87693460-8ee9-47bf-b90f-ff5d50885a06)) and [*Two fixed radii in a triangular tiling*](papers/two-radii/).
- In *Odd squares among the even ones*: [*Three odd tiles*](papers/three-odd-tiles/) and [*A sparse supply of even squares*](papers/sparse-even-squares/).
- In *Odd tiles and the gcd of a perfect squared square*: [*Odd tiles in a perfect squared square*](papers/earlier/odd-tiles/odd-tiles.pdf) ([Hexagon](https://hexagonmath.org/2612.05367), [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000027&version=1)).

## Checking the proofs

Everything except the files of the paper on tesseract nets is one Lean project. Those have [their own script](papers/tesseract-nets/lean/). With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get              # Mathlib, already compiled
lake build Check.OneSquare      # one paper, here the first
lake build                      # all of them
```

- [`Check`](Check/) states the theorems of each paper in plain terms, proves them from the files of the project and prints the axioms they use. For the paper on the gcd this is [`TileGcd.lean`](TileGcd.lean).
- [`Challenge`](Challenge/) has the same statements without proofs, with Mathlib only. The tool Comparator checks that the proofs prove exactly these: `lake comparator --config papers/connected-squares/comparator.json`. It needs `nanoda_bin` from the Lean toolchain in the `PATH`; the paper folders have the full commands.
- All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` in a proof and no `native_decide`.

On 24 December 2026 we compiled the whole project on our own machine, with Mathlib already compiled. It took about two and a half hours and at most 8.1 GiB of memory while the machine was also doing other work. Almost all of the time goes into the search in [`TileGcdTen`](TileGcdTen/), which shows that at least ten sides are not divisible by a prime from 5 on, and the computations in [`TileGcd`](TileGcd/); the other papers need a few minutes. Comparator then accepted all 100 statements of its first eight configurations, each with Lean's own kernel and with the independent checker NanoDa. The longest run, for the 49 statements of the paper on the gcd, took 85 minutes and 8.4 GiB. On the same day we added the bounds with logarithms in the first paper and Theorem 7 of *Every triangle twice*, and checked them, and the statements that depend on changed files, in the same way. Nobody else has repeated these checks yet, as far as we know.

The papers share much of their Lean code. [`ConsecutiveSquares.lean`](ConsecutiveSquares.lean) shows how to fill a rectangle with different squares while avoiding given sides. [`SquareTilings`](SquareTilings/) builds the tilings of the first paper on it, and the papers on connected squares and on triangles use both.

The programs in [`computations`](computations/) wrote the certificates or explored small cases. No theorem proved in Lean depends on trusting them.

## Before this repository

Each paper had a repository of its own until December 2026: `one-square-of-each-size`, `more-square-tilings`, `connected-squares`, `consecutive-squares`, `triangle-tilings`, `tile-gcd` and `odd-tiles`. They stay readable, because the published papers link to them. Their whole history is also part of this one.

## Contributions

Sinity directed the projects. Anthropic Claude and OpenAI Codex agents found the arguments and wrote the Lean proofs, the programs and the papers; the page of each paper says who did what, and names the sources. No human mathematical review is claimed.

The repository is licensed under [Apache-2.0](LICENSE). The papers are also available under CC BY 4.0. [NOTICE](NOTICE) names the material by others. To cite a paper, see [CITATION.cff](CITATION.cff).

## Where a lattice triangulation loses faces

[Expository note](papers/faces/faces.pdf) · [LaTeX](papers/faces/faces.tex) · [Checks](papers/faces/check.py)

A unimodular triangulation maximizes every face count. We apply the Betke–McMullen decomposition to [MathOverflow 492446](https://mathoverflow.net/questions/492446) and give a direct proof. The question was answered before on Left to Solve, by [mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/pull/237079) in Lean and by [ilpoli](https://github.com/lefttosolve2/open-math-agents/issues/243122) and [ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/issues/243122#issuecomment-7572843671) with this decomposition. A minimum-height box point identifies the first strict deficit and gives a lower bound in every higher dimension.

Run `python3 -IB papers/faces/check.py` from the repository root. This compares chain triangulations, box counts and the binomial formula on 29 dilated simplices through dimension five. To rebuild the PDF, run `pdflatex -halt-on-error faces.tex` three times in its directory with TeX Live 2025.

Written proof, no Lean verification. AI systems prepared and checked the exposition under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.
