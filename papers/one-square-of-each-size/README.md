# One square of each size

[Paper, version 10 (PDF)](one-square-of-each-size.pdf) · [Source](one-square-of-each-size.tex) · [Programs](programs/) · [Hexagon 2612.06070](https://hexagonmath.org/2612.06070) · [Diderot](https://projectdiderot.com/papers/4faa54ce-d9e2-42f8-8557-bd189431d2f3) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000097&version=1)

You have one square tile of side 1, one of side 2, one of side 3, and so on forever. What can you cover with them, using every tile, with no gaps and no overlaps? And how close together can the small tiles lie?

<p align="center"><img src="quarter-plane.svg" width="420" alt="The first four steps. A square board in the corner doubles again and again, and the tiles 1, 2, 3 and 4 sit in the middle of new regions"></p>

Frederick and James Henle [covered the plane in 2008](https://www.squaring.net/sq/stp/stp.pdf). They asked about the half-plane, the quarter-plane, slow growth and connected squares. The drawing shows the plan for the quarter-plane. It is not to scale: the first board is so large that tiles 1 to 4 would be invisible in it.

- **Quarter-planes** (Theorem 1). The tiles cover any number of quarter-planes at once, so also the half-plane and the plane. The squares 1, …, *n* can lie within *C n*^(3/2) (log 2*n*)^21 of the corners for every *n*.
- **Connected squares** (Theorem 2). In every tiling of the plane by different integer squares that uses the sides 1 to 19, the squares 1, …, *n* are disconnected for some *n* ≤ 19. A tiling with one square of each side keeps them connected for every *n* ≤ 18.
- **Regions, multiplicities, surfaces** (Theorems 9 to 11). Which infinite regions with horizontal and vertical edges can be covered after enlarging, how often each side may be used, and tilings of glued surfaces without fault lines.
- **Finite sets** (Theorems 12 and 13). All of 1, …, *n* inside a square that is hardly larger than their total area, and the squares 1, …, *n* sorted into at least two rectangles. The latter answers a question of Bernardo Recamán Santos.
- **Greedy colours** (Theorems 7 and 8). If each new square gets the smallest colour that no touching square has, every colour can be forced.

## This paper replaces four

| Earlier paper | Now |
|---|---|
| [Version 9](../earlier/one-square-v9/) of this paper | Theorems 1, 3, 5, 6 and 9 to 12 |
| [*The small squares cannot stay together*](../connected-squares/) | Theorem 2, Section 4 |
| [*Consecutive squares in disjoint rectangles*](../consecutive-squares/) | Theorem 13 and the proof of the filling lemma |
| [*Greedy colours of touching squares*](../greedy-colours/) | Theorems 7 and 8 |

The registry entries above and [`formalization.yaml`](formalization.yaml) describe earlier versions and use their numbers.

## What Lean proves

| Paper | Lean | File |
|---|---|---|
| Theorem 1 | `theorem_1`, with the weaker bound *C n*^(37/24). `StrongCheck.theorem_4` has the better bound for the plane | [`OneSquare`](../../Check/OneSquare.lean), [`StrongFilling`](../../Check/StrongFilling.lean) |
| Theorem 2 | `TiltedPrefixes.not_connected`, `ConnectedPrefixes.eighteen_connected` | [`ConnectedSquares`](../../Check/ConnectedSquares.lean) |
| Theorem 3 | `theorem_2`, `rational_half_plane` | [`OneSquare`](../../Check/OneSquare.lean) |
| Theorem 4 | `ConnectedPlane.Fills.exists_plane`, at integer positions | [`ConnectedPlane`](../../ConnectedPlane/) |
| Theorems 5 and 6 | `StrongCheck.theorem_3`, `StrongCheck.theorem_4`, `RealCheck.theorem_4_lower_bound_real` | [`StrongFilling`](../../Check/StrongFilling.lean), [`RealPositions`](../../Check/RealPositions.lean) |
| Theorem 9 | `RealCheck.theorem_D_real` | [`RealPositions`](../../Check/RealPositions.lean) |
| Theorems 10 to 12 | `theorem_M_quarter_planes`, `theorem_M_finitely_many`, `theorem_M_plane`, `theorem_S`, `theorem_E` | [`MoreTilings`](../../Check/MoreTilings.lean) |
| Theorem 13 | `ConsecutiveInteger.all_large` | [`ConsecutiveSquares`](../../Check/ConsecutiveSquares.lean) |

**Not in Lean:** Theorems 7 and 8, the logarithmic bound of Theorem 1 for several quarter-planes, the clause of Theorem 10(b) on a given rectangle, Lemma 9 in its joined form, and some remarks. Section 15 of the paper has the complete list. All Lean theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

A separate AI session of the same model family read the whole paper, rebuilt these Lean files from source, compared the statements with the text and ran the programs. No human mathematical review is claimed.

## Checking it

```sh
lake exe cache get          # in the main folder
lake build Check.OneSquare Check.StrongFilling Check.RealPositions Check.MoreTilings Check.ConsecutiveSquares Check.ConnectedSquares
bash papers/one-square-of-each-size/programs/replay.sh          # ten seconds, needs Python and g++
bash papers/one-square-of-each-size/programs/replay.sh --all    # about three minutes, also the slower searches
```

[Version 9](../earlier/one-square-v9/#checking-it) describes the comparison of the Lean statements with Comparator. The configurations `comparator*.json` are in this folder. To build the paper, run `pdflatex one-square-of-each-size.tex` three times here.

## Contributions

Sinity directed the project. Claude agents (Anthropic) and OpenAI Codex agents found the arguments, checked them, and wrote the Lean proofs, the programs and the papers. The Lean proof of the filling lemma adapts files from [Left to Solve](https://lefttosolve.com) (see [NOTICE](../../NOTICE)).

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
