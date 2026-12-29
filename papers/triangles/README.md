# How different can the triangles of a tiling be?

[Paper (PDF)](triangles.pdf) · [Source](triangles.tex) · [Programs](programs/) · Statements in Lean: [Theorems 1 and 4](../../Check/Triangles.lean), [Theorem 2](../../Check/TriangleRepeats.lean)

Tile the plane with triangles, and try to use every triangle only once. The paper studies two families: equilateral triangles with integer sides, and triangles that all have the same inradius *r* and the same circumradius *R*. In both it is not enough to repeat finitely many triangles.

- **Few repetitions suffice** (Theorem 1). Equilateral triangles tile the plane so that every side 1, 2, 3, … occurs exactly twice. For any chosen side there is a tiling in which it occurs once and all others twice. In another tiling every side occurs once or twice, and for infinitely many *N* at least *N*/69 of the sides up to *N* occur once.
- **Finitely many do not** (Theorem 2). If every side is used and none more than *M* times, infinitely many sides are repeated.
- **Two fixed radii** (Theorem 3). In a tiling that is edge-to-edge, at least a third of the triangles, asymptotically, have a congruent neighbour. If corners may lie inside sides and *r*/*R* ≥ 0.381, the share with a congruent copy is asymptotically at least 1/96. So pairwise noncongruent triangles do not tile the plane in these cases, which answers part of a [question of Nandakumar](https://mathoverflow.net/questions/423942). For one pair of radii, *r*/*R* = 0.499, [bufoproover](https://github.com/lefttosolve2/open-math-agents/pull/196544) had proved this before in Lean. Smaller *r*/*R* with corners inside sides remains open.

Pach and Tardos, and Richter and Wirth, had proved that equilateral triangles of pairwise different integer sides never tile the plane. [Panzone](https://doi.org/10.4169/amer.math.monthly.123.6.583) tiled it in 2016 with one equilateral triangle and one regular hexagon of each side. Cut into triangles, this uses every side seven times.

## This paper replaces two

| Earlier paper | Now |
|---|---|
| [*Every triangle twice*, version 7](../earlier/triangles-v7/) ([Hexagon 2612.06327](https://hexagonmath.org/2612.06327), [Diderot](https://projectdiderot.com/papers/87693460-8ee9-47bf-b90f-ff5d50885a06)) | Theorems 1, 2 and 4 |
| [*Two fixed radii in a triangular tiling*](../two-radii/) | Theorem 3, which now counts the repeated triangles |

[`formalization.yaml`](formalization.yaml) and the comparator files here use the numbers of version 7.

## What Lean proves

| Paper | Lean |
|---|---|
| Theorem 1 | `every_side_twice`, `any_side_once`, `positive_upper_density` |
| Theorem 2, for triangles that point up or down | `density_zero`, `infinitely_many_shared_sides`, `infinitely_many_repeated_sides` |
| Theorem 4, without the list of the sides that occur once | `infinitely_many_sides_once` |
| Lemma 3, for triangles that point up or down | `lemma_nine` |

**Not in Lean:** Theorem 3, and the short step in Section 5 which shows that after a turn every triangle points up or down. Theorem 3 uses four inequalities that [`angles.py`](programs/angles.py) proves in exact arithmetic. All Lean theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

A separate AI session of the same model family read the whole paper, rebuilt both Lean files from source, compared the statements with the text and ran the programs. No human mathematical review is claimed.

## Checking it

```sh
lake exe cache get                                   # in the main folder
lake build Check.Triangles Check.TriangleRepeats     # prints the axiom reports
bash papers/triangles/programs/replay.sh             # one second
```

To build the paper, run `pdflatex triangles.tex` three times in this folder.

## Contributions

Sinity selected and directed this research. Anthropic Claude and OpenAI Codex agents found the arguments, checked them, and wrote the programs, the Lean code and the papers. No claim of priority.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
