# At least twelve sides not divisible by a prime p ≥ 5

These programs belong to Section 9 of the paper *Odd tiles and the gcd of a perfect squared square*. They indicate that a primitive perfect squared square has at least twelve sides not divisible by *p*, for every prime *p* ≥ 5, and likewise a primitive perfect squared rectangle with both sides divisible by *p*. This is a **computation, not a Lean proof**. Lean proves ten. Each of the two searches with eleven tiles was run once, by one program.

Python 3, exact integers and fractions, no packages. Run everything in this folder.

## The search

`lev5.py K R 2` searches the graphs of Section 6 on one axis with *K* tiles, for all primes *p* ≥ 5 at once. *R* = 0 means that *p* divides both sides of the board, *R* = 1 means a square whose side is not divisible by *p*. It prints one line `BAD …` for each graph that the laws of Section 4 on one axis do not exclude, and at the end the number of states. The outputs are here:

| File | Command | States | Graphs left |
|---|---|---|---|
| `L100` | `lev5.py 10 0 2` | 1.5 million | 204, all for *p* = 5 |
| `L101` | `lev5.py 10 1 2` | 5.0 million | 40: 34 with ten tiles, 6 with nine |
| `L110` | `lev5.py 11 0 2` | 13.4 million | the same 204 with ten tiles |
| `L111` | `lev5.py 11 1 2` | 51.1 million | 1530: 1490 with eleven tiles, the others with fewer |

The last search took 37 minutes, the others a few minutes at most.

## How the graphs left are excluded

**Area.** `ceff.py L101` and `ceff11.py L111` compute, with the tiles as unit resistors between their residue classes, the effective conductance between the two ends of the board. If it is 1, the tiles not divisible by *p* already have the area of the board, but there are other tiles too. This excludes all graphs of `L101`, and the two graphs of `L111` with eleven tiles that exist for every *p*. What remains has *p* = 5.

**Ten tiles, 5 divides both sides** (`L100`). `cls0.py` finds two multigraphs of residue classes: the complete graph K5 (150 graphs) and one on four classes (54 graphs).
- `lift1.py L100 0 5`: for the 54, the residues do not come from integer heights that satisfy the class laws.
- `showb.py`: each of the 150 has a height at which exactly two tiles end. By the corner law (Lemma 4.4), applied at this one height, the two tiles join the same two classes on the other axis. So the graph of the other axis is not K5, and it is one of the 54.

**Eleven tiles, 5 does not divide the side** (`L111`, 1488 graphs).
- `lift1.py L111 1 5`: for 679 the residues do not come from integer heights. The other 809 all have the same multigraph of classes, K5 with a second tile between the classes of the two ends of the board. By symmetry the other axis has it too.
- `two11.py`: 799 of the 809 have at least two heights inside the board at which exactly two tiles end. By the corner law these would be the same pair of parallel tiles both times, so two tiles would have equal sides.
- For the last 10, `two11.py` also finds that no choice of classes on the other axis satisfies the corner law at every height. `semi11.py 0 809` does this for all 809, in about four minutes.
- A second route: `torus11.py` finds the ten ways to combine the two axes modulo 5 that satisfy the corner law. `check11.py`, run after it, finds that none of them satisfies the law at every single height of any of the 809 graphs.

`ana.py` reads the lists and has the common functions; `intsolve.py` decides whether a linear system has an integer solution.
