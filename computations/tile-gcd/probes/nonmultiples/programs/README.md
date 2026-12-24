# Sides not divisible by m: skeletons, and all primes on one axis

Programs and results for the section "Exact minima for four and five" of *Odd tiles and the gcd of a perfect squared square*. Nothing here is verified in Lean.
Needed: Python 3 (standard library only), g++ with C++20, and for the search over graphs [plantri 5.5](https://users.cecs.anu.edu.au/~bdm/plantri/). Run everything in this folder.

| what | command | time | result |
|---|---|---|---|
| the two squares | `python3 verify.py results/p5-twelve.txt 5`, `python3 verify.py results/m4-eleven.txt 4` | under 1 s | OK, 12 and 11 nonmultiples |
| their skeletons and the figures | `python3 figures.py OUTDIR` | under 1 s | `results/skeletons.txt` |
| nine deletions | `python3 lev3.py 9 0 2`, `refine.py 6`, `refine.py 9`, `nine_area.py` | `refine.py`: 1 s and 21 s | `L3_9` (524 graphs), `R6.txt`, `R9.txt` |
| m = 4, k = 10 | `python3 verify_ten.py results/m4-ten-exact/certificates.txt` | 5 s | 13 graphs, 8,448 certificates correct |
| all primes, one axis | `bash allprimes.sh OUT` | k <= 13: 1 to 2 min; k = 14: 71 s and 4 min | `results/all-primes/` |
| one modulus, two axes | `twoaxis m k n` | seconds for each case cited | `results/twoaxis.txt` |
| search over graphs | `bash go.sh PLANTRI SKEL c2m3 EMIN EMAX P X KA KB` (m = P^X) | about 50 min in all on a busy machine | `results/final-run.txt`, `results/m7-divides-n.txt` |

Use a new empty output folder for every job.

* `skel.cc` lists candidates among the graphs of plantri: residues of the heights with exactly k nonmultiples and no two sides forced equal. `check.py` tests lifting and, if m does not divide n, the conductance of the network. Its last test, `positive`, uses floating-point numbers and only screens; for m = 4, k = 10 it is replaced by `exact_ten.py`, which writes the certificates that `verify_ten.py` checks without shared code. `obstruct.py` prints exact identities between a height and a width.
* KA and KB: largest k for which candidates are kept, for m dividing the board (KA) and not dividing it (KB); -1 switches the case off. The values used are in the heads of the result files.
* `realize.py` completes a candidate to a square, with small perfect rectangles from `catalogue.py`. It is a random search, so another run gives another square.
* `allprimes.cc` and `twoaxis.cc` share no code with each other's search or with `probes/eleven-tiles/`.
* Equality of two sides as linear forms is tested at two random points modulo 2^31 - 1. An error would need a coincidence of probability about 10^-18 for each pair; it is not a proof. For m = 5 and 7, `../second-program/` decides it exactly.
* `ana.py` and `intsolve.py` are helpers (reading the graphs, integer solvability).
