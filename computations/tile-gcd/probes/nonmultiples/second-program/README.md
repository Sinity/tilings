# A second program for the search over graphs

Written separately from `../programs`; only the lists of [plantri 5.5](https://users.cecs.anu.edu.au/~bdm/plantri/) are shared. Needed: plantri, g++ with C++20, Python 3.

| what | command | time on a busy machine |
|---|---|---|
| the searches for 5 and 7 | `bash run.sh PLANTRI OUT` | 30 minutes |
| all primes from 5 on at once | `bash run-all-primes.sh PLANTRI OUT` | 53 minutes |
| `../programs/skel.cc` for 7, 7 dividing the board, up to 13 nonmultiples | `bash run-seven.sh PLANTRI SKEL OUT` | 8 minutes |
| number of graphs without plantri | `python3 rooted.py` | |
| adding up the parts in `results/` | `python3 summary.py` | output in `results/summary.txt` |

* `graphtest.cc` decides exactly whether two sides are forced to be equal. The ranks it needs are computed modulo 2^31 - 1; by Hadamard's inequality every minor is smaller than 2^16, so no minor that is not 0 becomes 0.
* `allgraph.cc` finds for every graph the finitely many primes for which residues can exist, and tests them.
* `rootsum.cc` adds 4E/|Aut| over plantri's lists, which is the number of rooted graphs. It agrees with `rooted.py` for all 37 pairs of V <= F and E <= 24.
* Result: the same numbers of candidates as `../programs` at every step, for 5 and for 7.
