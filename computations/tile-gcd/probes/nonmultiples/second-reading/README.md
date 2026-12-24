# Tests of the skeleton theorem and of the search

Written separately from the programs in `../programs`; `test.py`, `last.py` and `ten4.py` use some of them for comparison.

* `reduce.py`: the two steps, push and merge, from the proof of Theorem 9.3.
* `test.py`: carries them out on random tilings and on perfect rectangles, checks the bounds, and looks up the skeletons in the output of `skel.cc`.
* `brute.py`: another search over residue vectors for graphs with 10 to 14 edges.
* `ten4.py`: the last step for ten nonmultiples of 4, modulo 2^61 - 1.
* `last.py`: another lifting test, and the skeletons of the two examples.
* `run.sh WORKFOLDER`: runs the comparison. The folder must contain `plantri`, the compiled `skel`, and `cat.pkl`, the list of perfect rectangles from `../programs/catalogue.py`.
