# TesseractNets · the 87 triples

Keep this directory next to [nets.txt](../nets.txt). Those are the only project inputs. From here run

    bash replay.sh

Use Bash, sha256sum, cmp, mktemp, Python 3.12 and the official Lean 4.37.1 release with Std. The local lean-toolchain selects it with elan. With that toolchain installed the check runs offline, independently of Lake, Mathlib and the rest of the repository. The script checks the compiler commit and data digest, compares the generator output byte for byte with Blocks.lean, builds into an empty temporary directory and runs Audit.lean.

## What to inspect

All names below belong to the TesseractNets namespace.

* [Assembly](Assembly.lean) works in integer triples. Face means distance one in the sum norm. Connected requires paths inside the list. Good requires connectivity and a permutation of the heights from zero through the length minus one under x + 2y + 4z. Good.attach joins two such lists of any positive lengths. assemble takes a nonempty list of blocks of one common positive length. Placed preserves order and multiplicity, translating each block as a unit.
* [Certificate](Certificate.lean) proves connectivity from a permutation in which each cell except the last touches a later one. [Blocks](Blocks.lean) checks those witnesses and the height permutations by kernel reduction. blocks_checked gives Checked for every entry. Each of its three rows has length eight and is connected. Their concatenation satisfies Good at 24.
* [TesseractNets](TesseractNets.lean) proves indexed for every nonempty list of indices from 0 to 86. Index i uses lines 3i+1 through 3i+3. Repetitions use extra copies. interchangeable accepts any nonempty list whose members occur in blocks. For t entries, Result supplies a placement of M = 24t distinct cells satisfying Good and Tiles. Every integer cell decomposes uniquely as a placed cell plus (Ma−2b−4c, b, c) with integer a, b, c. allBlocks gives M = 2088.
* [Audit](Audit.lean) displays types, definitions and axiom dependencies and tests both endpoints, a reversed selection with repetition, the full list and impossibility for the empty list at volume zero. The main declarations use propext, Classical.choice and Quot.sound.

The Lean proofs apply to the literals. [generate.py](generate.py) and the file comparison are external checks. The unfolding census, interpretation by closed cubes, other partitions and optimality arguments are outside this formalization.
