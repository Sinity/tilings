# How many blocks can we make from the tesseract nets?

Sinity · 29 December 2026 · [Paper](tesseract-nets.pdf) · [LaTeX](tesseract-nets.tex) · [Theorems and proofs](intervals.tex) · [Lean supplement](lean/)

[Joseph O’Rourke](https://mathoverflow.net/questions/420028) asked for a tile made from all 261 free tesseract nets. [Tomás Correia](https://www.tomdco.com/research/v0.0.202612030019/mo-420028) gave a translational tiling. What if we want to put some of the nets back in the box?

We partition the 261 types, once each, into face-connected blocks. Reflections are allowed. When the cubes in each block occupy consecutive heights under one common integer linear form, each height used once, the sharp maximum is **138 blocks**. For our constructions with height x + 2y + 4z, choose any nonempty collection of whole blocks and join them in any order. Translations of the result tile space. This gives no guarantee for a prescribed subset of individual nets.

| Rule | Construction | Singles, pairs, triples |
|---|---|---|
| Consecutive heights, uniform triples | Every three successive rows of [nets.txt](nets.txt), starting at row 1 | 0, 0, 87 |
| Consecutive heights, maximum count | [blocks.txt](blocks.txt), then two successive changes in check_optima | 21, 111, 6 then 20, 113, 5 then 19, 115, 4 |
| Complete residues, maximum count | [cyclic.txt](cyclic.txt) with x + 2y + 10z | 50, 104, 1 |
| Complete residues, maximum count with at most two nets per block | [pairs.txt](pairs.txt) with x + 2y + 4z | 33, 114, 0 |

Three is the least possible largest interval block size. At that size limit at least four triples are necessary and the three displayed counts exhaust the possibilities at 138. In the last two rows the modulus is the volume of each block. Those blocks tile individually. The maxima of 155 and 147 do not imply interchangeability. In particular, rows 7 and 14 work separately in the last construction but cannot jointly cover its 16 residues. The bounds apply only to the respective rules.

## Reproduce the results

Use a fresh copy of this folder. The following Bash commands run offline with GNU core utilities, Python 3.12 (standard library), Lean 4.37.1 with Std and TeX Live 2025. Keep Python assertions enabled. The last comparison tests PDF reproducibility with matching TeX and font versions.

```bash
set -e
sha256sum -c SHA256SUMS
python3 -IB verify.py
bash lean/replay.sh
mkdir build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build tesseract-nets.tex
done
cmp tesseract-nets.pdf build/tesseract-nets.pdf
```

* [verify.py](verify.py) enumerates 82,944 labelled trees, 10,368 shapes up to translation and 261 free types. Each line of nets.txt gives eight lower corners. In the other files, whitespace separates blocks and commas separate one-based row numbers. The program reconstructs placements and checks the finite exclusions in both proofs. The geometric reductions, general bounds from those exclusions and passage to closed cubes are written arguments.
* [Lean](lean/README.md) checks the literal triples and their lattice assembly for every nonempty list, including repetitions with extra stock. It does not check the classification, file parsing, continuous geometry, other partitions or optimality. This is a separate Std supplement outside the repository’s Lake and Comparator checks.
* [compare.py](compare.py) optionally checks the arithmetic in Correia’s pinned [proof table](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030019/results/mo-420028/proof.lean). It checks the input digest and finds 133 consecutive groups (9 singles, 120 pairs, 4 triples). This is a reading of the data. No external Lean proof was replayed.

```bash
set -o pipefail
curl -fsSL --retry 2 https://raw.githubusercontent.com/Toolbloxindex/solved-problems/v0.0.202612030019/results/mo-420028/proof.lean | python3 -IB compare.py
```

## Credits

The paper cites O’Rourke’s question (paraphrased, [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)), the cube example of Elsa Bieger and Heather Robertson, Peter Turney on enumeration, Moritz Firsching on individual tilings, Correia’s projection and kernel lifting, and the distinct Left to Solve submissions. The triple coordinates here are our construction. The external proof files are linked separately.

Sinity directed the work. OpenAI Codex developed the constructions, proofs, checks, programs and text. No human peer review or priority claim. The repository’s Apache 2.0 licence applies. The paper is also available under CC BY 4.0.
