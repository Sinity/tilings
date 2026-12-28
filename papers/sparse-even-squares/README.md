# A sparse supply of even squares

> This paper is now part of [*Odd squares among the even ones*](../odd-squares/). This page and the PDF stay as they were.

[Paper (PDF)](sparse-even-squares.pdf)

A set of odd numbers never gives a tiling of the plane by squares, one of each side. How many even squares must be added, if we do not know in advance which odd squares have to be used?

**Theorem 1.** There is one fixed set *E* of even numbers, with only O((log *x*)³ · *C*^(log\* *x*)) elements up to *x*, such that for every infinite set *A* of odd numbers the squares with sides in *A* and *E*, one of each, tile the plane. More even squares may be added, and finitely many elements of *E* may be left out.

**Theorem 2.** Such a set must have at least log₂ *x* − *K* elements up to *x*, for a constant *K* that depends on the set.

The right order between log *x* and (log *x*)³ is not known.

**These are written proofs. Nothing in this folder is formalized in Lean.** They use Lemma 2 of [One square of each size, version 9](../earlier/one-square-v9/), which Lean has checked as `StrongCheck.lemma_2` in [`Check/StrongFilling.lean`](../../Check/StrongFilling.lean).

To build the paper, run `pdflatex sparse-even-squares.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments. Claude (Opus 5.6, Anthropic) wrote the paper and checked the proofs. No human mathematical review is claimed.

Licence: [Apache-2.0](../../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../../NOTICE)).
