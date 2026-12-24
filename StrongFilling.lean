module

public import StrongFilling.Growth

/-!
# The filling lemma with a logarithmic loss, and Theorems 3 and 4

| Paper                     | File    | Theorem          |
|---------------------------|---------|------------------|
| Lemma 3 (one rectangle)   | `Main`  | `exists_fill`    |
| Lemma 2 (strong filling)  | `Main`  | `strong_filling` |
| Theorem 3                 | `Stage` | `prescribed_log` |
| Theorem 4                 | `Growth`| `plane_log`      |

`Mertens` has the sum over primes that Lemma 3 needs, `Cells` cuts rectangles into cells, and
`Step` is one step of the recursion.
-/
