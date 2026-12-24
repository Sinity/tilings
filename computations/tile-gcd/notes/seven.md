# A sharp gcd bound for perfect squared squares

*Older working note, kept for context. Its theorem is now proved in Lean by a different argument (`TileGcd/Nine.lean`); this enumeration is not formalized. Scripts named here are in `probes/`.*

**Theorem, computer-assisted.** Delete at most seven tiles from a nontrivial perfect squared square of integer sides. The gcd of the remaining lengths is unchanged. Equivalently, in a primitive perfect squared square every prime has at least eight nonmultiples among the tiles.

The [perfect square of side 110](https://mathworld.wolfram.com/PerfectSquareDissection.html) with inventory beginning 60,50,23,27 has exactly eight odd tiles. Deleting those eight raises its gcd. See parity.md for a computation-free proof of the parity bounds and parity_check.py for the example checks.

Equal board sides are essential. The [order-13 rectangle of Bouwkamp](https://dwc.knaw.nl/DL/publications/PU00018294.pdf#page=2) has only three odd tiles. This result does not exclude partitions of a consecutive prefix into arbitrary rectangles.

## Reduction to primes at most 35

Divide by the original gcd. All board and tile coordinates are integers by taking generic sections and adding the lengths of encountered tiles. Suppose a prime p divides all remaining sizes. The exceptional tiles, whose sizes are nonzero modulo p, number k with 1≤k≤7. There is at least one nonexceptional tile because even a nontrivial perfect rectangle needs [at least nine tiles](https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf#page=13).

Let N be the number of tiles. Form a matrix with N columns. Each maximal internal horizontal or vertical seam gives a row, recording +1 for each tile along one side and −1 for each tile along the other. At a fourfold crossing, split the horizontal seam into two rows but keep the vertical one continuous. The side-length vector lies in the kernel by equality of the lengths of the two sides of each seam.

There are N−1 independent rows.

* With t interior or boundary T-junctions and c interior crossings, 4N=4+2t+4c by counting tile corners. There are t+2c ends of internal seams with our splitting rule, hence N−1 seams.
* Horizontal rows are independent. A dependence assigns coefficients to these seams, with zero on the top and bottom board edges. The column of each tile makes its upper and lower coefficients equal. Following any generic vertical line through a seam up to the board edge gives zero. Similarly the vertical rows are independent.
* Horizontal rows are orthogonal to vertical rows. When two such seams meet, one is continuous and the other ends. Exactly two tiles touch both there and their signs cancel in the dot product. Two seams of opposite directions meet at most once.

Thus the kernel is precisely the side-length line, and any proper subset of columns is independent because all lengths are positive. Choose a nonsingular k-row minor on the exceptional columns. Modulo p these columns have a nontrivial dependence given by their actual sizes, so p divides the determinant.

The horizontal rows are a submatrix of a graph incidence matrix, as are the vertical rows separately. Every square subdeterminant of either is zero or ±1. Indeed expand down any column with at most one nonzero, and if none exists the rows sum to zero. Expanding the mixed minor across its h horizontal rows now bounds its absolute determinant by binom(k,h)≤binom(k,⌊k/2⌋)≤35. In particular k=1 is impossible.

## Necessary data from two projections

The standalone Python file seven.py checks k=2,…,7 with integer arithmetic. All tests are necessary conditions and may safely retain spurious configurations.

Write L for the board side. When L is nonzero modulo p multiply every residue by its inverse, so the normalized board residue r is either 0 or 1. For p=2 the area identity modulo four requires k≡r modulo four. This matters, since the projection constraints alone admit spurious patterns with six odd tiles on an even board.

**One axis.** Project the k exceptional tiles onto the x-axis. Encode each projected interval by the ranks (a,b) of its endpoints among the distinct exceptional endpoints, numbered from 0 to m. All pairs are distinct since the side lengths are distinct. At each generic x let the active set be the indices of the intervals containing x. The sum of their lengths is r modulo p, since the other tiles on that vertical section have lengths divisible by p.

No internal endpoint can have degree one, since a single tile starting or ending changes this sum by a nonzero amount. If r=0, the two extreme endpoints also have degree at least two. Thus 2≤m≤k−1+r. For r=1 the support spans the board, so no interval can connect the extreme ranks, as that would be a full-board square. No active set is empty in this case. For r=0 the empty set can always be added to the test sets since its sum is zero. Two active sets cannot differ in one index.

The routine axis enumerates these sets of intervals, reducing by reflection. Both outer endpoint residues are known even if the support does not span the board. They are 0 and r, since on a horizontal section through a leftmost exceptional tile, only nonexceptional tiles can precede it, and similarly at the right. Routines sig and null solve for all endpoint residues by finite-field elimination, imposing the active-set sums and rejecting any exceptional interval of zero length modulo p. The same enumeration works in the other direction.

**Matching.** The two interval records must have the same multiset of tile residues. Sort both by residue and try every permutation within equal-residue blocks. Exchanging the axes permits testing just one ordering of the two records. For a y-section, the x-intervals of the active tiles must be disjoint apart from endpoints. They must start at residue 0, end at residue r, and each intervening gap must have residue 0 because it contains only nonexceptional tiles. Routine possible enumerates all such subsets by following intervals in order, allowing zero gaps. Routine match checks that every active subset of one record is possible in the other and vice versa. The bitset index only accelerates these intersections.

**Geometry.** Give each consecutive gap between ranks an unknown strictly positive real length. For each tile equate its two projected lengths. If r=1 the full spans also have equal length. The routine basis eliminates these equalities using positive scaling of all tested linear forms at each pivot. Identical side forms force repeated sizes and are forbidden. To test positivity, eliminate each remaining variable by pairing each positive coefficient with each negative coefficient, keeping all zero-coefficient rows (Fourier–Motzkin elimination). A strict inequality whose coefficients are all nonpositive is impossible, since the original gap variables must be positive. This last check remains valid after eliminating a variable, as the remaining variables are a subset of the original positive gaps.

## Finite result

The standalone check completes in a few seconds. The positive control takes the eight odd tiles from the 110-square above and checks the two-way interval condition and geometry. The first version extending the six- and seven-case check to p=2 omitted the area condition and stopped on a six-odd projection. The current version includes the necessary congruence.

| k | r | one-axis records | pairs after both directions | surviving geometry |
|---:|---:|---:|---:|---:|
|2,3|either|0|0|0|
|4|0|1|2|0|
|4|1|6|4|0|
|5|0|0|0|0|
|5|1|26|32|0|
|6|0|52|20|0|
|6|1|104|0|0|
|7|0|128|16|0|
|7|1|2616|342|0|

Counts include distinct label correspondences, not just unlabeled layouts. None of the 416 pairs survives. This proves the claimed bound, subject to the finite checker. No Lean verification or priority claim is made.

## Consequences for arbitrary rectangular parts

* Suppose an integer perfect rectangle has tile gcd d, width W and height H. If a prime p divides both W/d and H/d, then at least eight of its tiles have lengths not divisible by pd. The proof above for r=0 applies verbatim after dividing by d. The area condition at p=2 uses only that both dimensions are even, and the real equality of the two full board spans is used only for r=1.
* If k tiles are deleted and at least one remains, the ratio g of the retained gcd to d is at most binom(k,⌊k/2⌋). In fact divide every tile by d and denote the deleted entries by the vector z. For each nonsingular k-row minor M on the deleted columns, Mz vanishes modulo g because every retained length is divisible by g. Multiplying by the adjugate gives g dividing det(M) z entrywise. Primitivity gives gcd(g,z₁,…,zₖ)=1, hence g divides det(M). The same minor bound applies regardless of the board dimensions.
* Thus if a part of a consecutive prefix contains a prime greater than n/2, it has d=1, because the part is nonsingleton and no other member can be its multiple. For any integer m≥2 represented by a multiple in that part, the number k of members not divisible by m must satisfy m≤binom(k,⌊k/2⌋). If both outer dimensions are divisible by a prime p, its corresponding k is at least eight. These conditions can exclude proposed parts but do not settle the existence of a partition.
