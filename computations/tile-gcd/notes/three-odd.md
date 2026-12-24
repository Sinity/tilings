# A perfect squared rectangle with exactly three odd tiles

*Working note, kept with the repository for context. Scripts named here are in `probes/`. Only the statements listed in the README as Lean-verified are kernel-checked.*

**[C. J. Bouwkamp, Second communication (1947), p. 59, code γ](https://dwc.knaw.nl/DL/publications/PU00018294.pdf#page=2) gives a 259 × 261 rectangle dissected into 13 distinct integer squares, exactly three of odd side.** [Bernard Leslie Moss, §D4.1, p. 123](https://www.squaring.net/history_theory/Z_SRBook.pdf#page=123) also describes this construction. It contradicts Lemma 6 of [Sadeghi Bigham, Davoodi Monfared, Mazaheri and Kheyrabadi, Mathematics 12 (2024), 1027](https://www.mdpi.com/2227-7390/12/7/1027), which concerns arbitrary rectangular tilings by distinct integer squares. Their case analysis omits the staggered placement below. This is a separate statement from [Recamán's question](https://mathoverflow.net/questions/332294). The example has gaps in its inventory and uses a single rectangle.

## Construction

Use coordinates with the origin at the lower left. Put the 131 square at (0,0), the 1 square at (130,131), and the 129 square at (130,132). These three odd squares leave two regions.

* The upper left is a 130 × 130 square at (0,131).
* The lower right is a 128 × 132 rectangle at (131,0). Fill it with [Moroń's 32 × 33 rectangle](https://squaring.net/history_theory/z_moron.html), scaled by four.

The full placement, with each triple giving x, y and side, is

    (  0,  0,131)  (130,131,  1)  (130,132,129)  (  0,131,130)
    (131,  0, 72)  (131, 72, 60)  (191, 72, 28)  (191,100, 32)
    (203,  0, 56)  (203, 56, 16)  (219, 56, 40)  (219, 96,  4)
    (223, 96, 36)

The independent integer checker in three_odd.py counts all 67,599 unit cells. Each is covered exactly once. It also checks containment, area, distinctness and the three odd sizes.

## Why the staggered placement is forced

More generally, let a nonsingleton perfect squared rectangle have tile gcd d. Removing one or two sizes always preserves the gcd. Removing three preserves it unless, after dividing the original inventory by d, the three removed sizes are exactly the odd ones. In that case the gcd doubles.

To prove this, divide by d. Suppose the remaining gcd is g>1 and let E be the nonempty set of original tiles whose sides are nonzero modulo g. Then 1≤|E|≤3. On each axis make a graph with an edge per tile of E joining the endpoints of its projection. The graph is simple because the lengths are distinct. At every generic cut perpendicular to that axis the sum of active exceptional lengths is constant modulo g. So no internal vertex has degree one. Only the endpoints of the whole board may be leaves.

Each graph must be a path between the board endpoints or a triangle. Indeed any acyclic component needs two leaves and thus must use both endpoints and be a path. A cycle already needs all three edges. The projected intervals have just three possibilities.

* In an ordered path, they partition the axis into consecutive intervals.
* In a zigzag path, they have the form [0,t], [r,t], [r,L] with 0<r<t<L.
* In a triangle, the longest interval is the union of the two shorter ones with disjoint interiors.

Both axes cannot give ordered paths. For one edge the only exceptional tile would fill the board. For two or three edges, every generic horizontal cut would meet exactly one exceptional tile, whose left edge must then be a multiple of g. This is impossible for the second exceptional interval from the left in the horizontal projection.

A triangle is impossible as well. The longest tile overlaps both shorter projections in that axis, so its projection on the other axis must be disjoint from both. That forces an ordered path there. Then all three lengths have the same nonzero residue modulo g, incompatible with one being the sum of the others.

There must now be a zigzag on one axis and an ordered path on the other, since a zigzag has a triple overlap. The ordered path gives a common nonzero residue h, while the zigzag gives 3h=h modulo g. Hence g is even and h=g/2. All original sizes are multiples of g/2, so primitivity gives g=2. Conversely deleting exactly three odd sizes leaves even sizes, and the argument proves the new gcd is exactly 2.

Take the zigzag horizontal and let its three intervals have lengths a,b,c in the order displayed. Both a and c have vertical cuts meeting no other exceptional tile, so both must start at even vertical coordinates. In the vertical partition into three odd lengths these are the first and last positions. Reflect to put a first. Thus the three squares have lower-left corners (0,0), (a−b,a), (a−b,a+b). The board has dimensions (a+c−b) × (a+b+c). The two gaps have dimensions (a−b) × (b+c) and (c−b) × (a+b). Both are nonempty, and they cannot both be squares since that would require a−c=2b and c−a=2b simultaneously.

## Minimum number of tiles

The [order-nine classification of Brooks, Smith, Stone and Tutte](https://carlo-hamalainen.net/stuff/Brooks%2C%20Smith%2C%20Stone%2C%20Tutte%20-%20The%20dissection%20of%20rectangles%20into%20squares%20%281940%29.pdf#page=13) gives at least nine tiles for any nontrivially squared perfect rectangle. Hence a perfect rectangle with exactly three odd tiles needs at least 3+1+9=13 tiles. This also shows the three-odd case always contains a proper tiled rectangular subregion, so no simple perfect squared rectangle can realize it.

For equality, one gap must be a single square and the other an order-nine perfect rectangle. Interchange a and c if necessary so the first gap is the single square. Then a=c+2b and the second gap has dimensions X=c−b and Y=a+b=X+4b. By the [two order-nine inventories](https://www.squaring.net/sq/sr/spsr/spsr.html), this gap must be a scaled 32 × 33 or 61 × 69 rectangle. Both primitive inventories have gcd one, so the scale is integral. The latter difference is a multiple of eight, impossible since b is odd. The former requires scale 4b, forcing c=129b and a=131b. This fixes the primitive inventory and the placement of the four outer tiles up to symmetry and odd scaling. As [Moss notes](https://www.squaring.net/history_theory/Z_SRBook.pdf#page=123), **four layouts** remain. The inner nonsquare rectangle admits four orientations in the gap, and the distinct sizes of the outer corner tiles prevent a global symmetry from identifying them.

The projection argument here addresses the general three-odd case, including the possibility of two nonsingleton gaps. No priority claim is made.
