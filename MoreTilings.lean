module

public import MoreTilings.Quadrant
public import MoreTilings.Strip
public import MoreTilings.Plane
public import MoreTilings.Surface
public import MoreTilings.Small

/-!
# More tilings by different squares

`Check/MoreTilings.lean` restates the theorems in plain coordinates.

| Statement                                      | File       | Theorem                              |
|------------------------------------------------|------------|--------------------------------------|
| Sides with prescribed multiplicities, by level | `Labels`   | `levels`                             |
| Filling a plan of disjoint blocks              | `Glue`     | `build`                              |
| Theorem M (a), countably many quarter-planes   | `Quadrant` | `quarter_planes_multiplicity`        |
| Theorem M (a), `r` quarter-planes              | `Quadrant` | `finite_quarter_planes_multiplicity` |
| Theorem M (b), the plane                       | `Plane`    | `plane_multiplicity`                 |
| Theorem D, construction                        | `Region`   | `tile_region`                        |
| Theorem D, half-strips are impossible          | `Strip`    | `Fills.no_halfStrip`                 |
| Theorem S, the pattern on one face             | `Pattern`  | `pattern_tiles`, `no_line`           |
| Theorem S, surfaces without fault lines        | `Surface`  | `exists_tiling`                      |
| Theorem E, consecutive squares in a block      | `Block`    | `exists_block`                       |
| Theorem E, packing in shelves                  | `Shelf`    | `exists_packing`                     |
| Theorem E, without estimates                   | `Board`    | `exists_board`                       |
| Theorem E                                      | `Small`    | `exists_small`                       |

`Labels` uses the strong filling lemma, in the form `StrongFilling.stage_log`. `Region` uses the quadrants of
`Quadrant`, and `Strip` is elementary. `SurfaceStatement` defines surfaces glued from squares, and
`Partition` contains general facts on rectangles cut into rectangles.
-/
