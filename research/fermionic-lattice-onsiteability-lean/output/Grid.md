# Grid · 环面格网

## Tiling · 半开方形的同步搬运

[Vanishing.tiled_table](Onsiteability/TiledTable.lean) places the [fixed face prototype](Cut.md#face-lift--固定面的完整乘法缺陷) on every sufficiently large torus of side $2nN$ with $q\mid 2n$. The device size, propagation bounds, thickness and interior loss are independent of both $n$ and $N$. For fixed $n$ the prototype precedes the choice of $N$.

* [FaceTiling](Onsiteability/FaceTiling.lean) proves uniqueness of the offset modulo $2n$ and disjointness of the translated squares. Their union has the cardinality of the actual torus. Representatives are centered even at the seam.
* [RegionTransport](Onsiteability/RegionTransport.lean) and [TileAction](Onsiteability/TileAction.lean) move the two directional algebra inclusions, physical parity and the reference projection. One coordinate change per tile is used throughout. The original pointwise choices of representations need no translation law.
* [FlowTransport](Onsiteability/FlowTransport.lean) carries the cut algebra as the image of an intersection and a join. Both its dimension and the denominator of the ratio are preserved. [MovedBelt](Onsiteability/MovedBelt.lean) uses the prototype arc coordinates on the actual image factors. Coordinates outside the active frame carry the empty algebra.
* [PeriodicMotion](Onsiteability/PeriodicMotion.lean) and [MobileImage](Onsiteability/MobileImage.lean) use the periodic metric for both directions of propagation. The [interior test](Onsiteability/TileInterior.lean) compares every tile to the **same** full input, using exact periodic covariance and the sitewise auxiliary actions assembled over the whole torus.

参见[面补稿式 (7) 之后](../input/supplement/face.md#消去边的作用)。[专项核验](../work/check/tiled-table-audit.log)展开了实际坐标、搬移边带和量词顺序。逐面指标一已经落实到物理环面，尚须对全局误差的开边切口作独立计算。
