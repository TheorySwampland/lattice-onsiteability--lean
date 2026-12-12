# Grid · 环面格网

## Tiling · 半开方形的同步搬运

[Vanishing.tiled_table](Onsiteability/TiledTable.lean) places the [fixed face prototype](Cut.md#face-lift--固定面的完整乘法缺陷) on every sufficiently large torus of side $2nN$ with $q\mid 2n$. The device size, propagation bounds, thickness and interior loss are independent of both $n$ and $N$. For fixed $n$ the prototype precedes the choice of $N$.

* [FaceTiling](Onsiteability/FaceTiling.lean) proves uniqueness of the offset modulo $2n$ and disjointness of the translated squares. Their union has the cardinality of the actual torus. Representatives are centered even at the seam.
* [RegionTransport](Onsiteability/RegionTransport.lean) and [TileAction](Onsiteability/TileAction.lean) move the two directional algebra inclusions, physical parity and the reference projection. One coordinate change per tile is used throughout. The original pointwise choices of representations need no translation law.
* [FlowTransport](Onsiteability/FlowTransport.lean) carries the cut algebra as the image of an intersection and a join. Both its dimension and the denominator of the ratio are preserved. [MovedBelt](Onsiteability/MovedBelt.lean) uses the prototype arc coordinates on the actual image factors. Coordinates outside the active frame carry the empty algebra.
* [PeriodicMotion](Onsiteability/PeriodicMotion.lean) and [MobileImage](Onsiteability/MobileImage.lean) use the periodic metric for both directions of propagation. The [interior test](Onsiteability/TileInterior.lean) compares every tile to the **same** full input, using exact periodic covariance and the sitewise auxiliary actions assembled over the whole torus.

参见[面补稿式 (7) 之后](../input/supplement/face.md#消去边的作用)。[专项核验](../work/check/tiled-table-audit.log)展开了实际坐标、搬移边带和量词顺序。逐面指标一已经落实到物理环面，尚须对全局误差的开边切口作独立计算。

## Residue · 标签下的格网余量

[GridTable](Onsiteability/GridTable.lean) realizes [face equations (8)–(10)](../input/supplement/face.md#消去边的作用) on the actual tori. The [audit](../work/check/grid-table-audit.log) prints the definitions and the hypotheses. The index-one condition used from the original problem reaches this result through the face table.

* [GridProduct](Onsiteability/GridProduct.lean) proves that the parallel product of the $Y_i(g)$ has the same propagation bound $j$ as each tile. [GridFault](Onsiteability/GridFault.lean) gives $E(h)=A(h)B(h)^{-1}$ on the strip of thickness $k+1+j$, by testing the entire complement after the inverse light cone. The product defect $K$ and the product of differently labeled defects are supported at thickness $r+1$.
* The strengthened [TiledTable](Onsiteability/TiledTable.lean) retains $Y_i(ph)=Y_i(p)Y_i(h)$ directly from the full lift. This is needed at the section multiplier. The values at $1,p$ alone would not imply it. [GridInput](Onsiteability/GridInput.lean) assembles the genuine input and the ordered reference product. [GridLabel](Onsiteability/GridLabel.lean) cancels the actual parity factor at each tile before using the product identity.
* [OutputLabel](Onsiteability/OutputLabel.lean) changes the convention from the input label of `residue` to the output label. [GridResidue](Onsiteability/GridResidue.lean) proves the exact quotient cocycle and
  $$D^0_{\bar h}(z)=\mathrm{Ad}(C_0(z)^{-1})(E(h)K_h[\bar h^{-1}z]).$$
  Its strip thickness is at most $\max(k+1+j,r+1)+j$. With input propagation $m$ the two-sided bound at fixed labels is $j+m+j$. The bounds are chosen before either lattice size.
* [GridReadout](Onsiteability/GridReadout.lean) shows that the action at $x$ depends only on the labels of the tiles meeting its radius $m+j$ neighborhood. [EdgeLabel](Onsiteability/EdgeLabel.lean) fixes the other labels to the identity. [EdgeRectangle](Onsiteability/EdgeRectangle.lean) proves the two-face condition for both orientations on the whole middle rectangle, including wraparound. The resulting equation (10) is equality on the full graded algebra of that rectangle.

`Face.edge` 由一对面标签选定，仍是全环面的偶酉。已证的式 (10) 涉及中段上的共轭。须另证 $E$ 和所选 $D^0$ 在直边切口的指标一，才可用开边四层构造替换全环面算子。尚未把固定标签的传播界用作受控门的完整传播界。

## Four layers · 格网面缺陷的精确四层实现

[GridCircuit](Onsiteability/GridCircuit.lean) takes arbitrary pairs of group elements on the tiles. It implements the product of their **actual** multiplication defects on the grid strip. All layers have disjoint gate supports. Circuit value is equality in the ambient unitary group, with the identity on the new regular slots. One fixed tag-two slot per site suffices for all the choices. [Audit](../work/check/grid-circuit-audit.log).

* [FrameAnchor](Onsiteability/FrameAnchor.lean) samples a ray at maximum coordinate magnitude $n-1/2$ and rounds both coordinates. The sample belongs to the half-open rim, with lifted error at most $8$.
* [FrameDiameter](Onsiteability/FrameDiameter.lean) scales the longer radius to the shorter one. The maximum norm bounds the scaling cost, including near the corners. [FrameLayout](Onsiteability/FrameLayout.lean) converts this to a uniform gate bound before the face size is chosen.
* [FacePadding](Onsiteability/FacePadding.lean) supplies the balancing modes and applies the closed four-layer theorem. [CircuitPlacement](Onsiteability/CircuitPlacement.lean) changes the declared support to the actual wrapped addresses. [ParallelCircuit](Onsiteability/ParallelCircuit.lean) combines all face circuits without increasing depth.

对应[有限边补稿的圈构造](../input/supplement/cut.md#指标一的偶门构造)及[面补稿中 $K$ 的乘积](../input/supplement/face.md#消去边的作用)。`Face.TileData.four_faults` 允许第二个群元依面而变，`four_uniform` 取同一对。此处的分次正则槽为额外的现场张量因子，合并为正式稳定化设备还需换码。结论不包含全局误差 $E$ 的电路实现。

## Ambient conjugation · 环境共轭与格网读数

The [localized swap](Onsiteability/LocalizedSwap.lean) only copies the supported set to unused addresses in the faithful representation. For a unitary $u$ on that set, $WuW^{-1}$ commutes with the ambient $v$. Thus $vW^{-1}v^{-1}W$ acts on $u$ just as $v$ does. With the two copies grouped at each site, this new conjugator lives in the widened strip and has propagation at most twice that of $v$.

[AmbientFlow](Onsiteability/AmbientFlow.lean) cancels the conjugator's flow, then removes the formal copies by the spectator comparison. No coloring is needed for this index identity. [ErrorIndex](Onsiteability/ErrorIndex.lean) uses the nonabelian law of $E$ and the [four-layer product](Onsiteability/GridCircuit.lean) to obtain a positive multiplicative character of the finite group. [InitialIndex](Onsiteability/InitialIndex.lean) treats the label-dependent defects and applies the same ambient comparison to the inverse controlled unitary at fixed labels.

依据[有限边补稿式 (7)–(8)](../input/supplement/cut.md#环境共轭和相向支撑的交换子)和[格网公式](../input/supplement/face.md#消去边的作用)。这里证明格网上满足传播放大和周期界的任意圆周坐标的结论。复制槽仅用于指标比较。[专项报告](../work/check/ambient-flow-audit.log)保留了全部几何前提。下一步须给出读到指定直边的具体坐标。

## Open edge · 真实开边上的四层偶电路

[EdgeTable](Onsiteability/EdgeTable.lean) proves that, for every sufficiently large compatible face and grid size, each pair of adjacent labels has a four-layer even implementation on the rectangle of its own edge. [Admissible.edge_table](Onsiteability/EdgeTable.lean) needs only the first disk test, with a single restriction satisfying both the full core action and the initial test. [Vanishing.edge_table](Onsiteability/EdgeTable.lean) derives it from the candidate statement. The full dependence on the witnesses is printed in the [audit](../work/check/edge-table-audit.log).

[EdgeChart](Onsiteability/EdgeChart.lean) puts the selected edge on the first coordinate axis. In a strip of half-width $b$, [EdgeCircle](Onsiteability/EdgeCircle.lean) sends a central run of length $2M$ once around a circle and all other points to the seam. [EdgeStrip](Onsiteability/EdgeStrip.lean) excludes every nearby off-edge branch. `Side.circle` supplies the coordinate data. `measured` installs the physical and auxiliary site algebras **before** any ratio is taken. [EdgeWindow](Onsiteability/EdgeWindow.lean) identifies each non-wrapping measurement window with the actual sites and proves the unit index on the specified edge.

[OpenMesh](Onsiteability/OpenMesh.lean) uses blocks of length $4w$, with $w=J^2$ and $J$ given by `Face.radius`. The first block buffers the parity correction. [OpenCircuit](Onsiteability/OpenCircuit.lean) applies the cut alignment and the parity sweep only to the non-wrapping chain. [EdgeImplementation](Onsiteability/EdgeImplementation.lean) returns a circuit with gate bound $4+2b+16J^2$ in the periodic metric.

[面补稿式 (10) 后](../input/supplement/face.md#消去边的作用)要求的开边正规形现有统一的量词界。边带保留半宽 $b$，端部先减去 $b+J$，在再减去 $6J^2$ 的中段上对整个扩大代数实现规定共轭。所有常数均先于面边长选取。当前 `OpenGates` 允许在不同边和不同环面选不同电路。仍须落实固定原型复用和受控调度，继续处理角点及下降。

## Vertex support · 顶点支撑与精确群律

[VertexTable](Onsiteability/VertexTable.lean) gives one simultaneous construction for every sufficiently large grid in the quantified family. The proof uses the initial test on the same disk restriction that agrees on the core. The stronger vanishing hypothesis is used through that test. See the [printed definitions, theorem types and transitive axioms](../work/check/vertex-table-audit.log).

[EdgeSeparation](Onsiteability/EdgeSeparation.lean) recovers the orientation and incident face from the half-open coordinate of a site. The open rectangles are disjoint even at the periodic seams. [EdgeParallel](Onsiteability/EdgeParallel.lean) combines them in four layers at fixed labels, retaining the gate bound and the induced action on each smaller rectangle.

[EdgePadding](Onsiteability/EdgePadding.lean) assembles the genuine product $Q$ on the added regular slots. Both $A'=AQ$ and $T'=TQ$ have the full physical parity. [EdgeResidue](Onsiteability/EdgeResidue.lean) identifies the residue of $C_0(z)C_1(z)$ exactly with
$$
D_g(z)=C_1(z)^{-1}D_g^0(z)\,{}^{T'(s(g))}C_1(g^{-1}z).
$$
The conjugation by the added action cancels on the old operators. It remains on the actual edge gates. [MiddleCancellation](Onsiteability/MiddleCancellation.lean) uses (10) on the old algebra and identity on all new modes, then compares both actual implementers on the enlarged algebra. The proof uses the stationary inverse reference and includes odd inputs.

[顶点盒](Onsiteability/VertexBox.lean)是面内区整体平移得到的半开正方形。令 $a=b+J+6J^2$，$p=(4+2b+16J^2)^2$。由[覆盖](Onsiteability/VertexCover.lean)和[传播](Onsiteability/VertexSupport.lean)，只要 $n$ 达到开边门槛且 $a+2p+2j+m\le n$，余量就支撑在半边长 $a$ 的顶点盒并集，且保持各盒的整个矩阵代数。这里 $2n$ 是面边长。所有界先于 $n$ 选定。仍需分次顶点分解、跨环面固定原型、量子控制、局域下降和原盘匹配。

## Graded factorization · 齐次顶点分解

[Equation (11)](../input/supplement/face.md#分次顶点分解) is [`Face.VertexEquations.product`](Onsiteability/VertexFactor.lean) for every fixed label configuration. [LocalDegree](Onsiteability/LocalDegree.lean) measures the actual conjugation by regional parity. [Piece](Onsiteability/GradedPiece.lean) requires $x^{-1}u$ to belong to the complementary algebra. Splitting one vertex from the rest gives such an $x$, possibly odd, and the parity degree of the complement agrees with that of $x$ for even $u$.

[PieceChoice](Onsiteability/PieceChoice.lean) selects $V_i$ using only the named algebra and the restricted automorphism. In particular this choice has no dependence on an ambient phase or the region used as a complement. With the manuscript's convention $J_i=V_iP_i^{\epsilon_i}$ implements the induced automorphism. The equality holds on the odd inputs as well.

[PieceProduct](Onsiteability/PieceProduct.lean) takes the product in the chosen finite-set order. It checks the degree of each component by local parity and uses the parity of the whole union to prove $\prod_i\epsilon_i=1$ in multiplicative notation. The ordered product then has the prescribed action on every factor and agrees with the whole unitary up to one unique phase.

[专项报告](../work/check/vertex-factor-audit.log)保留分次张量积的符号与局部实现酉的宇称修正。选择只依赖于已命名的本地点代数和该点的共轭。整体相位尚无局域性结论，跨环面搬移后的选择也需要另行处理。

## Vertex law · 同组顶点因子的乘法律

The [twisted product](Onsiteability/PieceLaw.lean) carries the second factor by the same stationary reference used in the global equation. The product is a component of the composite, so [comparison on the local algebra](Onsiteability/PieceChoice.lean) gives the exact multiplicative bit and the unique phase in [equation (12)](Onsiteability/VertexLaw.lean). The total unitary still obeys its exact twisted law. [GradedTable](Onsiteability/GradedTable.lean) retains both equations and the input witnesses.

见[专项核验](../work/check/graded-table-audit.log)。从原题的兼容第一层盘见证或完整 `Vanishing` 均能推出 `GradedTable`。这里仍允许开边电路随位置和环面选取。度数与因子由实际顶点代数上的作用决定，尚未在所有体积上统一为同一平移规则。强类与盘上见证的匹配另需证明。

## Four labels · 四个相邻面标签

[VertexNeighbor](Onsiteability/VertexNeighbor.lean) orders the incident faces as base, top, right and diagonal. Both tiles determining an edge gate lie within the transverse half-width of any site of its arena. Thus [both edge controls](Onsiteability/EdgeReadout.lean), forward and inverse, have a concrete label dependence. [VertexReadout](Onsiteability/VertexReadout.lean) tracks the two different light cones on either side of the initial residue and obtains agreement on the entire vertex box from those four labels. The bound `vertexSize` already includes this loss.

[FourLabels](Onsiteability/FourLabels.lean) evaluates this rule by an explicit extension of every quadruple. On each finite torus the resulting table satisfies (11) and (12) at the same entries. It may still depend on the vertex and the volume. See the [printed types](../work/check/four-labels-audit.log).

原文 [面补稿分次顶点分解](../input/supplement/face.md#分次顶点分解)中的有限标签元组在本构造可取四元组。对固定顶点及环面，远处标签的延拓与结果无关。仍需证明对于平移及改变环面大小可选取同一原型。

## Uniform edge · 跨体积的开边原型

[UniformEdge](Onsiteability/UniformEdge.lean) fixes the orientation and ordered label pair circuits before the target grid size. This includes every gate near either endpoint. The same home mesh is part of the family. The face half-length $n$ still follows all gate and vertex bounds. The new threshold on the **number** of faces follows $n$ and the common patch comparison. See [the unfolded statements and audit](../work/check/uniform-edge-audit.log).

[CircuitMove](Onsiteability/CircuitMove.lean) unwraps a valid local circuit to the plane before placing it on another torus. [FullShift](Onsiteability/FullShift.lean) implements the simultaneous coordinate change on the three types of register. It is only used to define translated gates. The depth-four bound belongs to the translated circuit itself.

[HomeWindow](Onsiteability/HomeWindow.lean) links the four incident tiles of the temporary grid to the corresponding tiles at any target vertex. [PhysicalWindow](Onsiteability/PhysicalWindow.lean) compares the actual periodic input on the whole graded patch by the uniqueness of the plane action and exact covariance of the target. [LinkedFace](Onsiteability/LinkedFace.lean) and [LinkedActions](Onsiteability/LinkedActions.lean) separately align the carrier and reference products.

[LinkedControl](Onsiteability/LinkedControl.lean) follows the initial residue through its cone. [LinkedEdge](Onsiteability/LinkedEdge.lean) includes the new odd generators. Finally [EdgePrototype](Onsiteability/EdgePrototype.lean) applies this comparison only on the required middle and keeps the entire home circuit.

依据[面补稿第 (10) 式之后的原型要求](../input/supplement/face.md#消去边的作用)。原型取得后不再逐边重选，实际半径和端部损失未变。最低面数六保证几何窗口嵌入，物理输入的共同稳定阈值另取充分大。此处跨体积统一的是开边门表。顶点齐次因子的选择与全局相位仍要分别处理。

## Uniform vertex · 跨体积顶点原型

[UniformVertex](Onsiteability/UniformVertex.lean) fixes one four-label table of homogeneous vertex factors and one phase for each vertex multiplication law before the number of faces in the target torus. The [printed types](../work/check/uniform-vertex-audit.log) include the concrete setup and both local and global laws.

[RegularCopy](Onsiteability/RegularCopy.lean) transports one honest representation and reference to all fresh graded slots. [LinkedGate](Onsiteability/LinkedGate.lean) compares the two routes for moving a gate. [LinkedCorner](Onsiteability/LinkedCorner.lean) and [LinkedSecond](Onsiteability/LinkedSecond.lean) handle occupied sites and gaps in both directions. The reference on the new odd generators enters [LinkedReference](Onsiteability/LinkedReference.lean) before the [full vertex action](Onsiteability/LinkedResidue.lean) is compared.

[PieceTransfer](Onsiteability/PieceTransfer.lean) permits a change of ambient complement. It tests the corrected local matrix action and proves membership of the translated factor in a decomposition of the destination unitary. [VertexPrototype](Onsiteability/VertexPrototype.lean) uses these actual translates in the ordered product. [VertexMultiplier](Onsiteability/VertexMultiplier.lean) transports the phase of (12) without changing it.

至此，式 (11) 与式 (12) 的顶点代表和逐点乘法相位在所有充分大的环面使用同一个四面标签表。每个体积的全部顶点因子相乘后，与总余量之间仍有一个整体相位，其大小可以依赖完整配置和体积。未假定该相位有局部表达。后续步骤须由受控电路的作用恢复局部相位差，并逐层匹配盘上的障碍。
