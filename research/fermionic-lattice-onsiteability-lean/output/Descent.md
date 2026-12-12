# Vertex descent · 顶点次数下降

## From the physical rule · 从物理顶点原型到强三类

[VertexClass](Onsiteability/VertexClass.lean) starts with the same disk data as the [uniform vertex construction](Grid.md#uniform-vertex--跨体积顶点原型). It retains all the original operators in the conclusion. The [audit](../work/check/vertex-class-audit.log) prints the exact hypotheses, the extracted class and the conditional primitive.

[VertexDensity](Onsiteability/VertexDensity.lean) evaluates the four-label tuple at $0,e_y,e_x,e_x+e_y$. Let $V$ be the selected table and $\epsilon_g$ its degree. The right-action cochain on **input** configurations is
$$
d_g(x)=\epsilon_g(g\cdot x).
$$
The projective action on each vertex gives $d_{gh}(x)=d_g(h\cdot x)+d_h(x)$. [VertexDescent](Onsiteability/VertexDescent.lean) uses the verified product of the degrees in every actual torus to obtain the zero total of $d_g$ for every periodic input, including configurations meeting the seam.

The [spatial lift](Onsiteability/Degree.lean) gives a constant three-cocycle. Its vanishing test is independent of the lift for the given density. The [primitive](Onsiteability/DegreePrimitive.lean) under that test gives two finite-coordinate edge controls after blocking by the group order.

[下降补稿式 (1)–(3)](../input/supplement/descent.md#强类与分块)在这里使用输入标签。左模上链与本工程右作用约定之间的换元在一次上链处已显式完成。三上闭链取自当前的顶点表。**仍需把该类与原盘见证匹配**，才能由题设的偶结合子推出强三类消失。这里未把消失判据当作原题新前提。

## Block extraction · 分块与实际边门

[WeakDegree](Onsiteability/WeakDegree.lean) clears both constant weak terms after blocking by the group order. The finite sum of the weak cocycle in its last argument contributes exactly the required multiple. This keeps the face cochain $c$ itself and hence the same constant three-cocycle. It works with any abelian coefficients.

[CoarseGrid](Onsiteability/CoarseGrid.lean) identifies the actual vertices of the fine torus with a pair consisting of a coarse vertex and a position inside its block. [BlockSample](Onsiteability/BlockSample.lean) follows this equivalence through the periodic seams. [BlockBoundary](Onsiteability/BlockBoundary.lean) proves the three incidence and coboundary identities of [match (1)](../input/supplement/match.md#次数的算符实现) for the input convention.

[MajoranaDegree](Onsiteability/MajoranaDegree.lean) reads the degree of the existing sign-corrected word by conjugating with each block parity on the complete algebra. [BlockSite](Onsiteability/BlockSite.lean) uses the regular mode at the first vertex of each coarse block. These modes are already present and pairwise distinct. In [ZoneDegree](Onsiteability/ZoneDegree.lean), the ordered product of the residual operator and the inverse edge word has zero degree at every block. This uses multiplication of parity eigenvalues even when the site operator and its mode do not commute.

[BlockExtraction](Onsiteability/BlockExtraction.lean) supplies one pair of finite edge controls for all sufficiently large volumes with the prescribed blocking. For each full label configuration [the actual decomposition](Onsiteability/EvenBlocks.lean) gives
$$
D_g(z)=\lambda_{g,z}\left(\prod_iY_i(g,z)\right)M_g(z),
\qquad Y_i(g,z)\text{ even on the }i\text{th block}.
$$
Both $M$ and the $Y_i$ refer to the same residual action. The phase is unique for these choices. The [audit](../work/check/block-extraction-audit.log) records the expanded definitions.

这里落实的是[匹配式 (2)](../input/supplement/match.md#次数的算符实现)在每个固定标签下的算符分解。采用已核验的 `Texture.unit`，双线性门顺序为终点再起点，带原工程的交叉符号修正。顶点块使用已有正则槽，偶因子由实际商的局部共轭选取。与补稿另添独立模式、直接写成 `V_v` 乘一根 Majorana 的步骤存在表示差别。现阶段已证其逐块次数和相位分解，未据此宣称整个量子控制、截盘步骤或相位密度已完成。

## Conditional scalar step · 条件性的标量化

[ParityReduction](Onsiteability/ParityReduction.lean) uses the same four-label table, block length and physical setup in both steps. For any lift of that table's density, **if the computed three-cocycle is a constant coboundary**, [Degree.primitive](Onsiteability/DegreePrimitive.lean) supplies one pair of local edge functions for every sufficiently large grid at that blocking. The condition is explicit in `Setup.ScalarStep`. See [the audit](../work/check/parity-reduction-audit.log).

[ControlChange](Onsiteability/ControlChange.lean) conjugates by the corrected Majorana word at the two label vectors. The output and input incidences cancel the exact degree of each physical block. [EvenControl](Onsiteability/EvenControl.lean) evaluates the resulting action at a distinguished face label of each coarse cell. Its product agrees with the required local action, by the exact twisted law on that block. This proves triviality of the remaining conjugation on every physical factor.

[ScalarResidue](Onsiteability/ScalarResidue.lean) proves a unique phase $\delta_g(z)$ at each full output vector and its exact twisted multiplication law. In particular the same phase works at all lifts of $g$. No claim about the locality of the whole phase is needed for the operator identity.

[次数消去补稿式 (4) 及后续顶点门](../input/supplement/descent.md#顶点次数与偶门)在此落实到固定标签的算符。标签在环面上的每一种取值都有周期延拓。两次控制乘积仍需调度成含量子控制寄存器的局域电路。尚待证明原盘相容性给出上述常数原像，及由实际标量层完成第二次下降和匹配。

## Explicit block · 显式末块门

[GradedOrder](Onsiteability/GradedOrder.lean) and [GroupPiece](Onsiteability/GroupPiece.lean) choose a fixed internal order for each block. A permutation of the ambient product produces a scalar which is retained in the complement. [WordPiece](Onsiteability/WordPiece.lean) reads the component of the corrected edge word as the designated Majorana raised to the incidence bit.

[ExplicitBlock](Onsiteability/ExplicitBlock.lean) uses these exact components, without invoking a new choice of phase at the target vertex. The operator in the middle is the ordered product of the translated vertex representatives. On its two sides are the inverse mode component for the output labels and the reference conjugate of the input mode component. Conjugation of this mode can be computed at its single site. [ExplicitControl](Onsiteability/ExplicitControl.lean) proves the scalar law again for that particular choice of operator.

[LabelWindow](Onsiteability/LabelWindow.lean) and [BlockWindow](Onsiteability/BlockWindow.lean) show that, for edge functions supported in a box of radius $a$ and a block of $d$ faces per side, a common label radius $a+d$ suffices. This includes signs due to the order of scheduled gates. [BlockGeometry](Onsiteability/BlockGeometry.lean) checks the physical support on the periodic grid.

[核验报告](../work/check/explicit-control-audit.log)同时打印 `blockUnit`、`blockGate`、`explicitControl` 和 `ScalarLaw`。与按局部共轭直接选取的代表相比，此处显式固定每块内的乘积顺序。重新导出了整体标量群律，没有把两种选取的相位视为相同。仍保留同一次数消去条件 `Erases`。

## Coherent schedule · 同一条受控电路

[SelectionSchedule](Onsiteability/SelectionSchedule.lean) selects one unitary by orthogonal projection and tests its local support. [WindowSchedule](Onsiteability/WindowSchedule.lean) colors common windows. Disjointness of the physical factors at fixed labels permits reordering their products. The readout windows can overlap across layers.

[ControlSchedule](Onsiteability/ControlSchedule.lean) handles the face controls and the installed open edges. [WordSchedule](Onsiteability/WordSchedule.lean) uses the signed pair product with its correction in the actual layer order. [ControlAssembly](Onsiteability/ControlAssembly.lean) adds the explicit block gates. With a label test of physical radius $l$, choose the common physical radius $R=l+2n(a+3d)$, where $2n$ is the face side, $a$ bounds the two edge functions and $d$ is the blocking length. The color period $2R+1$ must divide the physical torus side. The whole circuit has depth and diameter bounded by $8\max(2R,|\mathrm{box}(R)|)$.

[专项报告](../work/check/control-assembly-audit.log)保留了 `Reader` 的读出条件和 `Erases` 的同一强三类原像要求。`Setup.Uses.scheduled_scalar` 给出一条对全体标签扇区同时成立的电路，其值为共轭子的正向选择。实现原题方向时使用伴随电路。具体新增读出与压回原题单个设备的工作另列。

## Quantum reduction · 量子标签与实际共轭

[FaceRegister](Onsiteability/FaceRegister.lean) places a pure bosonic regular representation of the quotient at each physical site. The sites with faces anchored there are read, and the unused sites transform by the same honest action. [JointLabel](Onsiteability/JointLabel.lean) constructs the joint resolution. Starting with a nonzero column, independent shifts at the sites reach each specified assignment. [FullLetters](Onsiteability/FullLetters.lean) then proves that every periodic face field has a nonzero column. The label test has physical radius zero.

For input labels $z$, let $J(z)$ be the explicit four-part product. Write $A$ and $T$ for the two padded actions and $w$ for the added bosonic action. [QuantumColumn](Onsiteability/QuantumColumn.lean) and [QuantumProgram](Onsiteability/QuantumProgram.lean) show that the **same** scheduled circuit $W$ works on every projection $P_i$, with $\bar g$ the image of $g$ and $z_i$ the input field on the finite grid.

$$
 W^{-1}(A_g w_g)W P_i =
 \delta_{\bar g}(\bar g z_i)\, T_g w_g P_i.
$$

The right side lands in a column whose field is $\bar g z_i$. The input phase $\lambda_h(z)=\delta_h(hz)$ has the exact law $\lambda_{hk}(z)=\lambda_k(z)\lambda_h(kz)$. [QuantumReduction](Onsiteability/QuantumReduction.lean) retains the first vertex lift, the strong-class premise, the edge primitive and one bound on its label support, in that order. Divisibility of the coarse side by the color period suffices and gives a tail within one fixed period.

[对应补稿](../input/supplement/descent.md#顶点次数与偶门)中的面寄存器由每个物理格点上的玻色真表示实现。实际只读各面原点。完整性涵盖所有周期标签，并保留逐列共轭中的相位。这里仍以同一顶点次数的强三类有原像为条件，未由盘检验推出。尚需把三个辅助槽装入题面的一个设备，并提取、匹配和消去第四层。见[专项报告](../work/check/quantum-reduction-audit.log)。

## Returning to one device · 合并为题面设备

[PatchProduct](Onsiteability/PatchProduct.lean) proves equality of the product over the tiled reference and the product over sites. [SiteTensor](Onsiteability/SiteTensor.lean) and [RecordedProduct](Onsiteability/RecordedProduct.lean) group the actual representations and even reference rays at each site. In particular the input product still contains the given physical $F_L(g)$.

[SlotTransfer](Onsiteability/SlotTransfer.lean), [SpareShape](Onsiteability/SpareShape.lean) and [SpareUnitary](Onsiteability/SpareUnitary.lean) transfer both local algebras and their specified parity. The device has two complex modes and a bosonic factor of dimension $D|B|^2$. A temporary fourth tag mediates the boson coordinate change so that coincident source and target addresses when $|B|=1$ pose no problem. [SingleDevice](Onsiteability/SingleDevice.lean) and [DeviceReturn](Onsiteability/DeviceReturn.lean) apply the same coordinate change at all sites to every gate and both products. The change fixes the physical algebra. Only the new device occurs in the resulting singleton blocking.

[ProgramReturn](Onsiteability/ProgramReturn.lean) and [ProgramTail](Onsiteability/ProgramTail.lean) prove a sufficient condition in terms of the actual residual phase. Suppose the same finite-support function $F$ on the face labels works for all sufficiently large coarse sizes $N$ under consideration. For every periodic field $x$ of side $dN$, in additive notation, the required equation is

$$
\lambda_g(x)=c_{g,N}+\sum_{v\in(\mathbb Z/N)^2}
\big(F(\tau_{dv}(gx))-F(\tau_{dv}x)\big).
$$

Here $c_{g,N}$ may depend on the size. `Potential.stable` takes this equation and `Erases` with the original mesh, its rule and the two edge functions. It constructs the diagonal circuit, returns all gates to the single-device format, chooses one period and uniform bound, and invokes `scalar_lift` to absorb the final character.

[专项报告](../work/check/program-tail-audit.log)列出了完整前提和传递公理。对应[补稿的末次标量消去](../input/supplement/descent.md#标量的提升与消去)。这里处理已有同一有限原像的情形。原盘没有提供这个原像。一般情形还要完成有限增量的提取、盘上三类和四类比较，以及可能的二上链修正。

## Scalar image · 第四层的像条件

[RegularColumns](Onsiteability/RegularColumns.lean) and [SlotReadout](Onsiteability/SlotReadout.lean) construct the projection and Majorana rotation sign together with the translated true representation on tag two. `HasColumns` is an explicit property of this particular representation. A bare `RegularCopy` only asserts the site action, reference and covariance.

[TwoLabels](Onsiteability/TwoLabels.lean) and [SlotAction](Onsiteability/SlotAction.lean) refine the output of the four controls. The first label reads tag three as before. The second now reads the label part of tag two, which the earlier controls could entangle. Right multiplication by the new projection restricts the **proved operator equality** on the old column. No commutation with the earlier controller is asserted. The target factors into its translated reference, the tag-three action and the tag-two action, so its joint transition and single-mode sign are computed separately on these same projections.

[CoarseField](Onsiteability/CoarseField.lean) and [CoarseReadout](Onsiteability/CoarseReadout.lean) retain all $d^2$ original labels per coarse cell, together with one auxiliary letter. Every periodic configuration of the first alphabet comes from a fine field. [ProgramDensity](Onsiteability/ProgramDensity.lean) uses the exact input law to give `Density.Laws` for a common scalar density on these fields. This step uses all sufficiently large sizes before imposing divisibility for the final schedules.

[ScalarStage](Onsiteability/ScalarStage.lean) and [QuantumStage](Onsiteability/QuantumStage.lean) invoke the signed texture circuit on the intermediate action. [ImageCorrection](Onsiteability/ImageCorrection.lean) pulls the scalar density back on the first coordinate and uses the second for $T_\omega$. [ImageTail](Onsiteability/ImageTail.lean) chooses a single allowed period for the six parts of the conjugator. [ImageLift](Onsiteability/ImageLift.lean) proves invariance of the image test under new lifts and constant conventions for the same density.

[对应判据第 3 步](../input/supplement/criterion.md#有限判据)和[补稿末段](../input/supplement/match.md#标量的圆盘计算)。[核验报告](../work/check/scalar-image-audit.log)中 `DensityTail.single` 只需一份与实际相位相符的密度及其一次提升，允许强四类为非零的像元素。修正使用既有第二槽在最后标量化后的分次正则表示，控制字母与原面字母不同。辅助维数仍为 $4D|B|^2$。尚需证明同一顶点表允许 `Erases`，实际标量在所有大体积有统一密度，以及原盘检验给出这份密度的像条件。

## Reset comparison · 单格点重置与原盘入口

[InstalledTail](Onsiteability/InstalledTail.lean) fixes the labelled regular copy before installing the vertex rule on all sizes. `Vanishing.labelled_grid` constructs these data from the disk test. `InstalledTail.extraction` and `InstalledTail.primitive` then refer to exactly these operators and this lift.

[CoarseRatio](Onsiteability/CoarseRatio.lean) writes $V_J(x,y)=J(x)J(y)^{-1}$ for the relative operator of the four controls, before the readout is added. The input law gives the exact ratio

$$
\mathrm{Ad}_{A(s(g))} V_J(x,y)\ V_J(gx,gy)^{-1}
=\lambda_g(x)\lambda_g(y)^{-1}\,1.
$$

[Variation](Onsiteability/Variation.lean) requires one coordinate change for the two relative operators **and** the conjugation of the input. For [ResetRule](Onsiteability/ResetRule.lean), $y$ differs from $x$ by resetting one whole coarse cell to the background. At a sufficiently large reference size, fill any finite box with the requested letters and evaluate the reset at the origin. [ResetDensity](Onsiteability/ResetDensity.lean) proves that its restricted past gives a common density, provided the comparison holds for matching boxes. There is no premise about the value of the volume phase.

[ThreeTests](Onsiteability/ThreeTests.lean) displays the three outstanding comparisons in `InstalledTail.sufficient`. For odd order the norm calculation solves the degree test. For a cyclic quotient the previously verified fourth-degree primitive solves the image test. [OddCyclic](Onsiteability/OddCyclic.lean) therefore reduces this subclass to the reset comparison.

[原稿局域代数事实与两次下降](../input/supplement/descent.md)以及[原盘匹配](../input/supplement/match.md)在此分开。一般情形仍要证明三类消失、单格点重置的跨体积局域比较和四类落像。奇阶循环商群也还保留重置比较。见[专项报告](../work/check/reset-density-audit.log)。

## Local product comparison · 局部双边乘积

[WordTrim](Onsiteability/WordTrim.lean) and [WordTransport](Onsiteability/WordTransport.lean) compare $U(a) X U(b)^{-1}$ for the signed edge representation. To remove one index $i$, the exact sign reads the row of the ordering form against the **current field with $i$ cleared**. After any finite list of such removals, the two exterior products cancel if the remaining bits coincide and each remaining active gate commutes with $X$. A common sign is never dropped before this cancellation.

[ParallelTrim](Onsiteability/ParallelTrim.lean) gives the disjoint even version. [ResetWindow](Onsiteability/ResetWindow.lean) and [ResetList](Onsiteability/ResetList.lean) match windows across the seam. [Sandwich](Onsiteability/Sandwich.lean), [RowMatch](Onsiteability/RowMatch.lean) and [SignedSandwich](Onsiteability/SignedSandwich.lean) compare two volumes. If $X$ is supported within $r$ coarse pitches and every gate within three pitches of its center, centers within $r+3$ suffice under the stated exterior agreement. Signs read one further row of cells. The output is supported within $r+6$.

[核验报告](../work/check/reset-window-audit.log)中 `PairAt.parallel` 和 `PairAt.signed` 共用一个坐标变换。应用到实际四段程序，还需逐层提供中心配对、门平移、未改变区域和输入作用的相容证明。

## Four-layer variation · 四层实际控制的酉之商

[MatchAt](Onsiteability/MatchAt.lean), [FineMatch](Onsiteability/FineMatch.lean) and [FineEdges](Onsiteability/FineEdges.lean) pass from shifted coarse fields to every fine label used by a corner, edge or incidence bit. [LayerShape](Onsiteability/LayerShape.lean), [BoundedControls](Onsiteability/BoundedControls.lean) and [UnchangedControls](Onsiteability/UnchangedControls.lean) bound the gate supports and show that a remote gate is unchanged under a single reset.

[TileProduct](Onsiteability/TileProduct.lean) fixes the phase of the tile reference exactly. [PairedTile](Onsiteability/PairedTile.lean) and [PairedCell](Onsiteability/PairedCell.lean) compare all three types of physical address with a single shift. [ModePairing](Onsiteability/ModePairing.lean), [PairedControls](Onsiteability/PairedControls.lean) and [PairedLast](Onsiteability/PairedLast.lean) carry the gates, the homogeneous vertex factors and the reference-rotated mode without reselecting phases.

[ResetPatch](Onsiteability/ResetPatch.lean) records the two fields on each side, the shared shift and the available radii. [LayerComparison](Onsiteability/LayerComparison.lean) and [ControlVariation](Onsiteability/ControlVariation.lean) start with the identity, then pass through the last block, signed word, open edges and face gates, in that order. For support bound $a$ on the two bit rules and block length $d$, the variation fits a physical radius of $(2nd)(a+d+25)$ about the changed cell.

[专项报告](../work/check/control-variation-audit.log)中 `Reset.Patch.compare` 在两个环面给出四段酉之商的逐算符等式及双边支撑。`Reset.Patch.linked` 在此基础上还要求原物理输入连同辅助槽的共轭在该窗口内相容。实际应用需要构造这个相容窗口，最后代入重置比较。

## Common density · 跨体积密度已经构造

[BalancedWindow](Onsiteability/BalancedWindow.lean) uses the admissible plane action on any fixed box, together with the chosen physical shift. [InteriorTile](Onsiteability/InteriorTile.lean) locates each site of this box in its actual fine face. [InputSite](Onsiteability/InputSite.lean) reduces the carrier and regular products to their individual onsite action there. [InputPatch](Onsiteability/InputPatch.lean) intertwines the same input including its auxiliary factors.

[ResetLocal](Onsiteability/ResetLocal.lean) uses one origin on one fixed reference torus and all centers on every sufficiently large target. The coarse label radius $2(a+d)+32$ is independent of both sizes. The coordinate change used for the input operator is the very one used for both variations. Consequently `InstalledTail.common_density` produces the density from the given `Erases` data and the physical installation. No reset comparison or density is needed as a separate premise.

[TwoLifts](Onsiteability/TwoLifts.lean) now exhibits the actual first lift and, conditional on its vanishing, the second density, its recentering and its four-cocycle. `InstalledTail.two_tests` uses the two cohomological comparisons. It allows the second comparison to be proved uniformly for all permitted primitives. When one specific primitive and one successful scalar lift have been found, `DensityTail.single` suffices directly.

[核验报告](../work/check/odd-cyclic-audit.log)给出了这一步的原始类型。这里解决了此前的 `ResetLocal` 缺口。一般商群的剩余缺口为把同一见证上的两次盘测量与这些实际提取的强类相联系。

## Odd cyclic quotient · 奇阶循环商群的完整等价

For a finite central extension with quotient $B$ cyclic of odd order, [`atlas96_odd_cyclic`](Onsiteability/OddCyclicResult.lean) proves the original candidate equivalence for every admissible input and normalized section. It includes no extra condition on the face gates, available modes, residual phase or scalar lift. The disk-level convention is exactly the one recorded in [Statement](Statement.md).

The degree-three cocycle has coefficients of exponent two. Summing its last argument gives a primitive after multiplication by $|B|$, and this multiplication is the identity for odd $|B|$. For the scalar layer the existing cyclic calculation in [Cyclic](Onsiteability/Cyclic.lean) applies because each circle phase admits a root of that order. The auxiliary sign cochain can then be trivial. The device and the circuit give the exact finite-volume equation, including the remaining character.

Two additional equivalences use precisely the same stabilization conclusion. `odd_cyclic_index_iff` requires an agreeing disk on each sufficiently large disk with its original defect supported in the belt and of index one. `odd_cyclic_square_iff` uses the entire [`SquareTable` predicate](Onsiteability/SquareTable.lean), including its uniform bounds and positive primitive. Neither asserts that the first obstruction is automatically trivial.

[专项报告](../work/check/odd-cyclic-audit.log)打印了题面谓词、子类定理类型和传递公理。一般有限群的必要性仍由 `necessity` 给出。奇阶和循环性都是这里明示的子类限制，未加入一般题面。特别地，本结果不把任意一次单独读出的方形指标等同于整张 `SquareTable`。
