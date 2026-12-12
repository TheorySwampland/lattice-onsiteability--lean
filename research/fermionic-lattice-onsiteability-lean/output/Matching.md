# Disk comparison · 原盘匹配

[The paired theorem](Onsiteability/MatchedResult.lean) constructs both trials on one physical disk and one oriented arc under a common bound. [The equivalence](Onsiteability/AtlasResult.lean) uses the two trials in descent order. The choice of grading and the timing of stabilization are recorded in [Statement](Statement.md). 下文从条件比较引理出发，最后给出实际构造和同盘量词。

## Endpoint degree · 左端次数

[Match (1)–(5)](../input/supplement/match.md#次数的算符实现) uses unit faces indexed by their upper right vertices. [PlaquetteMask](Onsiteability/PlaquetteMask.lean) retains an edge if either incident face is present. Subtracting the curl of the masked face field from the masked curl leaves only the exterior neighbor’s coefficient. The full boundaries agree because the divergence of the curl is zero.

[EastBoundary](Onsiteability/EastBoundary.lean) cuts the edge field by the half-plane $v_1\ge0$. At a constant value $z$ the only nonzero divergence lies where the half-plane cut crosses the mask boundary. If column zero is the integer interval $[l,h]$, the lower point $(-1,l-1)$ carries $z$ and the upper point $(-1,h)$ carries $-z$. This is proved in arbitrary additive coefficients and for the round mask $v_1^2+v_2^2\le n^2$. It uses no traversal order outside that column.

[CurrentMap](Onsiteability/CurrentMap.lean) and [DegreeCurrent](Onsiteability/DegreeCurrent.lean) sample the actual blocked cochains with the spatial shifts used by the controls. The defect and associator expressions give (3) and (5) as equalities of functions. [CapScore](Onsiteability/CapScore.lean) sums over any finite cap containing the lower point and excluding the upper point. A column with output labels $x$ uses the input $(gh)^{-1}x$ for the two-cochain. The order of the four factors in (45) gives the negative of the additive coboundary, which agrees with it in coefficients modulo two.

[ColumnGrade](Onsiteability/ColumnGrade.lean) and [GradeAssociator](Onsiteability/GradeAssociator.lean) compute parity of the actual operator on moving columns. The disk’s own input degree cancels in the conjugation. [GradeTest](Onsiteability/GradeTest.lean) uses *all* projections and their sum to obtain one operator equality. [MeasuredGrade](Onsiteability/MeasuredGrade.lean) invokes the previously proved comparison of physical disks.

[专项 37 项](../work/check/measured-grade-audit.log)打印了输入条件和公理。`Vanishing.measured_grade` 是条件引理。它需要在任意要求的尺度以上，找到一套合法盘、边带电路和长弧因子，使同一分辨率上的盘酉逐列齐次，区间酉保持标签且次数等于上述截断边场的帽内总和。它不预设结合子次数、强类消失或不同盘的见证相同。角坐标、传播和支撑界由后文的[实际构造](Onsiteability/SetupTrial.lean)给出。

## Oriented scalar arc · 标量层与有向长弧

[Match (6)–(7)](../input/supplement/match.md#标量的圆盘计算) starts from an ordinary lift of the scalar density. [ScalarBlocking](Onsiteability/ScalarBlocking.lean) removes both constant weak terms by a group sum and a block of side $|B|$. It retains the original third cochain $c$ and therefore its fourth coboundary. The primitive for this weak correction uses no division in the circle group.

[ScalarFlux](Onsiteability/ScalarFlux.lean), [ScalarArc](Onsiteability/ScalarArc.lean) and [RimSum](Onsiteability/RimSum.lean) implement the oriented sum. For each axis $p$ the positive terms occupy $(M+p)\setminus M$ and the negative terms occupy $M\setminus(M+p)$. Cutting by $v_1>0$ leaves a telescoping difference along column zero. If that column is $[l,l+n)$, its two sampled values are at $(1,l)$ and $(1,l+n)$. The order in (45) reverses this difference. [ArcAssociator](Onsiteability/ArcAssociator.lean) accordingly reads the lower endpoint with a minus sign on the input $(ghk)^{-1}y$.

[LabelDiagonal](Onsiteability/LabelDiagonal.lean) and [DiagonalDelta](Onsiteability/DiagonalDelta.lean) use a single resolution of the identity. With the interval and its actual first part diagonal on that resolution, (60) gives the identity. [FourScore](Onsiteability/FourScore.lean) computes (57) as the phase of $-\kappa_4$. [ScalarColumns](Onsiteability/ScalarColumns.lean) also checks both endpoint supports and evenness as explicit premises. The comparison gives $-\kappa_4+T_\omega(\chi)=\delta z$ in additive notation. Negating the equality supplies the required primitive for $\kappa_4-T_\omega(\chi)$. The same closed $\chi$ is used throughout.

[MeasuredScalar](Onsiteability/MeasuredScalar.lean) 和 [ColumnReduction](Onsiteability/ColumnReduction.lean) 将两种逐列检验连回同一个 `Vanishing` 和同一套装配。第一次的结论允许做次数修正，随后提取的实际密度才进入第二次检验。这个归约允许分别选盘。[配对构造](Onsiteability/CommonTrial.lean)进一步给出共同的盘。每次都要求先固定统一余量，再选足够大的盘、边带和实际区间分解。参见[专项 37 项](../work/check/measured-scalar-audit.log)。物理盘上的局域截断、真实电路、边帽和基变换见下文。共轭前在某个块帽内的齐次性也不能直接当作共轭后在题面帽内的齐次性。

## Transport to the working basis · 原盘与扩大盘之间的运送

[Comparison](../input/supplement/comparison.md#运送原见证) is used in reverse to test a calculated disk against the physical witness. Write $R$ for the retained registers including collar pads, $T$ for the deep ancillary factors, $Z$ for their genuine representation and $W$ for the change to the working basis. The operator on the original cut is
$$
U_g=(W^{-1}Y_gW)\,Z(s(g))^{-1}.
$$
[UnpadLift](Onsiteability/UnpadLift.lean) checks agreement of the action on the whole algebra of $T$, including odd observables. This gives support on $R$. Padding back recovers the full conjugate exactly. The extension multiplier of $Z$ cancels against its part of the full parity in (41). No multiplicative law for $Y$ is imposed. [UnpadRange](Onsiteability/UnpadRange.lean) controls conjugation by $U_g$ and by its inverse. [PullDisk](Onsiteability/PullDisk.lean) supplies the resulting `Agrees` and `BoundaryValid` given the full computation on the core and the transported circuit on the collar. The latter uses the actual circuit to check the index.

[LiftedFormula](Onsiteability/LiftedFormula.lean) transports the chosen interval, its own first half and the left associator together. [LiftedDegree](Onsiteability/LiftedDegree.lean) splits the original associator using the support theorem and then carries both factors to disjoint, possibly larger, regions. This permits a cap made of whole blocks in the working basis. [LiftedScalar](Onsiteability/LiftedScalar.lean) computes (60) and (57) there and uses injectivity of conjugation to recover the original operator identities.

[LiftedTest](Onsiteability/LiftedTest.lean) 和 [LiftedReduction](Onsiteability/LiftedReduction.lean) 对应 [专项 20 项](../work/check/lifted-reduction-audit.log)。`GradeDisks` 和 `ScalarDisks` 是此归约的两个中间目标。前者要求在两个分离区域分别容纳原帽的像，并在左区验每列次数。后者要求保留原端帽局域偶性，对同一次共轭后的盘、区间、左半及两端给出同一分辨率。两者都要求可在任意所需大尺度上取得物理检验。

## Calculated disk · 从环面电路截到物理圆盘

[BulkSection](Onsiteability/BulkSection.lean) and [BulkComparison](Onsiteability/BulkComparison.lean) use the specific device on each block. The original family acts trivially on the deep auxiliary product, whose genuine section action is recovered by selecting its anchors. The entire enlarged net agrees with the physical test net on the belt. [PullCircuit](Onsiteability/PullCircuit.lean) transports a circuit in a sector by cutting the inverse change of basis to the sector plus its propagation neighborhood. The equality holds as unitaries, so no phase is lost.

[CoreConjugacy](Onsiteability/CoreConjugacy.lean) cuts both $W$ and the product of $W$ with the actual input circuit. This second use checks the action of the cut $W$ on the output of the input circuit. [CoreCircuit](Onsiteability/CoreCircuit.lean) appends the true auxiliary product as a layer. [CalculatedDisk](Onsiteability/CalculatedDisk.lean) combines the two calculations. The only agreement inside the disk required of $Y$ is its action on the patch obtained by enlarging the core by the range of the cut $W$.

[专项 15 项](../work/check/calculated-disk-audit.log)保留了完整类型。`Blocking.calculated_disk` 还需要实际的扩大盘电路、上述局域等式以及带内准确实现共轭缺陷的电路。原盘的宇称、平面作用、正逆传播和两个指标检验在此条件下都由证明给出。

## Three sectors · 同一代表的两半区间

[The long arc](../input/supplement/match.md#长弧的左端) is treated without identifying a prescribed sector circuit with the circuit produced by the cutoff. Write the full defect as $Q(PH)$, with $Q$ the omitted arc. On an input strictly in the middle, the inverse acts first by $Q^{-1}$, which fixes the input. The inverse circuit agrees there with the inverse cutoff. [SectorQuotient](Onsiteability/SectorQuotient.lean) therefore localizes $(PH)\,\mathrm{cutoff}^{-1}$ to the end regions. [SectorCap](Onsiteability/SectorCap.lean) and [SectorAdjust](Onsiteability/SectorAdjust.lean) use its propagation to split it into homogeneous endpoint factors in the physical caps of width $r$. The wider caps used for measuring degree enter only after this construction.

[SectorFactors](Onsiteability/SectorFactors.lean) retains the given first and last circuits. [SectorPatch](Onsiteability/SectorPatch.lean) grows supports by the light cone of the basis change. [SectorProgram](Onsiteability/SectorProgram.lean) concatenates three genuine implementations and [SectorReading](Onsiteability/SectorReading.lean) recovers the exact prescribed values after raising the measured disk and interval back to the working basis.

[专项 16 项](../work/check/sector-reading-audit.log)给出 `Blocking.sector_reading` 的完整前提和核验。这里用一套边带电路得到了允许的左右端点调整。分次齐次端点可以同为奇。后文为两个下降阶段分别给出 `Y` 的内区比较、三个扇区的实际门表和精确乘积。

## Scalar schedule · 标量盘的有限排程

[The exact diagonal defect](Onsiteability/ScalarDisk.lean) uses an honest reference on all retained factors. The sector product, its two selected halves and the endpoint signs use one resolution and one lift. [ScalarSectors](Onsiteability/ScalarSectors.lean) gives these identities before any support estimates. [Audit of 14 declarations](../work/check/scalar-sectors-audit.log).

[WindowSample](Onsiteability/WindowSample.lean) detects a difference of sampled phases at a single label and builds an even gate on its enlarged window. [RimCircuit](Onsiteability/RimCircuit.lean) schedules only the positive and negative crossing sets. [ScalarLayout](Onsiteability/ScalarLayout.lean) gives the disk, three sector circuits and both endpoint supports given a geometric layout, local readout and the reference circuit. The common dependence radius is independent of the disk. [Audit of 22 declarations](../work/check/scalar-layout-audit.log). 后文从原模型取得几何包含、读数和盘内作用。

## Finite readout · 单盘装配与有限读数

[ScalarTrial](Onsiteability/ScalarTrial.lean) constructs the physical interval with the same first part and both pulled endpoints. The actual interior comparison and the geometric window inclusions are hypotheses. [PatternReadout](Onsiteability/PatternReadout.lean) first groups all columns with the same retained assignment. A projected operator lies in its range exactly when every local test selects that assignment. This gives equality under transport even for zero projections. [PlaneRegisters](Onsiteability/PlaneRegisters.lean) assembles the onsite reference on any nonempty retained subset and constructs the fine and coarse fields. Outside the retained set the fields copy one retained value. All required windows must be inside, so the choice there is irrelevant. [Audit of 23 declarations](../work/check/plane-registers-audit.log).

## Scalar core · 标量内区比较

[PackedRegisters](Onsiteability/PackedRegisters.lean) returns all three auxiliary slots to a single device. [PackedDensity](Onsiteability/PackedDensity.lean) uses the actual quantum program's columns and keeps the volume scalar, including the shift from recentering. [AnchorCover](Onsiteability/AnchorCover.lean) lifts each periodic window meeting the core back to the plane. When every such anchor is retained and its window fits, [ExcessDensity](Onsiteability/ExcessDensity.lean) expresses the remaining sum on exterior labels alone. [ScalarCore](Onsiteability/ScalarCore.lean) locates the excess gate on the complement and obtains exact conjugation on the whole core algebra. The retained size and covering assumptions remain geometric obligations. [Audit of 36 declarations](../work/check/scalar-core-audit.log).

## Physical scalar trial · 实际周期计算的盘检验

[DensityTrial](Onsiteability/DensityTrial.lean) takes the very same extracted density after parity erasure. The control period, color cost, density range and device size predate the disk. [InputVolumes](Onsiteability/InputVolumes.lean) chooses a compatible volume after the disk. [PackedTrial](Onsiteability/PackedTrial.lean) then constructs the physical measurement. The remaining hypothesis of the geometric reduction is `RoundTrials`, stated solely in terms of the disk, arc, masks and windows. [Audit of 8 declarations](../work/check/density-trial-audit.log).

## Scalar disk · 实际标量盘与奇阶结果

[RoundNorm](Onsiteability/RoundNorm.lean) identifies the integer mask with the Euclidean lattice disk. With physical spacing $p=2nd^2$ and reading radius $b$, choose $w=p+b$. The true radius exceeds the rescaled mask radius by $4w+1$. [RoundArc](Onsiteability/RoundArc.lean) and [RoundSector](Onsiteability/RoundSector.lean) allow the western half to cross the branch cut, using a strict angular margin for half-open bins. [RoundPole](Onsiteability/RoundPole.lean) locates the sampled endpoints at the actual south and north caps, including the one-step offset. [RoundLayout](Onsiteability/RoundLayout.lean) proves all required inclusions uniformly in the disk radius.

[ScalarResult](Onsiteability/ScalarResult.lean) constructs `ScalarDisks` from the extracted density, its block lift and the preceding parity erasure. `after_erasure` measures the fourth class against the supplied physical witness. `sufficient_of_grade` leaves only `GradeDisks` in the general implication. [OddOrderResult](Onsiteability/OddOrderResult.lean) proves the full disk-level equivalence for every finite odd-order quotient and for a quotient whose degree-three binary cocycles are all coboundaries. [Audit of 46 declarations](../work/check/odd-order-result-audit.log). The odd-order theorem uses the full witness. Only the earlier odd cyclic result discards the higher tests.

## Graded reset · 逐块零次数的受控电路

[ColumnAction](Onsiteability/ColumnAction.lean) uses an actual physical unitary in each column, with block parity degrees and full normalization on each physical block. [ResetColumn](Onsiteability/ResetColumn.lean) evaluates the commutator with a one-site label translation. On the column $x$ this gives $F(x)F(x^{i\gets1})^{-1}$ exactly. Conjugating the test by label translations resets the earlier sites in the chosen color order. The local operator depends only on the propagation neighborhood. [ResetProduct](Onsiteability/ResetProduct.lean) telescopes the ordered product all the way to the constant field. This retains all signs without choosing argument branches.

[BackgroundBlock](Onsiteability/BackgroundBlock.lean) realizes the constant-field operator with even block factors and one exact phase. [NeutralSchedule](Onsiteability/NeutralSchedule.lean) bounds the cost by the propagation and block radii. Each gate has zero degree on every block in each column, even after deleting other gates. If the input is supported on a subset, the new circuit uses only its fixed enlargement. [Audit of 70 declarations](../work/check/neutral-schedule-audit.log).

## Graded edge · 实际顶点余量与两种边门词

[RelativeGrade](Onsiteability/RelativeGrade.lean) computes the degree of the actual vertex residual after two coherent controls. [PhysicalWord](Onsiteability/PhysicalWord.lean) checks the sign between the scheduled product and the algebraic word. The implementation uses the scheduled product itself. The sign belongs to the exact unitary quotient. [PanelProfile](Onsiteability/PanelProfile.lean) proves the block degrees and equality of cropped schedules where the fields agree.

[MaskCurrent](Onsiteability/MaskCurrent.lean) identifies the centered periodic incidence with the planar current away from the seam. [WiredGrade](Onsiteability/WiredGrade.lean) and [GradedProduct](Onsiteability/GradedProduct.lean) identify the disk and rim degrees under the right-action convention. Both residuals have degree zero after right division by the respective physical words. For the rim this is a calculation assuming the assigned disk profile and stationary reference. Identifying the physical supports and realizing that disk are separate steps. [Audit of 75 declarations](../work/check/graded-product-audit.log).

## Graded crop · 分次盘截断

[GradedCrop](Onsiteability/GradedCrop.lean) restricts the neutral circuit and the actual edge program with margins fixed before the disk radius. [RelativeBoundary](Onsiteability/RelativeBoundary.lean) uses agreement on the full core algebra to confine the multiplication defect to the belt. [Audit](../work/check/graded-crop-audit.log).

[SectorJoin](Onsiteability/SectorJoin.lean) orders the three neutral pieces together with the corresponding edge words. Moving a preceding word past a later correction conjugates the correction and enlarges its support by the corresponding light cone. [BeltWords](Onsiteability/BeltWords.lean) obtains the exact ordered defect $Q(PH)$ and the east profile of $PH$. [RoundProgram](Onsiteability/RoundProgram.lean) uses one block chart for the disk and all three pieces. See the [sector](../work/check/sector-join-audit.log), [belt](../work/check/belt-words-audit.log) and [round](../work/check/round-program-audit.log) audits.

盘内截断和扇区重排都保留门序。选定的东半弧由南至北。西侧算子在乘积左端，实际区间仍由同一边界电路经截断和端点调整取得。

## Physical cap · 端帽和基变换

[CapSelection](Onsiteability/CapSelection.lean) adds every block whose enclosing window meets the enlarged south cap. This contains the image of the measured cap after the physical change of basis. The window diameter bounds the second enlargement. [CapAnchor](Onsiteability/CapAnchor.lean) locates the lower endpoint inside the selection and excludes the upper one. [PhysicalScore](Onsiteability/PhysicalScore.lean) sums the block degrees and obtains the column readout on the resulting region, disjoint from the transported north cap. [Audit](../work/check/cap-result-audit.log).

[TargetSplit](Onsiteability/TargetSplit.lean) splits the onsite product into its inside and outside products without a residual scalar. The inside section has trivial defect for the **full retained parity**. [PackedCore](Onsiteability/PackedCore.lean) checks the changed action on the entire enlarged core patch. [RaisedTrial](Onsiteability/RaisedTrial.lean) combines the removed bulk representation with the exterior product. Both are disjoint from the active region. [PackedGrade](Onsiteability/PackedGrade.lean) realizes the calculation with one bundled device per site. [Audit](../work/check/packed-grade-audit.log).

真实的盘提升只用允许的边带寄存器。外部真表示用于提升读数，和截断电路交换。它使全环面的标签都按所选截面移动。盘外没有增加参与原缺陷的寄存器。

## Common disk · 同盘配对

[GradeReady](Onsiteability/GradeReady.lean) fixes the uniform budget. [GradeVolume](Onsiteability/GradeVolume.lean) chooses a compatible torus after the requested radius, satisfying five divisibility conditions. [SetupTrial](Onsiteability/SetupTrial.lean) takes the first two controls and the real register projections from the installed grid. [GradeResult](Onsiteability/GradeResult.lean) obtains `GradeDisks`. The third-class measurement permits the erasure. The scalar trial uses the very density obtained after that erasure. [AtlasResult](Onsiteability/AtlasResult.lean) concludes with the exact stable conjugator and the existing necessity theorem. [Audit](../work/check/atlas-result-audit.log).

For the paired readout take graded spacing $p=2nd$ and scalar spacing $pd$. With graded slack $w$ and scalar width requirement $a$, enlarge the scalar slack to $w+pa$. [The radius identity](Onsiteability/MatchedDisks.lean) is

$$
(pd)l + 4(w+pa)+1 = p(dl+4a) + 4w+1.
$$

[CommonTrial](Onsiteability/CommonTrial.lean) chooses the uniform bound before $l$. The original compatible restriction on this disk supplies valid intervals for **all** long arcs. Both calculated trials use the same disk, east arc and bound. Each has its own permitted restriction, actual circuit table and factorization. The comparison with the physical witness applies on that common geometry. [MatchedResult](Onsiteability/MatchedResult.lean) keeps both lifts, the erasure and density, `Degree.StrongZero` and `InImage` together. [Audit](../work/check/matched-result-audit.log).

先用第三层测量取得次数修正，再从修正后的密度确定第二次计算所需的界。两者确定后才统一放大余量并按上式选同一物理盘。原见证在该盘上先固定一套限制和边界电路，再处理全部合规长弧。两次计算均使用该盘和东半弧，允许各自的限制与区间代表。无需假定不同代表逐项相等。
