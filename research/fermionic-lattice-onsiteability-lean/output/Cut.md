# Finite cut · 有限切口

This note tracks [the finite-edge argument](../input/supplement/cut.md) in the Atlas cache supplement at `1144556c`. The [original manuscript](../input/manuscript/work/local-sewing-route.md) uses a normal form on long finite edges. The results below concern local algebras of actual finite sets of modes and boson factors. No limit, infinite straight chain, or choice of a state at infinity enters the proof.

## One band · 单切口

[Band](Onsiteability/SingleCut.lean) uses two disjoint input regions $L,R$ and three pairwise disjoint output regions $O,I,P$. All three tests refer to the same $u$. Writing $\alpha=\mathrm{Ad}_u$ and $A_S$ for the entire mixed matrix algebra on $S$, require preservation of the grading and
$$
\alpha(A_L)\subseteq A_{I\cup O},\qquad
\alpha(A_R)\subseteq A_{I\cup P},\qquad
\alpha^{-1}(A_I)\subseteq A_{L\cup R}.
$$

For the straight strip these are the input neighborhoods $(c-2r,c]$ and $(c,c+2r]$, the output band $I=(c-r,c+r]$, and its two outer flanks. Onsiteability uses $\alpha(x)=uxu^*$. Evenness of $u$ implies grading preservation by `Cut.preserves_even`. One can also invoke this result directly for a grading-preserving conjugation.

The two factors in (1) are literally
$$
X=(\alpha(A_L)\vee A_O)\cap A_I,\qquad
Y=(\alpha(A_R)\vee A_P)\cap A_I .
$$

* [Cut.support_iff](Onsiteability/CutSupport.lean) proves minimality. For every graded $D\leq A_I$, $X\leq D$ exactly when $\alpha(A_L)\leq D\vee A_O$. The proof uses [projection](Onsiteability/TraceProjection.lean) and the [intermediate algebra identity](Onsiteability/Intermediate.lean). Enlarging a disjoint exterior preserves this support.
* [Cut.support_pair and support_generate](Onsiteability/CutPair.lean) derive graded commutation and generation. Inverse propagation is used for generation. Forward propagation and disjointness separate the two outer flanks.
* [Band.decompose](Onsiteability/SingleCut.lean) supplies an actual linear equivalence $X\otimes_{\mathbb C}Y\simeq A_I$ by multiplication. [Cut.internal_even and internal_odd](Onsiteability/CutTensor.lean) give its multiplication rule on pure tensors. Passing an odd right factor through $x$ changes $x$ to its grade. [Band.dimension](Onsiteability/SingleCut.lean) gives $\dim X\dim Y=d_I^2$ with $d_I$ the number of joint basis states. [Band.commutant](Onsiteability/SingleCut.lean) and the reversed band give the two graded commutants.

此处的交集公式已证明与最小支撑子代数等价。没有将“取带外系数就生成两侧因子”加为假设。乘法使用通常向量空间上的张量积，右因子为奇时的乘法律单独证明。详见[完整的单切口前提与传递公理](../work/check/single-cut.log)。

## Trace proof · 迹论证

The internal product proof avoids classifying finite graded simple algebras. [Faithfulness](Onsiteability/TraceFaithful.lean) and [finite duality](Onsiteability/TraceDual.lean) give the trace projection onto an arbitrary star subalgebra. If graded $C,D$ supercommute and generate the patch, then for even $y\in D$ the projection into $C$ is even and commutes with $C$, hence with the whole patch. It must be scalar. For odd $y$, cyclicity and grading invariance give $\tau(xy)=-\tau(xy)$ for all $x\in C$. Thus [the trace factors](Onsiteability/GradedTrace.lean) on every ordered product. [OrderedProduct](Onsiteability/OrderedProduct.lean) proves surjectivity and [CutContraction](Onsiteability/CutContraction.lean) recovers every coefficient by applying the left dual and testing on the right. Finally [CutCommutant](Onsiteability/CutCommutant.lean) uses strict dimension comparison to prove maximality.

这一论证适用于含奇生成元的因子。只用一次带内迹与有限维对偶，无需先判定单矩阵块或双矩阵块。见[基础定理审计](../work/check/cut.log)。仅由维数乘积尚未得到维数逐个为平方或两倍平方，更未推出指标一的电路。

## Segment · 两切口与指标平方

[Segment](Onsiteability/CutSegment.lean) has two bands for the same unitary, each written with the outward input first. Let $K$ be the input interval and $M$ the output middle between the bands $I,J$. Require $K$ disjoint from the two outer input neighborhoods, the three output regions pairwise disjoint and separated from the two outer flanks. The remaining tests are transport of $K$ into $I\cup J\cup M$ and inverse transport of this union into $K$ plus its two exterior input neighborhoods. These tests allow $M$ empty.

[Exterior](Onsiteability/Exterior.lean) identifies the interval image as the graded commutant of the outward factors in the three output regions. Consequently [Segment.interval](Onsiteability/CutSegment.lean) gives (3), the exact equality with the two inward factors joined to $A_M$. [Subproduct](Onsiteability/Subproduct.lean) proves the dimension multiplication used here even when the factors are strictly smaller than the full spatial algebras.

[Cut.ratio](Onsiteability/CutRatio.lean) is $\dim X/d_V^2$ for the chosen left input and the left half $V$ of the output band. This is the positive rational **square** of (2). It makes no assumption about perfect squares. The orientation is from the geometrical left input to the right output.

* Reversing the two sides gives the reciprocal. For a common segment, [Segment.ratio_eq](Onsiteability/CutRatio.lean) proves constancy provided the input interval is the union of the two inward halves and the middle.
* [Segment.composite_factor](Onsiteability/CutComposition.lean) proves (4) for three aligned segments of $v,u,uv$. The $v$ segment has middle $N$, the $u$ segment acts on $N$, and the latter and the composite have the same middle. Their output bands must be nested and $u$ must transport the two old bands into the new ones. The two endpoint factors can overlap. Their dimensions multiply because their inverse images under $u$ are in disjoint regions. For the disjoint union of the two denominator halves this proves multiplication of the ratios.
* [Segment.widen_ratio](Onsiteability/CutWiden.lean) compares nested cuts of the same input interval. The new band covers the old right band and an additional portion of the old middle, and misses the opposite band and the remaining middle. The new denominator adds this same portion. [Cut.ratio_fixed](Onsiteability/CutWiden.lean) computes one when the relevant input is untouched.

这里单独验证代数推导。实际调用还须指定有限列、环向顺序和各个窗口，证明它们满足相应的包含和分离，详见[完整参数和审计](../work/check/segment.log)。同一窗口满足下一节条件时还可与题面重叠比比较。

## Finite overlap · 实际切口测试

[Cut.Window](Onsiteability/CutWindow.lean) makes the window conditions in (5) explicit. Let $S$ be the finite ambient region and $K,J$ the two measured windows. The statement [uses inverse conjugations](Onsiteability/Index.lean). Set $\alpha=\operatorname{Ad}_{u^{-1}}$. Write $I=V\sqcup W$ for the common band and fix left and right input neighborhoods $L,R$ and their respective exteriors $O,P$.

* A segment for $K$ ends at this band with inward input $L$. Its middle and far band are disjoint from the common band and the remote part of $J$, which meets the common band exactly in $W$.
* The reversed calculation uses a segment for $J$ with inward input $R$. The same conditions apply with $V,W$ and the two sides exchanged. Both segments use the same $u^{-1},S,I,L,R,O,P$ with the corresponding orientation. The auxiliary far bands can be chosen separately.

[Cut.overlap_index_sq](Onsiteability/CutOverlap.lean) gives
$$
\operatorname{overlapIndex}(S,K,J,u)^2
=\frac{\dim_{\mathbb C} X}{d_V^2},
\qquad X=(\alpha(A_L)\vee A_O)\cap A_I.
$$
In particular [Cut.index_one_iff](Onsiteability/CutOverlap.lean) proves that the original unnormalized equality of sums of squared matrix entries holds exactly when $\dim_{\mathbb C} X=d_V^2$. No root or logarithm choices are used in that equality.

For (6), [DualBasis](Onsiteability/DualBasis.lean) chooses a basis $e_i$ of a subalgebra $C$ and its dual $f_i$ for the normalized bilinear trace. The [Casimir sum](Onsiteability/Casimir.lean) $T_C(x)=\sum_i e_i x f_i$ commutes with every element of $C$. It is basis independent. Its value on one is even. The scalar even center and trace normalization therefore give $T_C(1)=\dim(C)\,1$. [CasimirTrace](Onsiteability/CasimirTrace.lean) verifies the defining trace pairing on the ordinary commutant. [TraceTwist](Onsiteability/TraceTwist.lean) and [TwistedAverage](Onsiteability/TwistedAverage.lean) convert it into the projection onto the graded commutant. In the bilinear trace the transpose of right multiplication by the band parity on the odd part acts on the left.

[TwistTrace](Onsiteability/TwistTrace.lean) and [DoubleTrace](Onsiteability/DoubleTrace.lean) compute the same double sum in two ways. For two graded factors $C,A$ of a band with $n$ states and their graded commutants $D,B$ this gives
$$
\dim(C)\dim(A)\,\eta(D,B)^2=n^2\,\eta(C,A)^2 .
$$
Applying this identity to $C=X$, $A=A_W$ gives the dimension factor in (5). [DropFactor](Onsiteability/DropFactor.lean) removes the remote factors via trace projection. [ObservedOverlap](Onsiteability/ObservedOverlap.lean) specializes the trace dual to adjoints of normalized matrix units and keeps the direction of conjugation.

[完整审计](../work/check/cut-overlap-audit.log)给出原始测试、窗口与维数比的定义和传递公理。这里证明了满足窗口条件时的等价。尚需对题面每个允许的圆环用实际弧长和格点坐标构造所需窗口，尤其是短窗口延长及边界余量。也尚未证明指标一的偶电路正规形。

## Block type · 分次矩阵块分类

The dimension calculation alone does not determine the grading. We use a [minimal central corner](PaperLib/Analysis/CStarAlgebra/FiniteCorner.lean) and [the matrix theorem for simple C* algebras](PaperLib/Analysis/CStarAlgebra/FiniteSimple.lean) from Google DeepMind. The [port record](PaperLib/README.md#finite-matrix-decomposition) includes the additional spectral projection dependency from TauCeti.

The product and sum of a minimal central projection $z$ and its graded image determine the two cases. Their product is an invariant central projection. If it is one, $z=1$. Otherwise they are orthogonal, and their sum is a nonzero invariant central projection and therefore one. [Corner.classify](Onsiteability/CornerExchange.lean) proves a star isomorphism to a single matrix block or to two identical matrix blocks exchanged by the grading. [Corner.nonsquare](Onsiteability/CornerDimension.lean) excludes the latter when the dimension is an integer square, using irrationality of $\sqrt2$.

For the very same windows of (5), [Cut.index_values and Cut.index_one_blocks](Onsiteability/IndexClass.lean) give the value in $\mathbb Q_{>0}\cup\sqrt2\,\mathbb Q_{>0}$, and at index one a star isomorphism of each band factor with the full algebra on its corresponding half. The [audit](../work/check/classification.log) includes the imported and derived statements.

分次不变中心幂等元的平凡性由前面证明的标量偶中心得出。平方维数排除双块，但单块上的分次尚可有不同的偶奇维数。要得到保持分次的酉共轭，还须处理辅助模式和奇偶性。

## First layer · 指标一的单切口偶门

[Cut.index_one_gate](Onsiteability/CutAlign.lean) starts with the same inverse-conjugation windows, disjoint halves $V,W$ of $I$, and the literal test `IndexOneAt`. Let $A,B$ be two fresh regions, disjoint from $I$ and each other, with at least one mode in each. Then one even local unitary $z$ in $I\cup A\cup B$ satisfies both equations
$$
\operatorname{Ad}_z(X\vee A_A)=A_{V\cup A},\qquad
\operatorname{Ad}_z(Y\vee A_B)=A_{W\cup B}.
$$

Here $X,Y$ are the two support algebras of the original band. The hypotheses allow the auxiliary regions to include bosonic factors. In particular they can be chosen to host the true representations and invariant even rays constructed in [Reference](Onsiteability/Reference.lean). The gate theorem by itself does not choose sites or assign a group representation.

1. [MatrixIntertwiner](Onsiteability/MatrixIntertwiner.lean) takes a nonzero product of a pair of diagonal projections from the two systems of matrix units. Summing the corresponding columns gives an intertwiner. Its square norm is scalar by completeness, and [TableUnitary](Onsiteability/TableUnitary.lean) normalizes it by the faithful trace. This proves [inner implementation](Onsiteability/TableMap.lean).
2. The [quarter turn](Onsiteability/QuarterTurn.lean) by the unitary proportional to $1+iP_I$ sends each odd right element $y$ to $iP_I y$ and fixes even elements. The two resulting tables commute in the ordinary sense. [OrdinaryAlign](Onsiteability/OrdinaryAlign.lean) thus maps $X$ to $A_V$ by an ordinary local unitary $w$. Its parity is unrestricted.
3. Write $p\in X$ for an even internal implementation of the grading, with $p^2=1$. [FactorParity](Onsiteability/FactorParity.lean) supplies it by exact phase correction. Let $S(s,t)=(1+s+t-st)/2$ for commuting self-adjoint unitaries. Sandwich $w$ between two copies of $S(P_I,P_A)$. [KleinTransport](Onsiteability/KleinTransport.lean) shows this fixes every spectator in $A$ and transports the joint left factor, even for an inhomogeneous $w$.
4. With Majoranas $a\in A_A$ and $b\in A_B$, [ParitySwitch](Onsiteability/ParitySwitch.lean) uses $S(p,a)$ inside the joint factor and $S(P_I p,pP_A b)$ in its ordinary commutant. Their composite preserves the joint factor and sends $P_I P_A P_B$ to $P_A P_B$. Do this on the source and target. [ParityBalance](Onsiteability/ParityBalance.lean) composes the inverse target change, the spectator transport, and the source change. The resulting single gate fixes total parity. Uniqueness of graded commutants forces the right factor equation too.

中间换基算符可以没有确定宇称。真正用作门的只有最终复合酉，它是偶的，且同一扇门同时校正两侧。[审计](../work/check/alignment.log)列出实际类型、额外模式假设及传递公理。这一步尚未给出整圈或开边的分层电路。

## Four layers · 有限开边和整圈

[Cut.four_open and Cut.four_ring](Onsiteability/FourLayers.lean) produce a circuit of length exactly four with even gates, using the original `ValidCircuit`. These results take the following data. See the [unfolded audit](../work/check/four-layers.log) for the full types.

* An even unitary $u$ supported in the original region $S$ inside a separated physical placement. The enlarged net $n$ and a path of disjoint site blocks are specified. Each block has a mode. Each single block and each union of consecutive blocks has gate diameter at most $r$, with $r\geq4$.
* [BandLayout.Valid](Onsiteability/BandLayout.lean) for the selected cuts. Both windows are tested on the same $u$. The measured index is one at each selected cut. At each cut two fresh regions with at least one mode each are placed in the gate carrier. The carriers are small and pairwise disjoint.
* [Between](Onsiteability/Between.lean) for each block being implemented. This is the geometric coverage of its old input and new registers, the segment light cones, and separation of the middle from all chosen gates. It places no condition on the existence of a gate or on block preservation after conjugation.

[ReverseTest](Onsiteability/ReverseTest.lean) shows that testing one is unchanged when the inverse unitary is tested in the same windows. Thus the alignment gates may be taken for the direct action of $u$. [AlignLayer](Onsiteability/AlignLayer.lean) and [Between.normalizes](Onsiteability/Between.lean) produce one disjoint layer $W$ for which $Wu$ preserves each required full block algebra.

The proof of the last three layers implements the parity correction in (10) without multiplying odd block implementers. [BlockSign](Onsiteability/BlockSign.lean) first obtains the possible signs on block parity. [PairCorrection](Onsiteability/PairCorrection.lean) and [ParitySweep](Onsiteability/ParitySweep.lean) construct two layers $B$ of neighboring bilinears or identities with the prescribed signs away from the first block. Reversing the two layers and taking adjoints in the induction frees an adjacent pair. A sign on a parity operator is its own inverse. Then $B^{-1}Wu$ fixes each required block parity, so [BlockLayer](Onsiteability/BlockLayer.lean) supplies a single layer $T$ of even block implementers. The output circuit is $W^{-1}BT$.

* On an open strip the first block is a buffer. The conjugation agrees with $u$ on the entire algebra of the union of the remaining blocks, including odd inputs. There is no claim about the action on the buffer.
* On a ring, global parity forces the last sign. [CloseParity](Onsiteability/CloseParity.lean) and [ThreeLayers](Onsiteability/ThreeLayers.lean) absorb the remaining scalar in the final layer. The circuit equals $u$ as an operator, with identity on the added factors.

[末三层审计](../work/check/block.log)列出端点处理。层数不依赖切口数。这里以实际物理门径为输入，并未假定相邻列的物理直径自动有界。尚需从题面的圆环和有限边逐项提供几何条件、可用辅助模式及许可的真表示。

## Actual collar · 题面圆盘与弧长

[CircleNet](Onsiteability/CircleNet.lean) treats a finite active set with arbitrary real coordinates modulo a positive period. Using half-open arcs, [CircleBand](Onsiteability/CircleBand.lean), [CircleSegment](Onsiteability/CircleSegment.lean) and [CircleWindow](Onsiteability/CircleWindow.lean) instantiate the geometric premises of (1), (3), (5). If the propagation bound in either direction is $w$, a segment of length at least $2w$ with complementary length at least $6w$ has constant support ratio across its two endpoints. Two adjacent measured windows each of length at least $2w$ with at least $6w$ remaining realize the original test. Empty physical windows are allowed.

[ArcCone](Onsiteability/ArcCone.lean) and [CircleCircuit](Onsiteability/CircleCircuit.lean) prove the index of an even circuit is one by retaining just the light cone of one input near the cut. At the other cut the truncated circuit acts trivially. This uses locality along the belt. A circuit allowed to traverse the disk interior need not satisfy this hypothesis.

[ArcDistance](Onsiteability/ArcDistance.lean) uses the cosine rule and Jordan's inequality on the representative of the angle difference in $(-\pi,\pi]$. On the collar the radius is at least half the nominal radius. A physical step of max-norm $m$ changes the lifted arclength by at most $8m$. [BeltNet](Onsiteability/BeltNet.lean) checks the lift against the actual interval convention, including integer period shifts. For a valid depth- and range-$r$ circuit one can take $w=\operatorname{buffer}(r)/10$.

[Cut.belt_index and Restriction.boundary_iff](Onsiteability/BeltIndex.lean) prove that the **same** chosen circuit and equality to the **same** defect already imply every index test in `Restriction.BoundaryValid` for large disks. The original declaration retains the explicit tests. This argument uses the active algebra on which the circuit is given. It does not justify moving the test across a change of stabilization timing. 题面中的实际圆环、截断、边带、辅助因子和统一半径均按原定义代入，见[审计](../work/check/belt.log)。

## Boundary assembly · 传播有界盘上的实际正规形

[CirclePropagation](Onsiteability/CirclePropagation.lean) converts two-sided propagation into the containment of interval algebras on the circle. The argument removes all exterior registers by graded commutation. [CirclePadding](Onsiteability/CirclePadding.lean) separates the old active net from its added modes, allowing physical windows of dimension one. [CircleMesh](Onsiteability/CircleMesh.lean), [CirclePath](Onsiteability/CirclePath.lean) and [CircleNormal](Onsiteability/CircleNormal.lean) use $\lfloor P/(4w)\rfloor$ blocks with $P$ the circumference. The block size is between $4w$ and $8w$. The last boundary is checked across the seam. On the original input an overlap test with windows of length $2w$ gives the same ratio as one with windows of length $5w$. The exact circuit preserves the scalar of the given implementing unitary.

For a disk take $w=\operatorname{buffer}(r)/2=50(r+1)^2$. The old active belt may have no physical fermion at all. [LatticeAnchor](Onsiteability/LatticeAnchor.lean) rounds a point of radius $\rho-r-3$ to a lattice site in $A=\mathrm{core}_r\setminus\mathrm{core}_{r+6}$ at lifted arclength error at most eight. [ArcDiameter](Onsiteability/ArcDiameter.lean) and [BeltGeometry](Onsiteability/BeltGeometry.lean) give the required diameter and coverage on the union of the old belt and $A$. [Cut.normal_form](Onsiteability/BeltNormal.lean) constructs the four layers for every even unitary on the old belt with propagation at most $6(r+1)^2$ in both directions and full index one. The bound on gate range is $2000(r+1)^2$. No column density premise is needed.

[DefectSpread](Onsiteability/DefectSpread.lean) derives a bound of $3r^2$ for each actual pair defect from the three disk operators and regional parity. [WiderCut](Onsiteability/WiderCut.lean) clears unused device specifications so that increasing the bound preserves the original algebra literally. [PreparedBoundary](Onsiteability/PreparedBoundary.lean) and [BoundaryAssembly](Onsiteability/BoundaryAssembly.lean) use one system of reference representations on $A$ for all pairs. The common bound can be any $R\ge\max(r+6,2000(r+1)^2,2|B|)$ with the disk large for $R$. Exact equality holds between the original defect, the retained defect, the defect of the enlarged lifts and the value of the chosen circuit. This includes the nonsplit case, with the full parity after extension.

`After.initial_iff_circuits` gives both directions uniformly over large disks, either forbidding or permitting initial bosonic devices. Both sides require disk agreement and support on the initial belt. The reverse implication uses the circuit test on the enlarged system and invariance under adjoining idle registers. Neither side assumes a choice of interval data. See [final types and axiom report](../work/check/boundary.log).

原盘先测完整指标，再在内侧六格宽的环带统一补现场真表示。零费米密度的盘也适用。四层电路表示同一批原始缺陷，随后盘的共轭须用扩充后的盘酉。未证明任意旧盘可换作方格原型，亦未推出区间奇偶障碍或四上闭链类消失。

## Relative lifts · 不同盘提升的商

[Admissible.common_comparison](Onsiteability/CommonComparison.lean) fixes the input bound and obtains a larger uniform bound **before** the disk or cut. On each cut one product of genuine onsite representations with even invariant reference rays serves all systems of lifts that satisfy `Agrees` and `BoundaryValid`. For every pair of systems on that cut the actual quotient $B_g=U'_gU_g^{-1}$ is realized by a four-layer even circuit, with its full scalar. Both systems retain their original tables and defects. Each given even interval calculation can be retained separately, including its four-operator. [Audit](../work/check/lift-index.log).

The proof of [face (4)](../input/supplement/face.md) here uses the original periodic circuit as a common reference for conjugation. The two disk restrictions themselves can be general two-sided finite-propagation operators.

* [CircleFlow](Onsiteability/CircleFlow.lean) proves multiplicativity of the positive rational **squared** index on the real circle. When $v$ has width $y$, composition by $u$ uses the cut at $t-y$ after the middle shrinks. Constancy moves it back to $t$. [FlowCalculus](Onsiteability/FlowCalculus.lean) proves invariance under widening and inner conjugation at a controlled common scale. [FlowCharacter](Onsiteability/FlowCharacter.lean) uses the finite order of the quotient labels.
* [PhysicalCut](Onsiteability/PhysicalCut.lean) restricts the periodic input circuit to physical sites in the core, using its exact action on every local input, including odd ones. For this reference $W_g$, both $W_g^{-1}U_g$ and $W_g^{-1}U'_g$ are supported on the input belt. Nothing requires the reference defects to be circuits inside that belt.
* [BeltConjugation](Onsiteability/BeltConjugation.lean) proves that the two residuals put $B_g$ on a slightly wider belt. On that belt it is enough to keep only the light cone of $W_g$ to compute the conjugation by $U_g$. Given physical bound $m$, the narrow belt has width $m+8m^2$ and $R\ge m+16m^2$ suffices for the new conjugator. This argument avoids any independent assumption of conjugation invariance for arbitrary ambient maps.
* [RelativeIndex](Onsiteability/RelativeIndex.lean) and [PhysicalComparison](Onsiteability/PhysicalComparison.lean) use
$$
B_g\,\operatorname{Ad}_{U_g}(B_h)\,\Omega_{g,h}=\Omega'_{g,h}\,B_{gh}
$$
with both actual tables of index one. The squared index of $B_g$ is a positive character on a finite group and hence one. [ChangeCircuit](Onsiteability/ChangeCircuit.lean) applies the physical four-layer theorem. [ChangeExtension](Onsiteability/ChangeExtension.lean) retains the original interval operators under one simultaneous enlargement.

这一步建立同切口不同盘酉的实际四层商电路。不同切口之间缺失因子的配齐以及由商电路传送总区间与四相位是另外两步。

## Common disk · 不同盘切口的物理补齐

[Restriction.outer_choice](Onsiteability/OuterChoice.lean) embeds every restriction at the original bound $r$ into one [canonical cut](Onsiteability/OuterCut.lean) at a uniform larger bound. It keeps all sites in the original outer disk. Only the original collar receives new devices. Write $n=|G_b|$. Each new device has $r+1$ complex fermion modes and bosonic dimension $2(r+1)!\,n$. This deliberately coarse bound is finite and independent of the disk. No relation between the two original device assignments is required.

* [Dimension](Onsiteability/CommonDevice.lean). For old bosonic dimension $m$, use the complementary dimension $2(r+1)!/m$ and an independent label of dimension $n$. The factor two makes the output distinct from the old bosonic address. Fermions keep their original prefix of addresses.
* [Missing factor](Onsiteability/MissingFactor.lean). The old net is masked outside its actual inside set. All missing physical sites, absent or incomplete devices, and the fresh label belong to the complement. [Common net](Onsiteability/CommonNet.lean) proves disjointness and supplies a genuine action with an even invariant ray at each site. This uses [regular padding](Onsiteability/Reference.lean) on the missing factors with a fresh quotient label. The two sides may use different supplementary actions.
* [Change of coordinates](Onsiteability/CommonExchange.lean). At each collar site an explicit [matrix-unit swap](Onsiteability/BosonSwap.lean) takes the three bosonic labels to the single common device. The product is an even involution fixing all physical inputs, including odd ones. [BosonQCA](Onsiteability/BosonQCA.lean) transports both propagation bounds. [DiskPacking](Onsiteability/DiskPacking.lean) records only these physical data.
* [Full parity](Onsiteability/PackedDisk.lean). With onsite product $V$ and the bosonic coordinate change $w$, the new lift is $w(U_g V(s(g)))w^{-1}$. The full disk parity includes the parity of the supplement. Thus the new defect is exactly $w\Omega_{g,h}w^{-1}$. Every boundary gate is [conjugated individually](Onsiteability/RecodeCircuit.lean) with the same support and schedule.
* [Actual factors](Onsiteability/PackedInterval.lean). On every original gate the old and new strip membership tests agree. [The formulas](Onsiteability/PackedFormula.lean) conjugate using the same $w$ throughout. [The measurements](Onsiteability/PackedMeasurement.lean) recover the old degree, both endpoint tests and the old scalar four-operator. Redivision occurs before the change of basis.

[DiskComparison](Onsiteability/DiskComparison.lean) now proves the third comparison and signed fourth comparison for arbitrary cuts of the same disk. [CompleteDisk](Onsiteability/CompleteDisk.lean) takes any target passing the disk and boundary tests, packs it once and fixes two further product actions. It completes the resulting gate table on each long arc from any valid source for that arc. The three products and the gate table precede the arc.

这实现[面补稿式 (3)](../input/supplement/face.md#共同边带)在单设备题面中的补齐。真表示和补充盘宇称同时加入。可分别保留两套原盘的数据，无须假定两侧在补充空间取同一种表示。适用范围是同一几何圆盘的不同保留格点、设备和盘酉，尚未涉及圆盘转方格。[专项核验](../work/check/disk-comparison-audit.log)。

## Physical table · 纯物理盘的有限指标表

[Admissible.disk_table](Onsiteability/DiskTable.lean) uses only a uniform family of disk lifts passing the core, support and full index tests of `After.Initial`. [Vanishing.disk_table](Onsiteability/DiskTable.lean) specializes it to the original disk-level vanishing hypothesis. The table is obtained before choosing any arc, with no associator or four-phase input. The precise scope is printed in [the audit](../work/check/disk-table-audit.log).

For each sufficiently large closed physical disk, truncate the original periodic gates there, with empty circuit at the identity. [PlainReference](Onsiteability/PlainReference.lean) obtains the core action on **all** local operators. [Truncation](Onsiteability/Truncation.lean) proves that the cutoffs have exactly equal values on every sufficiently large compatible torus. Compute $\Theta$ using precisely the physical parity.

For `CircleNet.flow` the orientation is the squared dimension ratio for left input going to right output. In the inverse-conjugation overlap convention the [orientation identity](Onsiteability/FlowOverlap.lean) is
$$
\operatorname{overlapIndex}(u)^2 = \operatorname{flow}(u)^{-1}.
$$
[FlowTable](Onsiteability/FlowTable.lean) proves constancy at arbitrary real cuts and the alternatives $a^2/b^2$ and $2a^2/b^2$ for positive integers $a,b$.

[PhysicalTable](Onsiteability/PhysicalTable.lean) and [DefectFlow](Onsiteability/DefectFlow.lean) compare the original disk witness with a second lift which only has to agree on the core and satisfy the two-way range bound. The ordinary physical cutoff is placed in this second role using [PlainFlow](Onsiteability/PlainFlow.lean). Its defect is literally unchanged. [Subcircle](Onsiteability/Subcircle.lean) and exact spectator stability remove the enlarged net from the numerical measurement. [PlainPrimitive](Onsiteability/PlainPrimitive.lean) reads $\rho$ from the squared flow of the relative lift. For every cut $t$ the result is
$$
\rho(1)=1,\qquad
\rho(g)\rho(h)\operatorname{flow}_t(\Theta(g,h))=\rho(gh).
$$
[Uniqueness](Onsiteability/FlowPrimitive.lean) follows because the quotient of two positive solutions is a character of a finite group.

对应[面补稿式 (4)、(6)](../input/supplement/face.md#原型的取得)。`ρ` 是该文正向指标的平方表。其正性和两种数值形式直接由分次代数推出。此处仅固定一张圆盘的物理截断，尚未把不同半径和方形面的指标对齐。

## Square table · 从一个真圆盘到所有足够大的方形

[DiskTable.square_table](Onsiteability/SquareTable.lean) proves (5)–(6) with one pair of tables chosen before the face size. For the uniform boundary width $r$, put $k=100(r+1)^2$. Take a single disk with integer radius $n_0=8(100k)^2$ and center $(0,-n_0-1/2)$. The squares are the actual half-open lattice sets $[-n,n)\times[-2n,0)$ for every $n\ge n_0$. Their side length $2n$ can be chosen divisible by the microscopic period. Their lifted boundary coordinate is $n\arg(x+i(y+n+1/2))$ modulo $2\pi n$. Only the coordinate is circular. The support and all gates are on the true square.

1. [TangentAngle](Onsiteability/TangentAngle.lean) and [TangentColumn](Onsiteability/TangentColumn.lean) bound the signed arclength error from $-x$ by strictly less than half a lattice spacing, for the lifts needed inside the window. [TangentStrip](Onsiteability/TangentStrip.lean) and [SquareFrame](Onsiteability/SquareFrame.lean) identify each active band in the top box as exactly $-r\le y<0$.
2. [FlatWindow](Onsiteability/FlatWindow.lean) places the measured cut half a unit past the top ray. All four regions of the squared dimension ratio agree literally as sets of addresses. This handles endpoint inclusion without a generic-position assumption.
3. [DefectCutoff](Onsiteability/DefectCutoff.lean) keeps the full parity factor in the ordered product. [DefectMatch](Onsiteability/DefectMatch.lean) proves equality of the actual defect actions on a common input window, including odd inputs, from agreement in a finite light cone. [WindowMatch](Onsiteability/WindowMatch.lean) applies this at the tangent point without rotating the periodic input.
4. [SquareSupport](Onsiteability/SquareSupport.lean) uses a separate enclosing disk to fix the entire deep square algebra. It proves support on the frame and two-way propagation there. [SquareFlow](Onsiteability/SquareFlow.lean) moves from the top measurement to every cut of the frame. Both table values $j(g,h)$ and $\rho(g)$ are squared indices. The single disk determines them before any square is chosen. Only the threshold for the compatible ambient torus may depend on the face.

该结论只读原始物理门的实际截断。没有由支撑适配电路的存在性代替区域比较。所证偶数边长子列可任取大到满足周期整除。尚需用表值构造载体和面酉，完成开边和顶点处理。[专项核验](../work/check/square-table-audit.log)。

## Rim shift · 真实玻色与 Majorana 位移

The [rim permutation](Onsiteability/Rim.lean) moves by one physical site and follows all four corners of the half-open square. Its direction at the top is toward decreasing horizontal coordinate. [SitePermutation](Onsiteability/SitePermutation.lean) converts transport of complete local factors to two-way propagation. [RimIndex](Onsiteability/RimIndex.lean) measures the action on the row of height $-1$. The left input comprises columns $0,\ldots,15$. Its output comprises $-1,\ldots,14$. After adjoining columns $8,\ldots,23$ and intersecting with the band, one new factor remains at $(-1,-1)$. This yields the square of its Hilbert dimension as the exact flow.

* [BosonPermutation](Onsiteability/BosonPermutation.lean) realizes the permutation with actual even matrix-unit swaps. A register of dimension $d$ gives squared flow $d^2$.
* [MajoranaRotation](Onsiteability/MajoranaRotation.lean) uses $(1+c_x c_y)/\sqrt 2$ for a signed transposition of the first Majoranas. [HalfPermutation](Onsiteability/HalfPermutation.lean) composes such gates to obtain the desired permutation up to explicitly permitted signs. Every second Majorana is fixed pointwise.
* [ModeTurns](Onsiteability/ModeTurns.lean) rotates both real axes locally. The product of the shift and its rotated copy moves the whole complex mode. [MajoranaShift](Onsiteability/MajoranaShift.lean) thus obtains the square of the flow as $4$ and the positive flow as $2$.

对应[方形面式 (7) 前的载体说明](../input/supplement/face.md#方形面)。位移为有限偶酉，证明的是一步双向传播。没有宣称非平凡指标可由沿边的有界深度电路实现。这里允许按逐次有向交换产生分布在各处的符号，各第二分量保持固定。[专项核验](../work/check/rim-shift.log)。

## Shift table · 单个合规器件上的整表实现

[Tangent.Carrier.stabilized_table](Onsiteability/ShiftTable.lean) fixes the device and both onsite actions before the square size. Write the squared positive flow as $\rho(g)=2^{c_g}a_g^2/b_g^2$. The proof takes
$$D=|B|\prod_{g\in B}a_g b_g.$$
One complex fermion and a $D$-dimensional boson make up the auxiliary device at each site. For every $d\mid D$, [ShiftDevice](Onsiteability/ShiftDevice.lean) temporarily factors the boson as $d$ times $D/d$ and moves the first factor only. [RimRecode](Onsiteability/RimRecode.lean) proves preservation of the flow by measuring both presentations in their union. The two presentations have disjoint boson addresses, even when $d=1$. [CarrierExtension](Onsiteability/CarrierExtension.lean) also handles added graded factors at already occupied sites.

[ShiftReference](Onsiteability/ShiftReference.lean) uses the factorization with $d=|B|$ to produce a genuine auxiliary action with an even invariant ray. It independently constructs a reference on the full enlarged site. Both parity operators cover all modes in their respective regions.

[移位乘积](Onsiteability/RimProduct.lean)用同一周界代数上的指标乘法和逆元公式。不同群元或分子、分母的换码可以各自选择，不用假定交换性。把真表示和参考表示固定之后，每个足够大的面上可同时选择 $S_1=1$ 和全部 $S_g$。双向物理传播半径上界为 $3$，周界读数宽度为 $24$。这里得到的是辅助偶酉表，尚未将其与物理门截断相乘。[专项审计](../work/check/shift-table-audit.log)。

## Face lift · 固定面的完整乘法缺陷

[FaceTable](Onsiteability/FaceTable.lean) implements [equation (7)](../input/supplement/face.md#方形面). The action $X$ on the square, the auxiliary product $V$ and the shifts $S$ are fixed before the ambient torus size. One threshold works for every group element and every operator of the interior algebra.

1. [FaceProduct](Onsiteability/FaceProduct.lean) uses $X(s(g))=S_g(T_Q(g)V(s(g)))$. The auxiliary contribution cancels from the original defect because its representation is genuine and its own parity is present in the denominator. [FullFaceLift](Onsiteability/FullFaceLift.lean) proves the same formula for the defect of arbitrary fermionic group elements with projections $g,h$.
2. [FaceBelt](Onsiteability/FaceBelt.lean) places both inputs in the enlarged frame of thickness $r+1$. At width $w=\mathrm{buffer}(r+1)/10$, [FaceConjugation](Onsiteability/FaceConjugation.lean) and [FaceIndex](Onsiteability/FaceIndex.lean) measure
   $$S_g\,\mathrm{Ad}(V(s(g)))(S_h)\,\Theta_Q(g,h)\,S_{gh}^{-1}.$$
   At every cut its squared flow at width $6w$ is exactly $\rho(g)\rho(h)j(g,h)/\rho(gh)=1$. The full onsite product carries each frame subalgebra to itself. No commutativity with the shift is assumed.
3. [FaceInterior](Onsiteability/FaceInterior.lean) proves the actual torus cutoff equality by a forward light cone. [FaceAgreement](Onsiteability/FaceAgreement.lean) extends it to odd and mixed inputs with all new modes included. [FaceTail](Onsiteability/FaceTail.lean) compares against the product of the chosen onsite actions on the **whole torus** and proves that the square unitary itself is eventually constant.

`Admissible.face_table` 只用第一层的实际支撑和初始指标假设，`Vanishing.face_table` 从主读法导出同一结果。[专项审计](../work/check/face-table-audit.log)展开测量、面提升、乘法缺陷、稳定化和量词定义。所得单个半开方形的固定标签双向传播界为 $3+m^2$。尚未在整个环面铺设面门，也尚未把相邻面中段的读数转成边电路。
