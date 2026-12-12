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
