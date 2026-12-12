# Interval factorization · 区间分解

These results address the [buffer and factorization argument](../input/supplement/pentagon.md#缓冲和分解) for the actual [Lean witness](Onsiteability/Restriction.lean). They use the full finite mixed algebra throughout. The order of the two conjugations is fixed by [delta](Onsiteability/Endpoint.lean).

## Exact factorization · 保相位的分解

[ValidCircuit.split_cone](Onsiteability/ConeSplit.lean) takes an increasing sequence of sets $A_j$ that contains each one-step neighborhood of the preceding set. Apply the circuit from right to left. At depth $j$ retain on the left all gates of the next layer supported in $A_{j+1}$. A remaining gate misses $A_j$, so it commutes with the left factor already obtained. This produces an equality of unitaries $X=X_LX_R$. Both lengths are the original depth, counting empty layers. No extra coloring is needed.

[Cut.split_cutoff](Onsiteability/ArcSplit.lean) gives this result for every split of the selected arc cutoff. The right factor stays on its original half. An enlargement by $8r^2$ suffices on the left for depth and range bounded by $r$. [Restriction.cut_factors](Onsiteability/IntervalSplit.lean) does this simultaneously for the entire table. [Restriction.assemble_factors](Onsiteability/SelectedInterval.lean) starts only with disk agreement and `After.Initial`. A single honest extension and a single table of exact four-layer circuits give factorizations at **all** admissible cuts of **all** long arcs, with trivial endpoint adjustments. The bound $R\ge\operatorname{beltBound}(\operatorname{regularBound}(B,r))$ suffices. The theorem stops at `Factors`.

## Discrepancy · 式 (60) 的内部切点

Write $a,b$ for the endpoints, $w=\operatorname{buffer}(r)/2$. On the arc $[a+w,b-w)$ the two conjugations in (60) agree on **even** inputs. [PatchCone](Onsiteability/PatchCone.lean) first follows a disk conjugation of range $r^2$ in the full disk and then the boundary circuit for another $r^2$. Sites of that cone off the belt are retained in the support estimate. [ArcMiddle](Onsiteability/ArcMiddle.lean) proves that its belt part lies inside the cutoff and misses both caps. [InteriorAction](Onsiteability/InteriorAction.lean) uses the original defect relation and the **product** of the two endpoint changes, which has even parity when both factors are odd. Regional parity acts trivially on the even input after the first conjugation.

For two factorizations $XY=X'Y'$, the unitary $X^{-1}X'=Y(Y')^{-1}$ belongs to the intersection of the two left and right support bounds. [FactorDifference](Onsiteability/FactorDifference.lean) uses the actual local algebra intersection and the arc geometry to bound this intersection by the above middle arc. [DeltaSplit](Onsiteability/DeltaSplit.lean) cancels the common action on the quotient. Equation (60) is unchanged exactly. With the same left associators, (57) is unchanged as well. These statements allow different split points but require the same total interval cochain.

## Uniform margin · 扩界与相容选择

[IntervalRetain](Onsiteability/IntervalRetain.lean) retains the original active devices and proves that the cutoff circuit of every interval is unchanged, gate for gate. [MoveCut](Onsiteability/MoveCut.lean) and [Repartition](Onsiteability/Repartition.lean) concatenate the two supplied half circuits, including any endpoint adjustments already represented by them, then split again at any newly admissible cut. This gives depth at most $2r$. Both new factors obey the old support bounds used in the discrepancy argument.

[IntervalChoice.Valid.move and vanishing_iff_margins](Onsiteability/IntervalMargin.lean) prove that the original vanishing condition permits every sufficiently large uniform bound, every admissible split and at least two spare layers on each half. The old starting witness may have saturated its bound. The disk and table are still chosen before the interval. The equality of the old and new interval, discrepancy, four-operator and cochain is part of the result. [Audit](../work/check/interval-geometry.log).

首层指标给出同盘同电路的区间分解。任一既有完整见证可以换到更大的统一界与任意合规切点，保留相位检验。此处没有从首层指标推出完整消失，也没有比较两个不同盘提升的四上闭链类。

## Odd endpoints · 兼容于非分裂扩张的奇端点

[ArcRoute](Onsiteability/ArcRoute.lean) samples a lifted arc at spacings at most one and rounds each sample on the six-site inner band. Repeated sites in the resulting walk can be erased. [slot_path](Onsiteability/SlotGeometry.lean) supplies distinct start, split and finish sites and two simple paths on the same spare band. No lower bound on the initial number of fermionic modes is required.

[OddEndpoint.uniform_adjust](Onsiteability/UniformAdjustment.lean) combines this geometry with the [regular device calculation](Onsiteability/RegularChoice.lean). One extension works for every permitted interval, every source choice passing the first three tests and every binary two-cocycle $\chi$. The new four-operator equals the old one multiplied by the phase
$$
(-1)^{\chi(g,h)\chi(k,l)+\omega(g,h)\chi(k,l)}.
$$
Here the exponents denote binary values. Both signs are present in [OddEndpoint.correction](Onsiteability/OddPhase.lean). The first arises from the odd endpoint operators and the second from the kernel of the extension.

[vanishing_iff_correction](Onsiteability/CorrectionCriterion.lean) shows that in the disk-level convention the corrected coboundary test gives exactly `Vanishing`. The forward implication uses $\chi=0$. The reverse constructs a new simultaneous witness with the supplied correction. The comparison still requires the actual interval, even associators and endpoint discrepancies in the statement. [Audit](../work/check/correction-criterion-audit.log).

[补稿 (4)–(6)](../input/supplement/comparison.md#奇端点和式-60)中的路径与两层余量现在均可构造。该等价没有更换题面，亦没有把相位检验改为任意标量。双盘之间比较出二上闭链及相对相位仍是另一步。

## Endpoint support · 自动端点支撑与标量性

[CapSpread](Onsiteability/CapSpread.lean) follows a finite propagation of range $j$ on the entire disk. A cap of radius $k$ grows to radius $k+8j$ while the new radius is at most half the disk radius. [IntervalRange](Onsiteability/IntervalRange.lean) bounds each disk lift by $r^2$ and each interval by $2r^2$, using the two half circuits separately. Put $B_r=100(r+1)^2$ and retain the net of the original disk. The two endpoint regions of radius $2B_r$ are disjoint because the arc and the omitted arc have length at least $4B_r$ each.

[CapSplit](Onsiteability/CapSplit.lean) and [DeltaSupport](Onsiteability/DeltaSupport.lean) estimate the **same** discrepancy at two divisions. With $F=O_{g,h}D_{gh}$, $H=D_gD_h$, write $d(X)=[F](X)[H](X)^{-1}$. At the first division $X=uv$ the operator $u$ lies in the left cap of radius $B_r$. At the other division the right half $v$ lies in the right cap of radius $B_r$. The left discrepancy is exactly $d(u)$ at either division. Its quotient in $d(X)$ is
$$
d(u)^{-1}d(uv)=\big[[H](u)F\big](v)\,\big[[H](u)H\big](v)^{-1}.
$$
The auxiliary left circuit has depth and gate diameter at most $2r$. The larger conjugator in this expression has propagation at most $11r^2$, and $8\cdot11r^2\le B_r$. Thus both discrepancies are supported in their respective enlarged caps. The original endpoint adjustments may individually be odd.

[EndpointScalar](Onsiteability/EndpointScalar.lean) splits the numerator and denominator of the whole-interval identity into products at these two disjoint ends. The left factor of the ratio equals (57). Since the total ratio is one and the local intersection is scalar, there exists a **unique** function of four group elements taking values in the circle. This requires the actual factors and an even endpoint decomposition of the associator. The phase test and the explicit endpoint support test are not premises.

[AutomaticSupport](Onsiteability/AutomaticSupport.lean) converts the enlarged caps to the exact support predicate by increasing the common bound and retaining the original disk. [ComputedCriterion](Onsiteability/ComputedCriterion.lean) gives equivalent forms of `Vanishing` where the exact circuit equations imply the index test and the other clauses imply the support test after increasing the bound. Both versions keep the same interval cochain in the even-associator and phase conditions. [Audit](../work/check/endpoint-geometry.log).

端点半径的放大是证明的一步。原固定半径下得到的是半径 $2B_r$ 的支撑界；扩大统一常数后，才满足定义中的 `EndpointSupport`。即使不预设该检验，(57) 也已逐点为唯一标量。标量性本身不蕴含余边界性。

## Pentagon · 五对象闭性

[IntervalChoice.four_cocycle](Onsiteability/FourCocycle.lean) proves that the unique four-phase is closed. The inputs are exactly `D.Large r`, `D.Long r I`, `a.Agrees`, `a.BoundaryValid`, `i.Factors` and `i.EvenAssociators` on this disk and arc. There is no extra clearance premise, no input path equation, no hypothesis on the phase and no use of `EndpointSupport`. The [same supplement](../input/supplement/pentagon.md#五个对象) numbers the bracketings from 1 through 14. [Independent audit](../work/check/pentagon.log).

* [NinePaths](Onsiteability/NinePaths.lean) names each of the 21 directed edges by its source and target. The two products along the path $1,2,4,10,11,13,14$ reduce to a common product along $1,6,9,14$ with different central multipliers. Cancellation leaves the four-cocycle equation with the orientation of `d4`.
* [PentagonEdge](Onsiteability/PentagonEdge.lean) identifies the basic path ratio with (57) by rewriting (3). [ThirdObject](Onsiteability/ThirdObject.lean) and [FourthObject](Onsiteability/FourthObject.lean) implement the two reductions in (10). [PentagonSquare](Onsiteability/PentagonSquare.lean) handles the three naturality squares. [PentagonClosed](Onsiteability/PentagonClosed.lean) instantiates the abstract paths. This algebraic step alone is conditional on the stated commutations and interior equality.
* [DoublePatch](Onsiteability/DoublePatch.lean), [HalfSites](Onsiteability/HalfSites.lean) and [HalfCommute](Onsiteability/HalfCommute.lean) prove the opposite-end commutations. For the first square let $L$ denote the actual left factors. The quotient in [CompositeQuotient](Onsiteability/CompositeQuotient.lean) is
$$
\big(\gamma_{k,l,m}\,f_k(L_{l,m})\,L_{k,lm}\big)^{-1}L_{k,l}L_{kl,m},
$$
where $\gamma$ is the left endpoint associator. Equation (45) gives a right expression. Both localizations fit in the physical $3r^2$ neighborhoods of the respective halves. The cap at the split needs radius $r+72r^2$ to cover their intersection. After another $2r^2$ of propagation, the required width is $r+88r^2$. This leaves the original cap margin because $2r+88r^2\le B_r$. See [JointCap](Onsiteability/JointCap.lean), [JointClearance](Onsiteability/JointClearance.lean) and [JointAction](Onsiteability/JointAction.lean).
* [PhaseAmbiguity](Onsiteability/PhaseAmbiguity.lean) proves that different endpoint decompositions of the same associator are related by a unique phase three-cochain. With the total interval cochain fixed, arbitrary admissible split points, half circuits and even endpoint decompositions give four-operators differing by the corresponding coboundary.

五对象推导在同一原盘、同一区间的实际算子上闭合。`four_change` 覆盖总区间算子相等的全部重分和端点相位自由度。两套不同区间代表或不同盘提升之间的比较需要额外证明。

## Third obstruction · 第三层奇偶度

[DefectIdentity](Onsiteability/DefectIdentity.lean) proves that the full-disk associator is exactly one, including the two kernel factors from the arbitrary section. [ArcAway](Onsiteability/ArcAway.lean) and [InverseInterval](Onsiteability/InverseInterval.lean) compare adjoint actions on the full algebra away from caps of radius $B_r$. Use the inverse of each side of the complete associator relation. This allows each successive interval operator to be replaced by the inverse of the full defect, including on odd inputs. The physical radius required along the longer route is $4r^2$. A neighborhood of width $r^2$ around the thickened interval accounts for the radial excursion of the conjugated interval. The comparison only projects back to the belt when testing a retained gate.

[AssociatorSupport](Onsiteability/AssociatorSupport.lean) consequently contains the actual associator (45) in the union of the two caps. The radius of its two-sided propagation is at most $10r^2$. [CapFactor](Onsiteability/CapFactor.lean) shows that an even operator in the union with that propagation preserves the full left matrix algebra. [HomogeneousEnds](Onsiteability/HomogeneousEnds.lean) separates it into two factors of equal parity. In the negative branch the flip of the regional parity forces a mode at **both** ends. Removing the bilinear of these two modes reduces to a parity-preserving matrix automorphism and an even remainder on the other end. No fermion-density assumption enters.

[EndpointDegree](Onsiteability/EndpointDegree.lean) reads the bit from conjugation of the *whole* operator by the left regional parity. [DegreeTransport](Onsiteability/DegreeTransport.lean) keeps this bit under the local conjugations in the full pentagon. Both endpoints of the total discrepancy are even by the previous support theorem. Therefore [IntervalChoice.third_cocycle](Onsiteability/ThirdCocycle.lean) extracts a unique three-cocycle with binary coefficients from `Factors`, disk agreement and boundary validity, for a central extension. This theorem does not assume the endpoints of the associator are even.

[IntervalDifference](Onsiteability/IntervalDifference.lean), [DegreeChange](Onsiteability/DegreeChange.lean) and [EvenDegree](Onsiteability/EvenDegree.lean) compare two potentially different circuit tables and different interval operators on the same chosen cut, disk lifts and geometric arc. The quotient $O'_{g,h}O_{g,h}^{-1}$ has a unique endpoint degree $\chi(g,h)$. The two three-cocycles obey
$$
b'(g,h,k)=b(g,h,k)\,\chi(g,h)\chi(gh,k)
\big(\chi(h,k)\chi(g,hk)\big)^{-1}.
$$
In particular, when both associators have even endpoint factors, $\chi$ is a binary two-cocycle. [Independent audit](../work/check/third-layer.log).

[补稿比较 (2)、(3)](../input/supplement/comparison.md#指标和端点次数)在同一盘提升下成立，边界电路表及区间代表允许不同。此处没有将两个不同的盘提升视为相同，完整比较还须另作盘提升传送。

## Third criterion · 消去第三层障碍

[third_iff_even](Onsiteability/ThirdCriterion.lean) gives an equivalence for the first three layers of the disk-level test. On the left, each long arc admits one actual factorization whose measured binary degree is a coboundary. On the right, each long arc admits one choice with even endpoint associators and the specified discrepancy supports. Both sides use the original disk agreement and boundary validity predicates. The equivalence quantifies a uniform bound before all disks.

[DegreeExtension](Onsiteability/DegreeExtension.lean) tracks the degree of the actual associator through retaining the original net and adjoining an honest onsite representation. [AttachmentDegree](Onsiteability/AttachmentDegree.lean) realizes any binary two-cochain on the new Majorana modes. [RealizeDegree](Onsiteability/RealizeDegree.lean) computes the changed binary degree. Closedness is unnecessary at this step. [UniformDegree](Onsiteability/UniformDegree.lean) constructs one enlarged disk for all the arcs and all two-cochains. If the input degree equals the coboundary of $\chi$, attaching $\chi$ squares that binary value to one. [EvenFromZero](Onsiteability/EvenFromZero.lean) then supplies actual even factors of the new associator, retaining the same interval while widening its allowed endpoint regions.

The witness in [Restriction.kill_third](Onsiteability/ThirdCriterion.lean) preserves the original inside sites, boundary circuits and operator defects. The new disk precedes the choice of arc and cochain. The original interval operator may change by the attached endpoint pair. This construction does not impose a terminal phase test. [Independent audit](../work/check/third-criterion-audit.log).

原盘和扩充盘均按完整宇称计算。第三层次数可用任意二上链改动，已为偶时保持偶性才要求该二上链闭合。第四层仍须在改动后的同一区间见证上计算。

## Common disk · 同盘不同边界代表的四相位

[IntervalChoice.common_disk_phase](Onsiteability/CommonDiskPhase.lean) compares **the two original four-operators**. The cut and disk lifts are fixed. The two tables of representative circuits, total interval operators, adjustments, split points, half circuits and endpoint decompositions may differ. Each side satisfies `BoundaryValid`, `Factors` and `EvenAssociators`. The proof takes a disk and arc large for any $R\ge\operatorname{regularBound}(B,r)$ where $r$ bounds the two sets of input data. Neither `EndpointSupport` nor phase exactness is an input.

With the relative bit $\chi$ read from $O'_{g,h}O_{g,h}^{-1}$, the theorem proves $\delta\chi=1$ and constructs a phase three-cochain $z$ satisfying
$$
\nu'(g,h,k,l)=(\delta z)(g,h,k,l)\,\nu(g,h,k,l)
(-1)^{\chi(g,h)\chi(k,l)+\omega(g,h)\chi(k,l)}.
$$
The Lean equality uses the scalar embedding into the unitary group. The relative bit is unique. The three-cochain need not be unique. [IntervalChoice.Valid.transfer](Onsiteability/PhaseTransfer.lean) specializes this to a supplied vanishing witness.

* [ShortDifference](Onsiteability/ShortDifference.lean) uses inverse light cones to narrow both factors of a degree-zero change to angular caps of width $r+8r^2$ on the original belt. [GaugePair](Onsiteability/GaugePair.lean) reconstructs the left and right parts of the transformed associator and compares them to the supplied parts.
* For an even left change $P$, the new left factor is (15) in [pentagon.md](../input/supplement/pentagon.md#换回真实共轭并比较端点) with unchanged disk conjugations. [GaugeTop](Onsiteability/GaugeTop.lean) and [GaugeBottom](Onsiteability/GaugeBottom.lean) compute the changes of the three-step and two-step products separately. Their source and target factors agree. [GaugeRatio](Onsiteability/GaugeRatio.lean) cancels these factors using scalarity. [GaugeHalves](Onsiteability/GaugeHalves.lean) checks (60) with the new witness's actual half circuit. [GaugeComparison](Onsiteability/GaugeComparison.lean) proves all requisite commutations and the even comparison.
* In the odd case, one enlarged disk and one honest reference representation serve both tables. [EvenAfterAttachment](Onsiteability/EvenAfterAttachment.lean) cancels the relative degree. [PhaseAfterAttachment](Onsiteability/PhaseAfterAttachment.lean) applies the even comparison to the resulting operators. The enlargement and the change of split are eliminated from the resulting phase equation.

[Independent audit](../work/check/common-disk.log). 同盘两组代表的精确相位比较已核验。此处比较的是任意总区间算子，仍要求切口及盘提升相同。若两套盘提升不同，须先证明传送及其截断相容性。

## Lift transport · 盘提升传送的辅助区间

[Passage.Reading.cutoff_four](Onsiteability/LiftFour.lean) takes the actual midpoint interval data, with even endpoint associators, and a table of even boundary circuits $B_g$. The cutoff $b_g$ extends ten buffers past either end of the arc, with the original net kept fixed. [Passage](Onsiteability/Passage.lean) takes the disk and arc large for $1000B_r$ with $B_r=100(r+1)^2$. [Reading](Onsiteability/PassageReading.lean) lists the disk and interval predicates from the statement. The midpoint division is available by the preceding redivision theorem.

The auxiliary disk lift and interval operator are
$$
D^b_g=b_gD_g,\qquad O^b_{g,h}=b_g[D_g](b_h)O_{g,h}b_{gh}^{-1}.
$$
[LiftPath](Onsiteability/LiftPath.lean) proves the transformed total associator and (12). [LiftPentagon](Onsiteability/LiftPentagon.lean) combines (10) for the third and fourth transformed objects. [PassageSplit](Onsiteability/PassageSplit.lean) splits each actual cutoff into two half circuits and each half into an endpoint part followed by an interior part. [PassageEdge](Onsiteability/PassageEdge.lean) removes the interior part using agreement on even inputs. [PassageLift](Onsiteability/PassageLift.lean) proves the two transported associator factors and the equality of the path ratios. [LiftHalves](Onsiteability/LiftHalves.lean) localizes the complementary half of $O^b$. The result for (57) uses the transformed left half, preserving the original four-operator exactly. [Audit](../work/check/cutoff-four.log).

这是[补稿式 (11)–(12)](../input/supplement/pentagon.md#传送盘提升)的截断传送。此处只计算辅助提升的酉表达式。其区间代表尚未作为题面中第二套实际电路的直接截断使用。

## Relative endpoint · 不同盘提升的端点比较

Fix two midpoint [readings](Onsiteability/PassageReading.lean) on the same cut. A [bridge](Onsiteability/PassageAgreement.lean) consists of actual belt circuits $B_g$ and exact identities $D'_g=B_gD_g$. The truncated circuits $b_g$ supply the auxiliary data above. For the second interval $O'$ form
$$
E_{g,h}=O'_{g,h}(O^b_{g,h})^{-1}.
$$
[PassageTarget](Onsiteability/PassageTarget.lean) compares total associators and (57) on the target. [PassageQuotient](Onsiteability/PassageQuotient.lean) checks the action of $E$ on interior operators including odd inputs, using equality of the full physical defects under change of lift. The [factorization](Onsiteability/PassageDegree.lean) gives homogeneous endpoint factors in the two regions at level 30. [Relative cocycle](Onsiteability/PassageClosed.lean) reads their unique degree $\chi$ and proves closedness by transporting the degree of each factor to level 31.

When $\chi=1$, [even_phase](Onsiteability/PassageEven.lean) gives $O'$'s four-operator as the original four-operator times a scalar coboundary. [PassageJoint](Onsiteability/PassageJoint.lean) verifies agreement at the joint for alternative half operators. [PassagePair](Onsiteability/PassagePair.lean) and [PassageRatio](Onsiteability/PassageRatio.lean) compare the endpoint factors and the two pentagon paths after including propagation. [Types and axioms](../work/check/even-lift.log).

两套盘的比较电路只用于构造辅助提升。第二套区间仍取实际的原始截断。相对端点的次数由实际算子唯一决定。这里的偶分支要求逐点平凡，尚未抵消奇分支。

## Common cut · 同一切口的带符号比较

[Admissible.common_cut_phase](Onsiteability/CommonCutPhase.lean) fixes the extension, a section, the admissible action and the original bound $r$. It gives one $N\ge r$ before all disks, restrictions and arcs. Take two restrictions on the **same cut** (same sites and device assignment), both agreeing on the disk core and having valid boundary tables. Choose a long arc and an actual factored interval with even associators on each side. The lifts, representative circuits, split points and endpoint adjustments can differ. There are a binary two-cocycle $\chi$ and a phase three-cochain $z$ such that
$$
\nu'_{g,h,k,l}=\operatorname{phase}((\delta z)_{g,h,k,l})\,
  \nu_{g,h,k,l}\,\operatorname{phase}(T_\omega(\chi)_{g,h,k,l}).
$$
The equality holds for the two supplied four-operators. There is no final coboundary assumption. The precise signs are in [correction](Onsiteability/OddPhase.lean), with their [Lean expansion](../work/check/common-cut.log).

1. [Common comparison](Onsiteability/CommonComparison.lean) supplies a common enlarged disk, keeping both computations, and exact circuits for the change of lifts.
2. [Circuit phase](Onsiteability/CircuitPhase.lean) moves both split points and creates spare slots inside a wider belt. For a fixed circuit table and scale, the degree of the relative quotient determines the cocycle uniquely. No uniqueness across circuit tables is asserted.
3. [Common collar](Onsiteability/PassageCollar.lean) preserves the actual angular cutoff and the transported operator using the same regular action on both lifts. [Cancellation](Onsiteability/PassageCancel.lean) compensates the **target** interval by a Majorana pair. Its degree times the old degree is one. [Passage phase](Onsiteability/PassagePhase.lean) applies the even calculation and uses $T_\omega(\chi)^2=1$.
4. [Transfer and criterion](Onsiteability/CommonCutCriterion.lean) give a corrected coboundary on every such second interval if the first is valid. `vanishing_iff_common_cut` keeps a single cut and requires an actual common system with even choices for all long arcs. Only on that cut does it quantify over every lift and interval with even associators. Its converse applies this universal test to the supplied system and constructs a compatible witness.

对应[补稿比较式 (1)–(7)](../input/supplement/comparison.md)。该证明把补偿放在第二套区间上，故最后用修正符号平方为一还原公式。盘扩充覆盖完整盘宇称，原缺陷保持。此结论尚未把两种不同的盘内格点集合或设备表变到共同切口，也未推出一般稳定现场化。

## Third comparison · 同切口任意提升的第三层比较

[Admissible.common_cut_degree](Onsiteability/CommonCutDegree.lean) allows arbitrary factored intervals on both sides. Neither side is required to have even associators. If $c,d$ are the actual degrees of the two complete associators, there exists a binary two-cochain $\chi$ with
$$
d(g,h,k)=c(g,h,k)\,\chi(g,h)\chi(gh,k)\bigl(\chi(h,k)\chi(g,hk)\bigr)^{-1}.
$$
All bounds are uniform in the disk, the two choices and the arc. [Transfer](Onsiteability/TransferDegree.lean) specializes to an even choice on the first side and computes the third degree on the other as an actual coboundary.

[Input](Onsiteability/PassageInput.lean) isolates the original predicates needed for the quotient calculation. At the old cut the homogeneous factors can occupy a full buffer. [Backing](Onsiteability/BackingDegree.lean) keeps their values and places them in the expanded physical end caps. [Edge parity](Onsiteability/PassageParity.lean) and [lifted degree](Onsiteability/PassageLiftDegree.lean) use ordinary commutation only with an even multiplier of disjoint support. [Third change](Onsiteability/PassageThird.lean) computes the bit using all four transported quotient factors. [Audit](../work/check/lift-degree.log).

对应[比较补稿式 (2)–(3)](../input/supplement/comparison.md#指标和端点次数)。两套提升各自可以有非平凡的第三层。此时相对二上链无须闭。固定比较电路及宽度时，`relative_degree` 给出相对商的唯一次数。`common_cut_degree` 只主张存在给出变化式的上链。

## Completion · 同切口逐弧数据的统一实现

[Admissible.complete_cut](Onsiteability/CompleteCut.lean) applies to a fixed cut with any table of boundary circuits realizing the target disk defects. Four larger bounds are chosen before the disk. Two [bands](Onsiteability/RegularBand.lean) of fresh regular devices with their sitewise reference actions are then fixed before any lift, table or arc. The target keeps its physical sites and every boundary gate. Its lift is the old lift multiplied by the two actual onsite products at the chosen section. Its defects are unchanged.

* [Retained choice](Onsiteability/RetainedChoice.lean) produces a direct interval representative for the target gates and retains a valid source.
* [Common even choice](Onsiteability/CommonEven.lean) uses the measured third coboundary and [the first adjustment](Onsiteability/BandAdjustment.lean) on the inner band. It supplies an actual even target interval and keeps a valid source on that same cut.
* The second comparison uses those enlarged lifts and the resulting even choice. The second band realizes the closed binary correction and the scalar coboundary. A valid target interval is produced at the midpoint. The two operations need separate space and need not use the same binary cochain.

[vanishing_iff_arcwise](Onsiteability/Arcwise.lean) proves that for an admissible family one may start with different lifts and boundary tables for different arcs, provided the cut is fixed and **each individual arc has a compatible witness**. The reverse direction chooses a target table from one long arc of length $4B_r$ and completes it for all long arcs with one uniform extension. [vanishing_iff_arc_correction](Onsiteability/ArcCorrection.lean) also allows a per-arc corrected phase test. All these statements use the disk-level full parity convention. [Types, operators and axioms](../work/check/complete-cut-audit.log).

同一切口上，先固定两圈逐点正则表示。对每个给定的合格目标表，第三层及四相位的调整都在这套扩充盘内实现。区间可以各有来源，但每条弧上仍须用同一组数据算出所有量。`vanishing_iff_arcwise` 的逆向由实际构造给出。完整判据 `Vanishing` 的量词顺序保持不变。不同盘切口的比较还需补齐缺失因子。

## Arbitrary cut · 不同切口的合成与测量

[Canonical completion](Cut.md#common-disk--不同盘切口的物理补齐) removes the common-cut restriction in the preceding comparison. [IndependentArc](Onsiteability/IndependentArc.lean) proves both directions of the following two reformulations. Each has one uniform bound before all disks and arcs.

* `vanishing_iff_independent_arc` allows the inside set, device table, lifts and representative circuits to be chosen after the arc. Each arc still needs one valid choice relative to its own actual data.
* `vanishing_iff_independent_correction` needs a representative table implementing those defects, actual interval factors, even associators and a corrected coboundary on those same factors. Both index and endpoint support are derived in the reconstruction.

[Vanishing.measurements](Onsiteability/UniversalMeasurement.lean) gives the converse diagnostic at any sufficiently large working bound, with a further uniform test size. For every supplied factored interval on every qualifying disk restriction, the third measurement is a coboundary. If that interval already has even associators, its fourth measurement admits the correction in comparison (7). The two conclusions quantify their cochains separately. [Audit](../work/check/disk-comparison-audit.log).

原题 `Vanishing` 一直要求先固定盘见证再选弧。逐弧形式是已证等价定理。逆向构造始终按同一张目标电路表截断。允许改变的是来源数据，未把不同表上单独成立的条件拼成一次通过的区间。
