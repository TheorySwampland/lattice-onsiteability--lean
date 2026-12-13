# 原文与证明对照 · Source map

[Atlas 96](../input/atlas/source/entry.md) fixes the question. The [manuscript snapshot](../input/manuscript/output/proof.md) is an argument to check. The [candidate](Statement.md) records the mathematical conventions used for the translation.

## Verified implication · 已证明的方向

| 原文位置 · Source | Lean declaration | 已核范围 · Scope |
| --- | --- | --- |
| [Atlas 96](../input/atlas/source/entry.md) | [sufficiency, atlas96, vanishing_iff_stablyOnsite](Onsiteability/AtlasResult.lean) | 任意有限商群，使用盘级完整宇称。Both directions use the original section and family. [Audit](../work/check/atlas-result-audit.log) |
| [Match (1)–(5)](../input/supplement/match.md) | [Setup.InstalledTail.grade_disks](Onsiteability/GradeResult.lean) | 物理盘和两帽的次数计算。The actual restriction tests the third class. |
| [Both descents](Matching.md) | [Face.matched_disks](Onsiteability/MatchedResult.lean) | 同盘同弧同界，原见证覆盖全部长弧。The erasure and density come from the same grid. [Audit](../work/check/matched-result-audit.log) |
| [Enlargement timing](Statement.md) | [After.sufficiency, Bare.sufficiency, Late.sufficiency_of_split](Onsiteability/TimingResult.lean) | 两种诚实晚扩充与原生版本均得充分性。The spectator projection requires a multiplicative chosen section. [Audit](../work/check/timing-result-audit.log) |
| [Match (6)–(7)](../input/supplement/match.md) | [DensityTail.scalar_disks](Onsiteability/ScalarResult.lean) | 次数修正后，实际标量密度给出原盘检验。The measured fourth class lies in the correction image. [Audit](../work/check/odd-order-result-audit.log) |
| Atlas 96, disk-level parity | [atlas96_odd_order](Onsiteability/OddOrderResult.lean) | 奇阶商群全部双向，允许非阿贝尔商群。The earlier cyclic theorem uses only the first test for sufficiency. This theorem uses the full witness. |
| Exact lattice action | [Admissible](Onsiteability/Periodic.lean), [Admissible.unique_action](Onsiteability/Plane.lean) | 精确周期规则决定唯一平面分次作用。The induced action includes odd operators. [Audit](../work/check/plane.log) |
| Allowed stabilization | [Reference, OnsiteAt, StablyOnsite](Onsiteability/Stable.lean) | 偶不变射线由左乘固定的极小投影刻画。The target equation is literal and uses one circuit for the whole group. |
| §5 (41), (45), (49), (57), (60) | [defect, gamma, nonabelian_identity, nu, delta](Onsiteability/Endpoint.lean), [nu_rephase_trivial_iff](Onsiteability/Rephasing.lean) | 已核全区间非交换恒等式与固定左半的重定相。The rephasing uses the same interval factorization. [Audit](../work/check/foundation.log) |
| One compatible vanishing condition | [Restriction, IntervalChoice, Vanishing](Onsiteability/Restriction.lean) | 一盘一组边界代表，后选区间。The index, associators, canonical discrepancy and scalar test refer to the same operators. [Definition audit](../work/check/statement.log) |
| [Necessity, restriction](../input/manuscript/work/necessity-route.md#restriction-of-a-circuit-conjugate) | [Blocking.dressed_rep](Onsiteability/BlockCut.lean), [vanishing_of_exact_disks](Onsiteability/ExactDisk.lean) | 整块截断给出真表示，真盘表示给出所有恒等见证。The latter step alone is conditional. |
| [Necessity, stabilization](../input/manuscript/work/necessity-route.md#stabilization-issue) | [cancel_onsite, OnsiteAt.exact_disk](Onsiteability/Necessity.lean) | 在盘核辅助代数上以相同的共轭消去真表示。Only finite collar factors remain in the disk calculus. |
| [Necessity, volume dependence](../input/manuscript/work/necessity-route.md#volume-dependence) | [Admissible.choose_volume, exact_disks_of_stablyOnsite, necessity](Onsiteability/Necessity.lean) | 每盘对全群和全盘核共用单个环面，绕开子列极限。This proves the entire reverse implication for the candidate. [Audit](../work/check/necessity.log) |

## Finite-volume correction · 有限体积相位

| 原文位置 · Source | Lean declaration | 已核范围 · Scope |
| --- | --- | --- |
| [Locality of truncation](../work/restriction.md) | [MatrixFactor.HasEntries.eliminate](Onsiteability/MatrixFactor.lean), [supported_iff](Onsiteability/Support.lean) | 显式扭转单费米模式并剥离不活动因子。A finite even unitary fixing the entire complement belongs to the specified local algebra. |
| [Scalar correction](../input/manuscript/work/finite-volume-route.md#scalar-correction) | [scalar_of_equal_ad](Onsiteability/ScalarLift.lean), [character_of_phase, correct_target](Onsiteability/Character.lean) | 全局域代数上的同一共轭只差标量，真表示的标量差是特征标。It is trivial on parity and is absorbed on one target block. |
| Same section | [OnsiteAdAt.to_exact, scalar_lift](Onsiteability/ScalarLift.lean) | 从已经给出的完整共轭作用恢复精确酉等式。This retains the partition, auxiliary representation, circuit and bounds. [Audit](../work/check/scalar.log) |

## General implication · 一般充分性

[The common grid](Grid.md) gives the actual vertex rule. The [two descents](Descent.md) first supply a binary lift and then the density after erasure. [The physical comparisons](Matching.md) show that the third class vanishes and the fourth lies in the correction image. [The final reduction](Onsiteability/LiftedReduction.lean) applies `DensityTail.single` to obtain the exact stable conjugator.

由原见证计算第三层后，在同一格网作次数修正，再用修正后的真实标量密度计算第四层。后文各段按证明推进次序列出局部引理的条件，阶段内的待证项由后续构造衔接。一般结果及其适用范围以上表和[版本说明](../work/restriction.md)为准。

## Local reference · 局部参照

* [Allowed ancillary representation](../input/manuscript/work/constructive-route.md#allowed-ancillary-representation) maps to [regularRep](Onsiteability/Regular.lean), [even_ray](Onsiteability/Ray.lean) and [has_regular_padding](Onsiteability/Reference.lean). A single bosonic quotient register suffices in the construction. The action on a given input label applies the true parity of the entire old region with the exponent from `multiplier`. The even reference is a rank-one projection fixed by left multiplication. 选择一粒费米模式即得分次正则版本，空区域给出普通玻色正则版本。
* [Relative absorption and the free-label step](../input/manuscript/work/local-sewing-route.md#explicit-edge-primitive) use [relative_covariance, primitive_covariance](Onsiteability/Transport.lean) and the exact [controlled multiplication rule](Onsiteability/Column.lean). These identities alone give no bound on the label support. `finite_positive_character` requires positivity and a multiplicative law. It supplies no index theorem.
* [Comparison lemma](../input/manuscript/work/constructive-route.md#comparison-lemma) maps to [defect_pad_disjoint, defect_change, interval_pad](Onsiteability/Padding.lean). Changing the effective parity requires an honest complementary action. For such a disjoint addition, the old defect and all operator expressions using the same interval data are unchanged. 尚缺几何拼接、重叠指标稳定性与一般区间传送。[Audit](../work/check/regular.log)

## Phase density · 固定相位密度

[Scalar descent](../input/manuscript/work/constructive-route.md#local-phase-module) uses [d₀–d₃, weakPrimitive_spec](Onsiteability/Cochain.lean), [exact₁–exact₃](Onsiteability/Density.lean), [descend](Onsiteability/Descent.lean) and [periodic_primitive](Onsiteability/ScalarDescent.lean). The formula takes the phase on the input label. A free quotient coordinate selects one point in each orbit. All selected functions depend on finitely many sites. The last group argument is summed to absorb the two weak terms after blocking by the group order. `Lifts` and `StrongZero` document the prescribed strong representative and its constant primitive. 这是给定同一强类消失证据后的周期标量结论，尚无从任意盘见证到此条件的证明。[Audit](../work/check/descent.log)

## Timing and sign · 扩充时点与符号

* [Late.Claim](Onsiteability/Late.lean) formalizes the reading that withholds additional fermions until the boundary circuit stage. The old disk lifts use the old grading. `Late.extra_mode_changes_defect` shows why changing the grading without changing those lifts can fail. [Wall.Corrects](Onsiteability/WallCoefficient.lean) checks the two coefficient claims in the [local wall draft](../input/patch/wall.md#原盘检验不通过). It does not prove a separation of the two existence predicates.
* [Majorana pair](Onsiteability/Majorana.lean) formalizes the shared-endpoint sign in [constructive-route](../input/manuscript/work/constructive-route.md). `pair_path` telescopes a chain in its stated order. `canonical_delta_pair` computes (60) with the same χ on the full interval and the left subinterval and with trivial disk action on these modes. The formula is conditional on that action. 非分裂的一般附加项及任意两套见证的比较不能从该符号单独推出。[Audit](../work/check/convention.log)

**与 paper-96 的 timing 约定。** 两者均先算物理盘缺陷，因而初始指标检验和分离草案所用的障碍一致。`882be50` 的 `Late.Vanishing` 后续仍用原盘酉共轭。paper-96 则在算完物理缺陷后将盘提升乘以新增因子上的现场真表示截面，改用总宇称。非分裂时，旧宇称可能不与混合新旧模式的偶区间门和左半区间门交换。若旧区间数据已作用在新模式上，不能引用 `interval_pad` 推出等价。[Detailed convention](Statement.md#two-post-defect-conventions) 后两层暂不作等价主张。

## Fixed periodic scalar theorem · 固定周期标量定理

The [circuit construction](FixedScalar.md) uses [diagonal locality](Onsiteability/Diagonal.lean), [window geometry](Onsiteability/Grid.lean), [tiling](Onsiteability/Tile.lean), [color scheduling](Onsiteability/Schedule.lean) and [single-coordinate readout](Onsiteability/Readout.lean). [fixed_scalar_sufficient](Onsiteability/FixedScalar.lean) reaches the exact `StablyOnsite` predicate. It needs the fixed representation of the phase density, the free coordinate and the particular strong-class certificate. No conjugator is included in `FixedScalar`. [Audit](../work/check/fixed-scalar.log)

### 版本对照 · Version dictionary

| bf6a0b10 纸面记号 | Lean | 对照范围 |
| --- | --- | --- |
| $\mathsf Z_{\rm col}$ | `Vanishing` | 盘级边带，整套检验使用完整宇称。Main candidate. |
| $\mathsf Z_{\rm late}$ | [After.Vanishing](Onsiteability/After.lean) | 原缺陷先定，再用真表示补齐有效盘分次。与 paper-96 的 timing 想法一致。No identification with the spectator predicate. |
| $\mathsf Z_{\rm sp}$ | `Late.Vanishing` | `Late` 名称沿用 882be50，实际为旁观约定。The old section acts trivially on the late fermion factors. |
| $\mathsf Z_{\rm bare}^{\rm circ}$ | [Bare.Vanishing](Onsiteability/Bare.lean) | 原生模式和盘内有界电路。The strengthened paper claim is separate. |

[新综合稿](../input/continuation/proof.md)中有限边、面、端点、匹配与 Majorana 修正的纸面论证已给出，尚未在本单元证明整条归约。旧稿缺项的记录描述 Lean 工程的待证事项，不能据此判定新纸面论证的正误。

## Spatial and group descent · 两次下降

The source is [descent.md](../input/continuation/descent.md) in the follow-up mathematics and the [original finite-volume note](../input/manuscript/work/finite-volume-route.md). The proof of spatial exactness uses column and row increments. Its finite sums are valid for the circle and for parity without any divisibility hypothesis.

| Source step | Lean conclusion | Scope |
| --- | --- | --- |
| Spatial facts 1 and 2 | [spatial_exact](Onsiteability/Spatial.lean), [flat_iff, sum_zero_iff](Onsiteability/Divergence.lean) | 证明两方向的空间正合性、周期和检测及常数处理。The reference letter is arbitrary. |
| Scalar (1) and (2) | [FullScalar.laws, FullScalar.extract](Onsiteability/FullScalar.lean) | 每个周期配置出现于非零扇区时，精确群律给出校正量、两步提升和常值四余循环。[Audit](../work/check/phase-law.log) |
| Independence | [Lifts.change](Onsiteability/Strong.lean), [strongTrivial_congr](Onsiteability/SpatialChange.lean) | 提升改变的显式边界，周期和相差常数时强类消失判据一致。[Audit](../work/check/spatial.log) |
| Degree (1) to (3) | [Degree.Laws.lifts](Onsiteability/Degree.lean), [Degree.primitive](Onsiteability/DegreePrimitive.lean) | 由次数群律和全环面总和为零取提升。若强三类消失则按群阶分块构造两个有限支撑的边原像。[Audit](../work/check/degree.log) |

## Cyclic quotient and overlap · 循环商群与重叠

* [Cyclic scalar step](../input/continuation/descent.md#不用端点比较的推论) maps to [primitive₄](Onsiteability/Cyclic.lean) and [cyclic_scalar_onsite](Onsiteability/CyclicScalar.lean). The latter covers every finite cyclic quotient after a full scalar model has been obtained. [Audit](../work/check/cyclic.log)
* [Finite-ring comparison](../input/continuation/cut.md#与有限圈重叠公式的核对) uses the [ordered full basis](Onsiteability/LocalBasis.lean), [normalized trace](Onsiteability/NormalizedTrace.lean), [indexOneAt_iff](Onsiteability/Overlap.lean) and [indexOneAt_padding](Onsiteability/IndexTensor.lean). This verifies the passage from the concrete predicate to the normalized overlap ratio and its invariance under identity factors. [Index audit](../work/check/index.log) and [tensor audit](../work/check/tensor.log). 将此比值与切口支撑代数公式比较仍待证明。

## Compatible extension · 同一见证的延拓

[Face (3)](../input/continuation/face.md) and [comparison, first step](../input/continuation/comparison.md) map to [DiskQCA.tensor](Onsiteability/DiskTensor.lean), [Collar.index](Onsiteability/Collar.lean) and [compatible_padding](Onsiteability/CompatiblePadding.lean). These extend one restriction on its existing cutoff, with the same boundary circuits and every original valid interval choice. [Audit](../work/check/collar.log). 新增寄存器与原网分离，固定盘、截断和界下的扩充须仍满足几何约束。每一点添加真表示，盘提升乘以该表示的截面，盘宇称覆盖新增费米因子。该结果未将不同截断或不同寄存器编码自动搬到同一网。

## Graded regular endpoint · 分次正则端点

[Comparison (4)–(6)](../input/continuation/comparison.md) uses a genuine graded representation of the extension, with its full grading at the central element. The same mode at the left end appears in both the entire interval and its first half. [Independent audit](../work/check/odd.log).

| Step | Lean result | Scope |
| --- | --- | --- |
| Rotation sign | [regular_twist](Onsiteability/MajoranaTwist.lean), [twist_lift](Onsiteability/SpinTwist.lean) | 在输出标签上用逆群元的乘子求旋转符号。The spin operator is diagonal on the actual label factor. The section law retains the kernel sign. |
| Slots on a finite set | [RegularNet.realize](Onsiteability/RegularNet.lean) | 每点一个复模式、一个商群标签和一个偶不变射线。All sites have the same disk action, with zero propagation. |
| (4) and (45) | [split](Onsiteability/Crossing.lean), [associator](Onsiteability/OddAssociator.lean) | 两个半区间确切相乘，整数进位归入右端。Left and right use the actual rotation signs. |
| (5) and (60) | [discrepancy, total](Onsiteability/OddDiscrepancy.lean) | 全区间差异为一，左半有一个交叉符号。The difference follows from anticommutation of the two bilinears. |
| (6) and (57) | [four](Onsiteability/OddPhase.lean), [correction_closed, correction_two](Onsiteability/OddCocycle.lean) | 算出两项杯积的四相位，并证明闭性和两次相乘为一。No splitting, vanishing of this class, or comparison of arbitrary disk lifts is assumed or concluded. |

## Path and product · 奇端点调整落到同一见证

[Comparison (4) through (6)](../input/continuation/comparison.md) is implemented inside the actual interval predicate by [OddEndpoint.regular_choice](Onsiteability/RegularChoice.lean). The disk, cutoff, and boundary circuits are fixed before quantifying over all arcs. Previously valid intervals remain valid. For each eligible additional choice there is a new interval with the same split and the specified test cochain. Its last test is equivalent to the old four-operator times the computed correction being the coboundary of that cochain. [Audit with assumptions and axiom sets](../work/check/regular-choice.log).

* [Route](Onsiteability/Route.lean) erases loops. [PairLayer](Onsiteability/PairLayer.lean) adjoints the two tail layers and compensates on the first edge. Both layers are disjoint matchings even for arbitrarily long routes. 路径长度不进入深度，符号在第一条边上精确补偿。
* [RegularCollar](Onsiteability/RegularCollar.lean) uses one free device per selected site, of dimension twice the quotient order. [SlotPath](Onsiteability/SlotPath.lean) requires two routes in precisely the thickened half intervals. The old schedules must leave room for two layers under the current bound. 原盘上已占用的槽不会被覆盖，结论未假设总能找到这些槽位或获得两层余量。
* [Attach](Onsiteability/Attach.lean) inserts both new Majoranas between the two old adjustments. Their even product can cross an odd old adjustment without a sign. [AttachedFactors](Onsiteability/AttachedFactors.lean) retains the original circuit cutoff. [IntervalTensor](Onsiteability/IntervalTensor.lean) and [AttachedLaw](Onsiteability/AttachedLaw.lean) prove the recomputed left and total discrepancy formulas, right endpoint support and the four-operator equation. 只要求原选择满足前三层。末层可非平凡，不把它预先写进新选择。

## Section and timing · 截面和时点

* [Atlas, one compatible sequence](../input/atlas/source/entry.md) and [supplement, order](../input/supplement/order.md) map to [After](Onsiteability/After.lean) and [Bare](Onsiteability/Bare.lean). 先在原盘上要求支撑和完整指标一，后在延拓盘上要求同一原缺陷的实际电路。仅在完整分次版区间共轭中加入现场真表示截面。[Timing audit](../work/check/timing.log).
* [Withhold](Onsiteability/Withhold.lean) strips the free fermion slots from the index calculation using exact support. [SplitSpectator](Onsiteability/SplitSpectator.lean) constructs an honest replacement when the specified section is itself a splitting. 任意截面时只提取初始指标和支撑。完整后续比较仅证于乘法截面，见[审计](../work/check/split-spectator.log)。
* [Trim](Onsiteability/Trim.lean) localizes the input-side quotient of two arbitrary lifts on one disk to the union of their collars. [SectionOffset](Onsiteability/SectionOffset.lean), [Relift](Onsiteability/Relift.lean), [SectionIndependence](Onsiteability/SectionIndependence.lean) and [AfterSection](Onsiteability/AfterSection.lean) implement the change of section on the same data. 商的局域性没有给出指标一或偶电路。换截面本身保留这两项测试及所有区间算子。See the [section audit](../work/check/section.log).

## Texture descent · 周期密度的强类

[Texture (1), (4), (6), (7)](../input/supplement/texture.md) uses the output label. The Lean density is evaluated at the input field $b$, so every output-label cochain of degree $n$ is evaluated at $(g_1\cdots g_n)b$. In particular, $t_g(b)=\chi(g,b_0)$ and $\tau_g(b)=\omega(g,b_0)$. The two edge fields in the first term of $\sigma_g$ are evaluated on $gb$. The terms $\omega(g,h)a_y$ and $\omega(g,h)a_x$ in the fluxes are evaluated on $b$.

* [BinaryRule](Onsiteability/BinaryRule.lean) proves (4) on local functions and implements the sign character. [TextureField](Onsiteability/TextureField.lean) proves (1) for any equivariant label map. 乘积只依赖两个有限支撑的并集。
* [TextureDensity](Onsiteability/TextureDensity.lean) specifies the density of (6). [TextureFlux](Onsiteability/TextureFlux.lean) proves the remaining binary descent equations. [TextureClass](Onsiteability/TextureClass.lean) gives the actual circle-valued lifts and identifies the strong cochain with `OddEndpoint.correction` pointwise. 不需要选择对数或把两项符号分别取商。
* [TextureCancel](Onsiteability/TextureCancel.lean) proves that adding this density makes a fixed scalar class trivial exactly when the given class agrees with the correction up to a constant three-cochain coboundary. [Audit](../work/check/texture.log). 这些等式验证密度本身的下降，尚需从有序边门实际得到 (6)。

## Corrected word · 固定标签的门序

[Texture (2)–(5)](../input/supplement/texture.md) is proved as a unitary identity in the same CAR representation. [SignWord](Onsiteability/SignWord.lean) and [SignProduct](Onsiteability/SignProduct.lean) prove the enumeration and product laws from the local multiplication relations. [EdgeSign](Onsiteability/EdgeSign.lean), [EdgeForm](Onsiteability/EdgeForm.lean) and [EdgeGate](Onsiteability/EdgeGate.lean) derive those relations from the prescribed orientations and the four possible shared Majorana locations. 每次碰撞按重数计算，翻转门序时保留标量。[EdgePotential](Onsiteability/EdgePotential.lean) proves the finite sum and polarization identities. [Plaquette](Onsiteability/Plaquette.lean) computes the sign of a single vertex explicitly, and [GradientWord](Onsiteability/GradientWord.lean) obtains (5) including its overall phase. 对任意有限交换群的两个非零、互异且不互为负的步长成立。See the [audit](../work/check/gradient.log).

## Actual circuit and image criterion · 实际共轭电路与像条件

* [Texture (6)](../input/supplement/texture.md) now follows from the local rotation law. [SectorRotation](Onsiteability/SectorRotation.lean) and [CurlRotation](Onsiteability/CurlRotation.lean) sum the signs on an input column. [PeriodicGrid](Onsiteability/PeriodicGrid.lean) and [GridField](Onsiteability/GridField.lean) relate residues to the physical seam and the input-label formula. 关系适用于整个扇区，不要求标签投影秩一。
* [Select](Onsiteability/Select.lean) proves locality of a controlled unitary from local even distinguishability. [CorrectionOrder](Onsiteability/CorrectionOrder.lean), [OrderedSchedule](Onsiteability/OrderedSchedule.lean) and [RowLocal](Onsiteability/RowLocal.lean) use the actual order of the disjoint layers for the corrections. [TextureCircuit](Onsiteability/TextureCircuit.lean) uses two orientations and one window color per orientation. The uniform depth and diameter bound is `2 * coloringBound (r + 2*d)` at physical cell side d, with `2*(r+2*d)+1` dividing the physical side of the torus. 这里用既有窗口调度，未主张原稿的数值上界 64。
* [TextureConjugation](Onsiteability/TextureConjugation.lean) proves (6) for the full extension. [TextureScalar](Onsiteability/TextureScalar.lean) adds the density to a given scalar input, [ScalarModes](Onsiteability/ScalarModes.lean) composes the two circuits, and [image_sufficient](Onsiteability/ImageOnsite.lean) gives the literal `StablyOnsite` conclusion. The currently stated scalar hypothesis includes individual graded Majoranas with the required input-label commutation law in the target. It supplies no conjugating circuit. 需要一个既定标量模型及两次提升，匹配修正只要求相差常值三上链的上边界。参见[实际类型与传递公理](../work/check/image.log)。

## Packing · 逐块寄存器编码

[Allowed stabilization](../input/atlas/source/entry.md#allowed-stabilization-and-conclusion) allows products of onsite auxiliaries. The formal format uses one local device at each anchor. [ReferenceTensor](Onsiteability/ReferenceTensor.lean) proves tensor closure of its phase-one reference condition using the trace pairing. [FullUnits](Onsiteability/FullUnits.lean) takes a common source column so the CAR signs cancel in matrix unit multiplication. [BosonSwap](Onsiteability/BosonSwap.lean) and [Recode](Onsiteability/Recode.lean) use these units to exchange equal-dimensional bosonic factors at each anchor. [RecodeAction](Onsiteability/RecodeAction.lean) and [RecodeLabel](Onsiteability/RecodeLabel.lean) transport the full tests.

[Pack.return_to_device](Onsiteability/PackWitness.lean) handles an additional register of boson dimension $d>1$ and $m$ new modes at each anchor. The larger device has dimension $2^m d$ times the original ancillary dimension. The swaps involve no physical register and all CAR addresses remain fixed. 此处用到额外标签的中间表示只为证明原题单设备条件。最终给出 `ScalarModesAt` 在题面 `Blocking` 上的实例。此证明尚未声称任意已选圆盘见证可以在同一半径界内重新打包。[Audit](../work/check/pack.log).

## Auxiliary supply · 自动补齐自由标签与费米模式

[Texture, onsite representation and control](../input/supplement/texture.md) and [criterion, step 3](../input/supplement/criterion.md) map to [joint_readout](Onsiteability/JointReadout.lean), [site_action](Onsiteability/RegularReadout.lean), [supply](Onsiteability/Supply.lean), [assign](Onsiteability/AssignMode.lean), [withLabel](Onsiteability/BlockReadout.lean), [with_modes and with_monomial](Onsiteability/JointColumn.lean), [combine](Onsiteability/Combine.lean), [equip](Onsiteability/Equip.lean), and [fixed_image_sufficient](Onsiteability/FixedImage.lean). 单独的模式假设已在固定标量模型内由允许的辅助真表示推出。See [theorem and scope](FixedScalar.md#image-sufficiency--标量阶段的像条件) and [audit](../work/check/fixed-image.log). [ImageChange](Onsiteability/ImageChange.lean) and [ImageSection](Onsiteability/ImageSection.lean) establish invariance of that test and the cyclic corollary. [Audit](../work/check/image-invariance.log).

## Phase ratio · 从矩阵元恢复密度

[Descent §1](../input/supplement/descent.md) and [criterion](../input/supplement/criterion.md), with the anchored coefficients of the [original diagonal route](../input/manuscript/work/diagonal-route.md), map to [Mobius](Onsiteability/Mobius.lean), [PatchOrder](Onsiteability/PatchOrder.lean), [LocalIncrement](Onsiteability/LocalIncrement.lean), [ReadRatio](Onsiteability/ReadRatio.lean) and [RatioModel](Onsiteability/RatioModel.lean). The new [FixedPoint](Onsiteability/FixedPoint.lean) corollary works for any finite quotient with an invariant letter. 适用范围及相位约定见[局域相位比](FixedScalar.md#local-ratio--从局域相位比到固定密度)。[分项审计](../work/check/ratio.log)与[最终类型和公理](../work/check/result.log)分列。

## Internal product · 单切口内部张量分解

The [supplement, equation (1)](../input/supplement/cut.md) maps to [Band.decompose](Onsiteability/SingleCut.lean). [Proof and scope](Cut.md) record the three actual support tests, exact extraction by intersection, minimality, graded multiplication, trace, dimension and mutual graded commutants. 这些是有限边正规形所需的局部代数结论。分次简单代数分类、统一电路以及沿圆盘的几何组织仍须另证。

## Segment · 两切口区间

[Cut equations (2)–(4)](../input/supplement/cut.md) map to [Segment.interval](Onsiteability/CutSegment.lean), [ratio_eq](Onsiteability/CutRatio.lean), [composite_factor](Onsiteability/CutComposition.lean) and [widen_ratio](Onsiteability/CutWiden.lean). 采用指标的平方。各条的几何前提见[专题](Cut.md#segment--两切口与指标平方)和[审计](../work/check/segment.log)。

## Overlap and commutant · 重叠与分次对易子

[Cut equations (5) and (6)](../input/supplement/cut.md) and the [original finite overlap](Onsiteability/Index.lean) meet in [Cut.index_one_iff](Onsiteability/CutOverlap.lean). The proof uses the inverse of the same unitary for both windows, preserving the direction of the definition. 双线性迹、奇部扭转、实际矩阵单位的逐项对照和几何适用范围详见[专题](Cut.md#finite-overlap--实际切口测试)及[审计](../work/check/cut-overlap-audit.log)。

## Matrix block · 单块与双块分类

[Cut after (1) and first normalization layer](../input/supplement/cut.md) map to [CornerSplit](Onsiteability/CornerSplit.lean), [CornerExchange](Onsiteability/CornerExchange.lean), [CornerDimension](Onsiteability/CornerDimension.lean), [CutClassification](Onsiteability/CutClassification.lean) and [IndexClass](Onsiteability/IndexClass.lean). 给出完整指标值域和指标一的两个星代数同构，尚未把同构直接视为偶酉。See [scope](Cut.md#block-type--分次矩阵块分类) and [audit](../work/check/classification.log).

## First normalization layer · 首层正规化

[Cut, index-one construction](../input/supplement/cut.md) maps to [Cut.index_one_gate](Onsiteability/CutAlign.lean). The Lean proof uses an ordinary alignment and two parity switches to implement an even gate after adding the two auxiliary regions. [Detailed proof](Cut.md#first-layer--指标一的单切口偶门) and [audit](../work/check/alignment.log) distinguish the ordinary intertwiner from the final physical gate. 单带结论同时使用并送对两个原支撑因子。

## Uniform circuit · 有限边正规形

[Cut from (10) to the four-layer construction](../input/supplement/cut.md) maps to [BlockSign](Onsiteability/BlockSign.lean), [PairCorrection](Onsiteability/PairCorrection.lean), [ParitySweep](Onsiteability/ParitySweep.lean), [ThreeLayers](Onsiteability/ThreeLayers.lean) and [FourLayers](Onsiteability/FourLayers.lean). [Between](Onsiteability/Between.lean) derives block preservation using the same layer at all boundaries. [Hypotheses and implementation](Cut.md#four-layers--有限开边和整圈) and [audit](../work/check/four-layers.log). 已构造四层偶电路。开边忽略首个缓冲块，整圈保留酉的整体相位。直径界和实际布局仍是几何条件。

## Collar circuit · 既有边带电路的指标

[Cut, finite circuit paragraph](../input/supplement/cut.md) and [BoundaryValid](Onsiteability/Restriction.lean) map to [belt_index](Onsiteability/BeltIndex.lean) and [the geometric derivation](Cut.md#actual-collar--题面圆盘与弧长). [Audit](../work/check/belt.log). 仅在同一酉、同一活动代数和同一电路见证下导出指标测试。

## Disk normalization · 盘级指标与电路的双向联系

[Finite cut lemma, circle case](../input/supplement/cut.md) maps to [CircleNet.normal_form](Onsiteability/CircleNormal.lean), [Cut.normal_form](Onsiteability/BeltNormal.lean) and [Restriction.assemble_boundary](Onsiteability/BoundaryAssembly.lean). The latter constructs one enlargement for every pair on the same disk. [Bounds and scope](Cut.md#boundary-assembly--传播有界盘上的实际正规形) and [audit](../work/check/boundary.log). `After.initial_iff_circuits` 在原始支撑和盘相容条件下证明首层指标测试与统一补位后精确四层电路的等价。该结果覆盖全宇称后扩充约定的首层，未断言其余层有解。

## Interval · 区间重分和内点相容

[Pentagon, buffers and (2)](../input/supplement/pentagon.md#缓冲和分解) and the original interval formulas (57), (59), (60) map to [factorization, interior action and cut independence](Interval.md) and [audit](../work/check/interval-geometry.log). Given the supplied factors of an interval, [IntervalChoice.Valid.move](Onsiteability/IntervalMargin.lean) passes to another cut or a larger common bound with the same interval and four-operator. `vanishing_iff_margins` 去除了预先留层及选定中点的附加要求。`Restriction.assemble_factors` 从盘级首层输入得到全部区间的四层分解，未保证其端点检验成立。

## Correction criterion · 奇端点判据

[Comparison (4)–(6)](../input/supplement/comparison.md#奇端点和式-60) maps to [actual paths, one shared extension and the equivalence](Interval.md#odd-endpoints--兼容于非分裂扩张的奇端点). [Final types](../work/check/correction-criterion-audit.log). 从完整计算的四元酉乘指定符号等于三上链余边界，构造原题的相容消失见证。主读法下不再需要额外假定补位通路或原电路深度留有余量。

## Endpoint scalar · 左右差异算子与实际标量

[Pentagon (2), (3), (9)](../input/supplement/pentagon.md) map to [two support estimates](Onsiteability/DeltaSupport.lean), [scalarity and uniqueness](Onsiteability/EndpointScalar.lean) and [removal of derived tests in both equivalent criteria](Onsiteability/ComputedCriterion.lean). [Support bounds](Interval.md#endpoint-support--自动端点支撑与标量性) and [audit](../work/check/endpoint-geometry.log). 原区间算子不动，左右差异估计分别用两次重分。未假设分解自动给出偶关联子，未假设标量自动平凡。

## Five labels · 四上闭链及同一区间的相位自由度

[Pentagon (3)–(10) and the nine paths](../input/supplement/pentagon.md#五个对象) correspond to [the path identities and their geometric realization](Interval.md#pentagon--五对象闭性). [Actual theorem](Onsiteability/FourCocycle.lean) and [audit](../work/check/pentagon.log). 唯一四相位满足 `d4 = 1`。固定同一总区间时，左右偶关联子的全部自由度由唯一三上链给出，式 (57) 随之乘以三上链的余边界，见 [PhaseAmbiguity](Onsiteability/PhaseAmbiguity.lean)。

## Third layer · 端点次数与相对二上链

[Comparison (2)–(3)](../input/supplement/comparison.md#指标和端点次数) on a common disk with possibly different boundary circuit tables maps to [the third cocycle](Onsiteability/ThirdCocycle.lean), [its comparison](Onsiteability/DegreeChange.lean) and [closed relative degrees](Onsiteability/EvenDegree.lean). [Proof and scope](Interval.md#third-obstruction--第三层奇偶度) and [audit](../work/check/third-layer.log). 未预设偶端点，先从题面构造齐次乘积分解，再由相应区域的宇称共轭读出唯一二元三上闭链。

## Third criterion · 二元三上链的消去

[Comparison (3)–(4)](../input/supplement/comparison.md) and the third-layer clause of the [problem](../input/atlas/source/entry.md) map to [the cochain construction](Interval.md#third-criterion--消去第三层障碍), [Restriction.kill_third and third_iff_even](Onsiteability/ThirdCriterion.lean). [Types and axioms](../work/check/third-criterion-audit.log). 对每条弧可换用不同的二上链，扩充盘及电路表对所有弧固定。此项等价只到第三层。

## Representative change · 同盘不同总区间算子

[Pentagon (13)–(16)](../input/supplement/pentagon.md#换回真实共轭并比较端点) with identical disk actions and [comparison (2)–(6)](../input/supplement/comparison.md) map to [even comparison](Onsiteability/GaugeComparison.lean), [common disk phase](Onsiteability/CommonDiskPhase.lean) and [transfer from a valid choice](Onsiteability/PhaseTransfer.lean). [Scope and proof map](Interval.md#common-disk--同盘不同边界代表的四相位), [audit](../work/check/common-disk.log). 两张代表表的相对二上链在原盘上读出，公式保留非分裂扩张的第二个符号。

## Lift comparison · 盘提升之商的指标与实现

[Face (3)–(4)](../input/supplement/face.md), on a fixed common cut, maps to [the localized conjugator and actual quotient circuits](Cut.md#relative-lifts--不同盘提升的商), [uniform enlargement](Onsiteability/CommonComparison.lean) and [audit](../work/check/lift-index.log). 两套盘酉可不同。真实周期电路提供共同物理截断，未要求任意给定盘提升本身有电路。

## Auxiliary lifts · 截断提升的四相位

[Pentagon (11)–(12)](../input/supplement/pentagon.md#传送盘提升) maps to the [physical division and lifted calculation](Interval.md#lift-transport--盘提升传送的辅助区间). [Independent types and axioms](../work/check/cutoff-four.log). 传送后的左半因子来自重新分段的实际截断，辅助盘共轭须与第二套真实盘另行核对。

## Relative endpoint · 式 (13)–(16) 的实际盘比较

[Pentagon (13)–(16)](../input/supplement/pentagon.md#换回真实共轭并比较端点) maps to the [physical comparison](Interval.md#relative-endpoint--不同盘提升的端点比较) and [audit](../work/check/even-lift.log). 两套盘及边界表可不同，需同一切口、给定商电路和中点分段。两个端点均偶的情形得四相位相差余边界，任意次数均得闭的相对二上链。

## Same cut · 不同盘提升的完整四相位比较

[Comparison (1)–(7)](../input/supplement/comparison.md) on a common cut maps to the [signed comparison and equivalence](Interval.md#common-cut--同一切口的带符号比较), [actual interval formula](Onsiteability/CircuitPhase.lean), [uniform theorem](Onsiteability/CommonCutPhase.lean) and [types and axioms](../work/check/common-cut.log). 保留相容的一套盘数据和所有长弧的偶端点选择后，原消失条件等价于在这个切口上对任意盘提升及其偶端点区间代表的修正读数检验。

## Third comparison · 第三层在更换盘提升下的变化

[Comparison (2)–(3)](../input/supplement/comparison.md#指标和端点次数) maps to the [homogeneous transport](Interval.md#third-comparison--同切口任意提升的第三层比较), [uniform comparison](Onsiteability/CommonCutDegree.lean) and [audit](../work/check/lift-degree.log). 只要一边有偶结合子，另一边的第三层就是余边界。比较本身允许两边都有奇因子。

## Completion · 从单弧比较到同一套盘见证

[Comparison (3)–(7)](../input/supplement/comparison.md) and the original requirement of [one compatible witness](Statement.md) map to the [two successive adjustments](Interval.md#completion--同切口逐弧数据的统一实现), [disk completion](Onsiteability/CompleteCut.lean), [arcwise criterion](Onsiteability/Arcwise.lean) and [audit](../work/check/complete-cut-audit.log). 明确构造两套共同的真表示和各自的乘积。逐弧相容数据在同一切口上可统一。该推论的证明依赖第三层和四相位两次实际比较。

## Common disk · 任意切口的测量及相容构造

[Face (3)](../input/supplement/face.md#共同边带) maps to [packing into one actual device](Cut.md#common-disk--不同盘切口的物理补齐). [Comparison (2)–(7)](../input/supplement/comparison.md) maps to [arbitrary-cut phase and degree comparison](Onsiteability/DiskComparison.lean), [completion](Onsiteability/CompleteDisk.lean), [two proved equivalences and the universal measurement test](Interval.md#arbitrary-cut--不同切口的合成与测量), and [audit](../work/check/disk-comparison-audit.log). 同一圆盘两种原始切口不必有相同格点和设备表。分次等价由实际玻色换码实现，含物理格点缺失情形。

## Physical table · 面补稿式 (4)、(6)

[Face (4), (6)](../input/supplement/face.md#原型的取得) map to the [disk table proof](Cut.md#physical-table--纯物理盘的有限指标表), [original-gate definitions](Onsiteability/PlainReference.lean) and [audit](../work/check/disk-table-audit.log). 式 (6) 采用正向支撑代数指标的平方。其与题面逆共轭重叠公式的关系已单独核验。当前单盘公式不依赖式 (5)。

## Square table · 面补稿式 (5)–(6)

[Face (5)–(6)](../input/supplement/face.md#原型的取得) maps to the [tangent-window proof](Cut.md#square-table--从一个真圆盘到所有足够大的方形), [uniform table](Onsiteability/SquareTable.lean) and [audit](../work/check/square-table-audit.log). 选择同切向、真实半开的偶数边长正方形，使用以其中心线为基准的实角度参数。有限指标表先于面边长给出，不要求盘限制的平移协变。

## Rim shift · 方形面的两种有向位移

[Face before (7)](../input/supplement/face.md#方形面) maps to the [rim index and signed implementation](Cut.md#rim-shift--真实玻色与-majorana-位移) and [audit](../work/check/rim-shift.log). 保留真实偶酉和一步双向传播。两种载体的正向指标平方为 $d^2$ 和 $2$。

## Shift table · 合规器件与整表

[Face before (7)](../input/supplement/face.md#方形面) maps to [one common device](Cut.md#shift-table--单个合规器件上的整表实现), [the stabilized table](Onsiteability/ShiftTable.lean) and its [audit](../work/check/shift-table-audit.log). 同一张表用一个复费米模式和一个固定维数的玻色器件，真表示与扩大后的参考表示都带偶不变射线。各 $S_g$ 只用作面提升的修正。

## Face operator · 面补稿式 (7)

[Face (7)](../input/supplement/face.md#方形面) maps to the [fixed square lift](Cut.md#face-lift--固定面的完整乘法缺陷), [quantified statement](Onsiteability/FaceTable.lean) and [expanded audit](../work/check/face-table-audit.log). 全费米群乘法缺陷是边带上的实际偶酉，指标一。内区相等测试涵盖辅助寄存器和奇算符。整格网的式 (8)–(10) 需继续构造。

## Translation · 面原型的平移

[Face (7) to (8)](../input/supplement/face.md#消去边的作用). [ModeExchange](Onsiteability/ModeExchange.lean) corrects both real rotations by the parity of their negative output. [SpinExchange](Onsiteability/SpinExchange.lean) exchanges the specified matrix units by conjugating the two tensor tables. [DeviceRelabel](Onsiteability/DeviceRelabel.lean) transports the actual generators and full parity. [TorusCovariance](Onsiteability/TorusCovariance.lean) proves exact invariance of the input under every cell translation on every valid compatible torus, including phases and periodic seams. [Audit](../work/check/torus-move.log).

平移的实现酉只作算符换坐标之用。实现可在有限个空闲地址上作用，所得算符的支撑须由实际器件生成元的映射另行确定。平移本身未列入稳定电路，也未将任意选出的辅助表示当成平移协变的输入。

## Tiling · 半开面格网

[Face after (7)](../input/supplement/face.md#消去边的作用) maps to the [tiled table](Grid.md#tiling--半开方形的同步搬运), [operator and quantifier statement](Onsiteability/TiledTable.lean) and [audit](../work/check/tiled-table-audit.log). 现已平移到整环面。每一块的面酉、现场作用、参考表示、乘法缺陷在同一坐标下搬运。

## Grid · 面补稿式 (8)–(10)

[Face (8)–(10)](../input/supplement/face.md#消去边的作用) maps to [the output residue](Grid.md#residue--标签下的格网余量), [uniform statement](Onsiteability/GridTable.lean) and [audit](../work/check/grid-table-audit.log). 同一面表给出真实格网支撑与两方向矩形中段上的两标签公式。受控的开边电路实现另待处理。

## Defect product · $K$ 的统一正规形

[Closed case of the finite-edge construction](../input/supplement/cut.md#指标一的偶门构造) gives the [four-layer grid circuit](Grid.md#four-layers--格网面缺陷的精确四层实现). Each face may take its own pair of group elements. [Audit](../work/check/grid-circuit-audit.log). 使用单一分次正则槽，门径界与面数和面大小无关。

## Ambient flow · 环境共轭

[Cut (7)–(8)](../input/supplement/cut.md#环境共轭和相向支撑的交换子) and the [grid error argument](../input/supplement/face.md#消去边的作用) map to the [doubled strip proof](Grid.md#ambient-conjugation--环境共轭与格网读数) and [audit](../work/check/ambient-flow-audit.log). 环境共轭与有限群特征消去已核，结论以传播放大及周期界为前提。

## Open edge · 开边正规形

[Face after (10)](../input/supplement/face.md#消去边的作用) and the [open parity-buffer construction](../input/supplement/cut.md#指标一的偶门构造) map to [one-edge coordinates and implementation](Grid.md#open-edge--真实开边上的四层偶电路), [the quantified table](Onsiteability/EdgeTable.lean) and [audit](../work/check/edge-table-audit.log). 已落实端部损失和门径界的先后顺序。仍待固定跨环面原型并完成控制和顶点拼接。

## Vertex support · 顶点支撑

[Face after (10) and before (11)](../input/supplement/face.md#消去边的作用) maps to the [simultaneous four layers, full enlarged parity, cancellation and vertex support](Grid.md#vertex-support--顶点支撑与精确群律). [VertexTable](Onsiteability/VertexTable.lean) and the [audit](../work/check/vertex-table-audit.log) retain the same gates, reference and exact twisted multiplication. 已证明固定标签下的并行实现，跨体积固定边原型及对量子寄存器的控制仍待处理。

## Graded factorization · 顶点分解

[Face (11)](../input/supplement/face.md#分次顶点分解) maps to [`Piece.factor`](Onsiteability/PieceProduct.lean), [`Face.VertexEquations.product`](Onsiteability/VertexFactor.lean) and the [audit](../work/check/vertex-factor-audit.log). 对任意给定顶点代数分割取得齐次酉，总次数为偶，复原总酉至唯一整体相位。

## Vertex law · 精确次数与投影乘法

[Face (12)](../input/supplement/face.md#分次顶点分解) maps to [the same factor choice in both equations](Grid.md#vertex-law--同组顶点因子的乘法律), [`Vanishing.graded_table`](Onsiteability/GradedTable.lean) and [audit](../work/check/graded-table-audit.log). 已有各有限环面的总次数约束与逐点一次上闭链条件，跨体积的周期局域性待证。

## Four labels · 顶点标签读取

[Face (11)–(12)](../input/supplement/face.md#分次顶点分解) maps to [`TileData.four_law`](Grid.md#four-labels--四个相邻面标签) and its [audit](../work/check/four-labels-audit.log). 已给出每个顶点具体读取的四个面，未假设环面间的统一性。

## Uniform edge · 开边固定原型

[Face after (10)](../input/supplement/face.md#消去边的作用) maps to [the common home list](Grid.md#uniform-edge--跨体积的开边原型), [`Admissible.uniform_edge` and `Vanishing.uniform_edge`](Onsiteability/UniformEdge.lean) and the [audit](../work/check/uniform-edge-audit.log). 同一套开边门表及端部处理对所有充分大的目标环面有效。比较酉只用于重命名寄存器。

## Uniform vertex · 同一组代表

[Face (11)–(12)](../input/supplement/face.md#分次顶点分解) maps to [the vertex translation argument](Grid.md#uniform-vertex--跨体积顶点原型), [`Vanishing.uniform_vertex`](Onsiteability/UniformVertex.lean) and [audit](../work/check/uniform-vertex-audit.log). 输入和参考共用逐点平移的新增表示。顶点酉表、次数和逐点乘子均跨体积统一。总乘积相位未作局域假设。

## Vertex descent · 顶点次数的实际来源

[Descent (1)–(3)](../input/supplement/descent.md#强类与分块) now uses the [degree of the actual translated operators](Descent.md), [`Vanishing.vertex_descent`](Onsiteability/VertexClass.lean) and [audit](../work/check/vertex-class-audit.log). 已得同一顶点表的周期总次数约束、空间提升、常值三上闭链及消失判据对提升选择的不变性。由强三类消失得到分块散度原像的步骤有条件，盘匹配待证。

## Block extraction · 分块与实际边门

[Match (1)–(2)](../input/supplement/match.md#次数的算符实现) maps to [the weak correction, physical grouping, Majorana word and even blocks](Descent.md#block-extraction--分块与实际边门), [`Vanishing.block_extraction`](Onsiteability/BlockExtraction.lean) and [audit](../work/check/block-extraction-audit.log). 固定标签的分解使用第一顶点已有的正则模式，保留门序符号与整体相位。尚未把它截到新圆盘。

## Conditional scalar step · 条件性的标量化

[Descent (4)](../input/supplement/descent.md#顶点次数与偶门) maps to [the block correction and scalar residue](Descent.md#conditional-scalar-step--条件性的标量化), [`Vanishing.parity_reduction`](Onsiteability/ParityReduction.lean) and [audit](../work/check/parity-reduction-audit.log). `ScalarStep` 的前提明确保留同一强三类消失。尚未从盘条件消去此前提。

## Explicit block · 显式末块门

[Descent (4) and the following vertex operation](../input/supplement/descent.md#顶点次数与偶门) map to the [fixed order, Majorana powers and label bounds](Descent.md#explicit-block--显式末块门) and [audit](../work/check/explicit-control-audit.log). 给出的局域末块门和边门修正共用半径 $a+d$ 的标签窗口。

## Coherent schedule · 四段控制合并

[Face controls](../input/supplement/face.md#消去边的作用) and [degree controls](../input/supplement/descent.md#顶点次数与偶门) map to the [joint schedule](Descent.md#coherent-schedule--同一条受控电路) and [audit](../work/check/control-assembly-audit.log). 同一条电路覆盖一套读出中的所有标签列。保留 `Reader`、`Erases` 及颜色周期的条件。

## Quantum reduction · 标签寄存器与实际共轭

[Quantum face controls](../input/supplement/face.md) and [vertex controls](../input/supplement/descent.md#顶点次数与偶门) map to [the register construction and exact column identity](Descent.md#quantum-reduction--量子标签与实际共轭), [`Vanishing.quantum_reduction`](Onsiteability/QuantumReduction.lean) and [audit](../work/check/quantum-reduction-audit.log). 每个周期向量均由非零投影支持。条件为同一强三类的原像，输出相位仍待下降。

## Device and potential · 单设备与相位原像

[Allowed stabilization and final scalar correction](../input/supplement/descent.md#标量的提升与消去) map to [the exact product and single-device return](Descent.md#returning-to-one-device--合并为题面设备), [`Potential.stable`](Onsiteability/ProgramTail.lean) and [audit](../work/check/program-tail-audit.log). 保留 `Erases` 和同一物理标量上给定的跨体积原像。结论为题面的精确稳定现场化。

## Scalar image · 第四层的像条件

[Criterion, step 3](../input/supplement/criterion.md#有限判据) maps to [the two readouts, signed circuit and final correction](Descent.md#scalar-image--第四层的像条件), [`DensityTail.single`](Onsiteability/ImageLift.lean) and [audit](../work/check/scalar-image-audit.log). 改选同一密度的提升和常数规范不改变像检验。仍以同一顶点表的次数消去、标量密度和四类像条件为前提。

## Coarse reset · 粗格点重置

[Local algebra fact and two descents](../input/supplement/descent.md) map to the [physical phase ratio and comparison](Descent.md#reset-comparison--单格点重置与原盘入口) and [audit](../work/check/reset-density-audit.log). [`InstalledTail.sufficient`](Onsiteability/ThreeTests.lean) 逐项列出剩余条件，奇阶循环商群的两项上同调检验见 [OddCyclic](Onsiteability/OddCyclic.lean)。

## Local product comparison · 局部双边乘积

[The diagonal operator argument](../input/supplement/descent.md#空间算子) and the ordered edge sign in [texture](../input/supplement/texture.md) map to [the retained physical gates](Descent.md#local-product-comparison--局部双边乘积) and [audit](../work/check/reset-window-audit.log). 这一步仅对满足局部配对和外部一致条件的各层成立。

## Four-layer variation · 四段控制的重置响应

[Locality of the residual phase](../input/supplement/descent.md#标量的提升与消去) maps to [the physical reset variation](Descent.md#four-layer-variation--四层实际控制的酉之商) and [audit](../work/check/control-variation-audit.log). 精确比较采用同一平移和固定局部门相位，并逐层保留费米符号。

## Odd cyclic quotient · 奇阶循环商群

[The original equivalence](../input/atlas/source/entry.md) on this subclass is [`atlas96_odd_cyclic`](Onsiteability/OddCyclicResult.lean). See the [proof map](Descent.md#odd-cyclic-quotient--奇阶循环商群的完整等价), [physical density](Onsiteability/ResetLocal.lean), [remaining tests](Onsiteability/TwoLifts.lean) and [audit](../work/check/odd-cyclic-audit.log). 覆盖所有满足主候选定义的奇阶循环商群输入。保留完整盘级宇称和稳定化时点，未换用晚扩充读法。

## Endpoint degree · 数字圆盘的左端次数

[Match (1)–(5)](../input/supplement/match.md#次数的算符实现) maps to [the two-point identity and grade on every column](Matching.md), [conditional comparison](Onsiteability/MeasuredGrade.lean) and [audit](../work/check/measured-grade-audit.log). 尚须在足够大的物理圆盘上构造具备这些逐列性质的实际酉。

## Oriented scalar arc · 有向标量弧

[Match (6)–(7)](../input/supplement/match.md#标量的圆盘计算) and the original (45), (57), (60) map to [the oriented scalar computation](Matching.md#oriented-scalar-arc--标量层与有向长弧), [the conditional two-step implication](Onsiteability/ColumnReduction.lean) and its [audit](../work/check/measured-scalar-audit.log). 左端取负号。两种检验分别使用原见证的次数比较和四相位比较。给定逐列实现才能据此结束一般充分性。

## Transport to the working basis · 原盘和扩大盘

[Transport of the witness](../input/supplement/comparison.md#运送原见证) maps to [removal of the deep genuine factors and transport of all measured operators](Matching.md#transport-to-the-working-basis--原盘与扩大盘之间的运送), [the remaining hypotheses](Onsiteability/LiftedTest.lean) and the [audit](../work/check/lifted-reduction-audit.log). 盘提升仍含有所有保留寄存器，缺陷使用完整宇称。

## Calculated disk · 扩大盘缩回题面

[Geometry and propagation](../input/supplement/match.md#几何和传播) and [transport](../input/supplement/comparison.md#运送原见证) use [the circuit and core comparison](Matching.md#calculated-disk--从环面电路截到物理圆盘) and its [audit](../work/check/calculated-disk-audit.log). 该处从给定工作盘回到满足题面检验的盘，工作盘的构造仍须补齐。

## Three sectors · 两半与补弧

[Match (4)–(5)](../input/supplement/match.md#长弧的左端) and the half-interval in (60) use [the explicit cutoff comparison](Matching.md#three-sectors--同一代表的两半区间) and [audit](../work/check/sector-reading-audit.log). 从补弧和两半电路出发，证明所需端点调整存在，同时保留同一左半酉。

## Scalar disk operator · 标量盘酉

[Match (6)–(7)](../input/supplement/match.md#标量的圆盘计算) continues in [LabelDefect](Onsiteability/LabelDefect.lean), [ScalarDisk](Onsiteability/ScalarDisk.lean) and [ScalarSectors](Onsiteability/ScalarSectors.lean). A genuine section lift shifting the selected labels, multiplied on the left by the output-coordinate diagonal, gives the full oriented rim operator. The omitted western sector precedes the two eastern quadrants. The three modules compiled individually. Their standalone type and axiom report is pending. 这里已算出这套算符的精确乘积。有限支撑的实际门排程、内区和原格点读数尚须落实。
