# 上游核对

## 查重范围

2026-12-12 UTC。读过本机 research-task 的 `task/research-swarm/lean/review/solved-blocked.md`、`review/statement.md`、`review/upstream.md` 与 `screen/upstream.md`。初查时缺少的 `screen/core.md` 已于 02:56 补读，该轮覆盖 #102、#62、#61，未专门核对 #96。检索公开索引、题名、arXiv 号、模块名及专业文献，未定位到已覆盖锁定 #96 的完整 Lean 解答或相同全部约定的外部数学解答。查重范围有限，不能据此判定首创。下列版本均由 `git ls-remote` 对照默认分支 HEAD。

| 项目 | 提交 | 核对范围 |
| --- | --- | --- |
| [OpenAI math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68) | 231fff3d | 本机目录、证明清单与题名，OInfinity 的 Jordan–Wigner 文件未提供本题四层限制 |
| [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | 6bb031d7 | 对照已有六项目筛查，未见本题 |
| [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra) | 6fbdced1 | 附带 PaperLib，详见下节。公开主库、分仓路径和本机题录中未命中目标 |
| [TNLean](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/QCA/SupportAlgebra/GNVWGroupHomomorphism.lean) | 4be0153a | `SpinChain.gnvwIndexHom` 处理普通自旋链，正有理数值，缺 Majorana 输运。Lean 4.37.0-rc2，Apache-2.0 |
| [lattice-system](https://github.com/phasetr/lattice-system/blob/01bcb49d49db92c225cfa74b74d409dd0a9c4edc/LatticeSystem/Fermion/JordanWigner/FockSpaceRepresentationCore.lean) | 01bcb49d | 有限 Fock 表示，未见所需整套盘和区间演算 |
| [LocalAlgebrasLean](https://github.com/etjoa002/LocalAlgebrasLean/blob/0d2e3282ff0d9a438f3d7d744ad04495f9dc0b8b/LocalAlgebrasLean/Qudit/QuasiLocal.lean) | 0d2e3282 | 普通 qudit 局域网，缺奇扇区 |
| [Atlas](https://github.com/chimingchang/theoretical-physics-research-atlas/tree/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5) | a722fedb | 跟进检索，题面仍以指定的 [Comparator 快照](../input/atlas/source/entry.md) 为准 |

[Chavda–Kobayashi §8](https://arxiv.org/html/2608.12455v3#S8) 将二维判据列为猜想。该文第 3 节和[自旋链结果](https://doi.org/10.1103/bscj-r5tg)处理一维。[有理指标反例](https://doi.org/10.1103/zrs1-j2xd)解释为何必须包含有理层。[二维费米 QCA 工作](https://arxiv.org/abs/2609.09317)处理 QCA 分解问题，未给出本题要求的整族表示共轭。

## 复用

[PaperLib 副本](../output/PaperLib/Analysis/CStarAlgebra/)取自上述固定提交，原版 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。三个模块的外部导入限于 Mathlib。[许可](../output/PaperLib/LICENSE)为 Apache-2.0，[校验和](../output/PaperLib/SHA256)相对于 output。首两份来自 Owner 提供的本机公开源码索引，第三份从固定提交直接下载。重点核对有限区块映射、区域代数、规范作用与偶元对外部的交换定理。后者必须允许外部算符为奇。条件期望不会给出酉截断，故暂不引入。PaperLib 的 QuasiLocalSpin 还依赖 TauCeti，作用于普通自旋系统。

## 移植核验

单线程直接调用 Lean 时，默认 `maxSynthPendingDepth = 1` 在原始 Fock 文件三处、区块两处和 CAR 文件多处报错。当前在前两份文件做过少量显式化并加入玻色寄存器接口。原包 [lakefile.toml](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/lakefile.toml) 设为 3，复核小例后本单元也采用 3。[原始 CARAlgebra](../draft/upstream/CARAlgebra.lean) 暂存于草稿，失败覆盖类型类超时与改写，不能把先前的另一端试编扩大到这个文件。完整局域网使用已移植的 Fock、registerAmplify 和 Mathlib 的星子代数闭包。

费米指标改用 [Fidkowski–Po–Potter–Vishwanath](https://arxiv.org/pdf/1703.07360#page=6) 式 (26)、(28) 与附录 A 的有限环重叠表达式，按 [Shirley–Zhang–Ji–Levin 补充材料](../input/manuscript/input/arxiv-2507.21267v1/source/supplement.tex) 的双侧约定比较。该定义直接测试完整费米指标是否为一，避免依赖普通自旋链中只有正有理数值的定理。另一种支撑代数定义见 [Kwan–Long–Haah 式 (5.62)](https://arxiv.org/html/2609.09317v1#S5.SS5)，本工程不把两种表示的等价性当作已证引理。

## 后续模块

* 群扩张使用 Mathlib [GroupExtension.Basic](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/GroupTheory/GroupExtension/Basic.lean) 的集合截面和核中乘子。`Prod.disjoint_iff`、`Finset.disjoint_sup_left`、`List.Perm.prod_eq'`、`List.prod_inv_reverse` 支撑不交门与相位敏感重排。平面延拓使用 [NonUnitalStarAlgHom.isometry](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/CStarAlgebra/Hom.lean)。
* Mathlib [conjStarAlgEquiv_ext_iff](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L928) 从整个 Hilbert 空间的有界算符代数上的相等推出标量差。本题只测试有限区域的实际寄存器，带旁观因子的环境代数更大，需要局域中心或相对交换子引理。
* PaperLib [FiberMatrixUnits](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OperatorAlgebraClassification/FiberMatrixUnits.lean) 给出有限维星子代数的矩阵单位分解，导入 GroupVonNeumann。本题已有单模式及玻色矩阵单位，还需要剥离分次因子时的宇称扭转。[InfiniteLocallyMatrix](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/CliffordAlgebra/InfiniteLocallyMatrix.lean) 处理代数 Clifford 张量并依赖 TauCeti，未直接用于算符范数闭包。
* [群上同调五项正合列](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/GroupTheory/GroupCohomology/FiveTerm.lean) 使用 TauCeti 的换群理论；Mathlib 的 [Shapiro](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.lean) 可处理余诱导模的上同调。两者均未直接给出原稿所需的有限支撑标签函数空间、空间散度及二维分块公式。
* 04:05 复查专业项和公开索引，未检到费米分次 GNVW 局部完备性的目标 Lean 声明。[Kawagoe–Shirley](https://arxiv.org/abs/2507.07430) 研究二维限制异常，所涉偶算符比较仍需匹配式 (60) 和本题的分次选择。

## 辅助表示与周期标量

04:16–04:33 UTC。查阅本机公开源码索引、专业项目、`screen/lattice.md`、`review/onsite-update.md` 和在线声明。未见包含本题混合局域因子的分次正则伴侣或四层比较的可直接引用声明。复核 [Kwan–Long–Haah v2 §5.5](https://arxiv.org/html/2609.09317v2#S5.SS5)，命题 5.69 与 5.75 涉及整条直线，不能单独推出有限边分支点之前的统一偶电路。第 6 节的非一致空间不满足本题稳定化约束。

* Mathlib [leftRegular](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RepresentationTheory/Basic.lean) 用群环，PaperLib [SignedPermutation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SignedPermutation/Basic.lean) 用有符号置换。这里需要具体 CAR 宇称和原玻色因子的矩阵单位。用 Mathlib `Equiv.mulLeft`、`Equiv.sum_comp` 与本单元 `MatrixFactor` 直接给出受控算符，避免引入转换和基底公理。原空间真表示的公式不同于原稿通过平衡维数构造的实现，结论适用于所有有限区域。
* [Mathlib Shapiro 定理](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.html) 计算余诱导模上同调。为落实有限支撑和分块前的同一组数据，本单元用原点的自由坐标给出一至三阶显式原像。采用已锁定 Mathlib 的 [AddMonoid.End](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Group/Hom/End.lean) 环、[geom_sum_mul](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Ring/GeomSum.lean) 和有限求和。这里没有调用任意高阶群上同调或完全分解定理。

## 扩充时点与调度

04:33–04:44。补核 [atlas-96 本机推导](../input/patch/wall.md) 与 [Mathlib 的平方根无理性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/Real/Irrational.lean#L139)，实际使用 `irrational_sqrt_two.ne_rat`。源稿的门模拟未作为定理引用。核对 TNLean 的投影和支撑代数文件，其链几何不具备当前二维有中心代表的环面调度接口。分色和跨周期接缝的证明使用 `Int.emod_add_mul_ediv`、`Finset.sum_fiberwise_of_maps_to`、`Finset.sum_map_toList` 与本单元的 `Supported.localEven`。

## 空间正合与低阶上同调

04:47–05:08 UTC。补查 GDM 文件索引、OpenAI 清单、对应 Mathlib 和公开检索。PaperLib 的 Subshift 文件处理符号动力系统，Spectral/KoszulComplex 处理谱论。[Livšic 形式化](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/main/README.md) 的相关结果是沿单个动力系统的周期轨及 Hölder 原像。当前需要任意交换群系数、精确有限支撑和二维空间散度，故用 Mathlib `Finset.sum_range_sub`、`Finset.sum_range_sub'`、`Int.induction_on` 直接构造。此处未复制外部工程文件。纸面补充材料 [bf6a0b10](../input/continuation/proof.md) 的术语与早期复核记录不同，详见[对照](../output/Mapping.md)。

## 循环群与有限迹

05:06–05:28 UTC。Mathlib 的 [FiniteCyclic](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic.lean) 提供以范数映射计算偶数次群上同调的范畴同构。这里使用具体非齐次上链，直接调用 `IsCyclic.exists_monoid_generator`、`pow_inj_mod`、`pow_mod_orderOf`、`Complex.norm_eq_one_iff`、`Complex.exp_natCast_mul` 和 `CStarRing.norm_coe_unitary` 构造原像。没有引入额外范畴依赖。

有限矩阵基沿用本单元已移植 PaperLib 的 `fermionicCreation_conj_repr_apply` 和 `registerAmplify_apply`。与原版 PaperLib [FermionicFock](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/FermionicFock.lean) 一致，前者在占据数基中给出产生算符每一行的系数。后续证明使用 Mathlib `Module.Basis.mk` 和 `basisOfLinearIndependentOfCardEqFinrank'`。没有假定旁观表示不可约。原始双重求和、[FPPV](https://arxiv.org/pdf/1703.07360#page=6) 的归一化比值及本机 [cut.md](../input/continuation/cut.md) 的切口支撑代数分开记录。

## 分次正则端点

05:34–05:43 UTC。重查三家索引与公开结果。对照 TNLean 的 [KitaevOpenMajorana](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/Examples/KitaevChain/KitaevOpenMajorana.lean)，其 Majorana 反交换、哈密顿量及边模采用自旋链有限矩阵和 Jordan–Wigner 串，源码导入 QICLean。此处混合 Fock 表示已经有适用的 CAR 关系，并且需在同一表示上反复使用盘宇称与玻色标签。继续复用已移植 PaperLib、Mathlib 的群扩张和 `Commute`，未引入 QICLean 或改用另一套矩阵表示。未检得可以代替完整式 (57)、(60) 的公开 Lean 声明。

## 半区间调度

05:42–05:54 UTC。检查 [Mathlib 的 Relation.ReflTransGen](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Logic/Relation.lean#L513) 与链、路径 API。采用其 `head_induction_on`，在题面门直径关系上消去回路。TNLean 的开链 Majorana 并不直接给出本题要求的厚化半区间门表、标量和实际截断。使用本单元的 `adjLayer_value`、`ValidLayer.adj` 推出两层精确门表，未增加外部依赖。

## 截面和时点

05:54–06:04 UTC。对照本机 paper-96 的 timing 及 [1144556c](../input/supplement/order.md)、Mathlib [GroupExtension](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/GroupTheory/GroupExtension/Defs.lean) 与 GDM 的 GroupExtension 清单。重新按 fermionic QCA、GNVW、Majorana、central extension 查询公开 Lean 项目，未见本题截面改变时保持实际区间证书的定理。沿用 Mathlib 的截面与精确列。这里需要的是任意归一化截面之差，不能假设每个截面都是 Splitting。

## Majorana 周期标量

06:04–06:12 UTC。对照公开清单及固定提交的源码。PaperLib [PauliString](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/InformationTheory/Quantum/PauliString.lean) 处理多量子位 Pauli 字和辛内积。[2022 开放论文分仓](https://github.com/google-deepmind/formal-papers-2022/blob/a21e82040a1aeee5094971a08c6eac4fb58fe3d4/arxiv/2204.03601/Papers/arxiv_2204_03601/PauliAndMajorana.lean) 的 `IsMajoranaFamily` 及[2025 分仓](https://github.com/google-deepmind/formal-papers-2025/blob/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2501.16415/Papers/arxiv_2501_16415/MajoranaMapping.lean) 的 XX 链在有限自旋矩阵上工作。已有移植的 PaperLib Fock 表示更直接地提供本题算符。未见现成的二维有向边符号表和空间下降。继续用 Mathlib 的 ZMod、Additive、有限和、ring 与本工程已有的非齐次上链。未新增第三方源码。

## 设备中的寄存器交换

06:35–06:46 UTC。核对 TNLean [ShiftSwapMatrices](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/Examples/Shift/ShiftSwapMatrices.lean) 和 [SwapAncillaCompatibility](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/Examples/Shift/SwapAncillaCompatibility.lean)。其显式矩阵处理给定的移位例，依赖 QICLean，未给出这里整张 CAR/玻色网上投影、载体和奇元的同步搬运。按 Mathlib 的 `Fintype.equivOfCardEq` 和已有 PaperLib 基算符构造。这里没有以维数相等代替对称性证明。

## 局域相位比

06:59–07:09 UTC。在已有三家索引中检出 Google DeepMind [SubsetInclusion](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Order/MobiusInversion/SubsetInclusion.lean#L57-L219)，保留[原始 589 行](../draft/upstream/SubsetInclusion.lean)与[来源说明](../output/PaperLib/README.md)。第一节的所有证明逐字沿用，调整头部与导入，在锁定环境只编译这一节。已用 `diff` 比较移植件第 14 行到尾与上游 57–219 行，无差异。该结果适用任意交换环上的模。取整数作用于加法交换群可直接处理扭元和圆群，无需在相位上作除法。实例化、混合差分、局域最大点和物理矩阵元的[审计](check/ratio.log)均通过。

## 支撑代数

07:09–07:27 UTC。再次用 `git ls-remote` 比较 TNLean 和 GDM Formal Papers，HEAD 仍为本机记录的 `4be0153a` 和 `6fbdced1`。直接查阅 [SupportAlgebraFactors](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/QCA/SupportAlgebra/SupportAlgebraFactors.lean) 的通常中心与矩阵块结论，导入 QICLean，处理普通自旋链。费米带的奇生成元需要分次对易子。查 [FiberMatrixUnits](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OperatorAlgebraClassification/FiberMatrixUnits.lean) 及 [Inclusion/ConditionalExpectation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/Inclusion/ConditionalExpectation.lean)，前者依赖 GroupVonNeumann，后者导入 TauCeti、NormalTraceTomita 和 PimsnerPopa。此步只需有限维投影的迹配对泛性质。未引入上述重依赖。

实际沿用已移植的混合 Fock 表示，调用锁定 Mathlib 的 [Subspace.dual_finrank_eq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L542)、[Submodule.mulMap](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/TensorProduct/Submodule.lean#L47)、[TensorProduct.equivFinsuppOfBasisLeft](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L161) 及维数公式。上游的向量空间映射允许非交换环境。此处独立核实其分次乘法、单射及像。

## 两切口

07:28–07:34 UTC。接用 [Mathlib 的平坦模张量积单射](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Flat/Basic.lean#L478)与 `Submodule.mulMap_comp_map_inclusion`，由已核的整个内部乘积导出子乘积的维数。在复合步骤对照 TNLean 的普通 GNVW 群同态，当前证明直接在同一环境的三个有限区间上使用正反传播，没有导入其普通链假设。

## 有限迹平均

07:34–07:45 UTC。针对补稿 (5)–(6) 查 Mathlib 的 trace、Lie trace form，以及 GDM 的 partial trace、commutant 和 TNLean 的 QuasiLocalCommutant 题录。未见可直接用于此双分次乘积的迹比结果。采用前述 PaperLib 混合表示和 Mathlib 的 `Module.finBasis`、`Basis.coord`、`basisOfLinearIndependentOfCardEqFinrank'`，在物理局域代数上取归一化迹对偶。平均、分次扭转及两次求迹都以可展开的有限和实现。对应 [FPPV 的有限重叠公式](https://arxiv.org/pdf/1703.07360#page=6)，在本题所用逆共轭约定下核验。

## 有限维 C* 代数分类

07:46–07:54 UTC。新增实际复用 Google DeepMind [FiniteDimensional](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean) 的四段以及其锁定依赖 TauCeti [Projection](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection.lean) 的两个谱投影证明。与依赖 GroupVonNeumann 的 FiberMatrixUnits 路线逐项比较后，选用此最小依赖链。原命题适用于任意有限维复 C* 代数，单块结论要求简单环。对当前对象从有限维闭合和局域中心性质导出所需条件。截取了中心角简单性定理，分次置换另证。[输入、哈希、两项 Apache 许可和移植方式](../output/PaperLib/README.md#finite-matrix-decomposition)及[公理](check/classification.log)已落盘。

## 单切口的偶实现

07:54–08:11 UTC。核对 Mathlib 的复矩阵及 C* 自同构相关声明和 GDM 的 [ApproxUnitaryEquiv](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OperatorAlgebraClassification/Kirchberg/ApproxUnitaryEquiv.lean) 题录，未检得此有限分次带的精确偶门。继续使用已移植的极小中心角与单矩阵块定理、工程中源于 PaperLib 的局域矩阵单位、Mathlib 的星代数等价与特征指数取根。未引入近似共轭公理或把代数同构视为已给定的物理门。

## 块路径和偶门调度

08:12–08:22 UTC。接用已核 PaperLib 分块结果和 Mathlib 的 `List.IsChain`、`List.Pairwise`、`Finset.sup_union`。本单元早先的 `Route.pair_layers` 以相邻边反序取伴随；这里用同样的排层方式处理任意翻转模式，每步保留块上的宇称符号。TNLean 的普通自旋链路径未涉及奇块实现子的分次符号。

## 弧长传播

08:23–08:31 UTC。查锁定 Mathlib 的 [Complex.norm_sub_sq_eq_norm_sub_norm_sq_add](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L92)、[Real.mul_abs_le_abs_sin](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean#L95)、`Real.sin_sub_int_mul_pi` 和 `existsUnique_sub_zsmul_mem_Ioc`，均直接使用。带内传播和截断用自身必要性证明中的 `circuit_lightCone`，同时比较前后两套有限窗口。

## 圆环分块与内侧补位

08:32–08:49 UTC。直接使用锁定 Mathlib 的 `Real.abs_sin_le_abs`、`Complex.norm_mul_exp_arg_mul_I`、`Complex.exp_eq_exp_iff_exists_int`、整数取整和自然数取整，以及 Lean 的 `List.range` 递推。复用本单元借助 GDM 有限星代数分类得到的切口偶门、四层合成、正则现场表示和现场直积。已有文献索引中的直链或单个自旋系统未提供对真实格点圆盘、原盘奇算符与非分裂扩张兼容的 Lean 组装定理。对照本机补稿 1144556c，限定在整圈。

## 区间支撑与重分

08:50–09:04 UTC。查公开源码索引中涉及 light cone、fermionic circuit、quantum cellular automaton 的条目。已有 VOA 时空光锥同此处的电路层支撑无关。直接用锁定 Lean [List.filter_append_perm](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/Init/Data/List/Perm.lean#L240) 与本单元 `ValidLayer.value_perm` 拆层；复用必要性中的 `LightCone`、切口支撑代数中的 `LocalEven.inf` 及真实圆周弧带引理。按 1144556c 补稿 pentagon.md 检查式 (2)，在老带以外保留盘共轭传播，确保没有丢掉进出边带的算符。

## 路径与闭上链

09:05–09:10 UTC。按公开源码索引核对 [GDM 2020 GridWalk](https://github.com/google-deepmind/formal-papers-2020/blob/fd59c33d2d81bbcb52241791c1cda550048191c8/arxiv/2007.08123/Papers/arxiv_2007_08123/GridWalk.lean)，其对象是网格极值点查询，引入 Cslib 亦不解决弧长取整和带内小门。公开检索未定位能直接代入本题奇端点公式的 Lean 实现。直接使用 [Mathlib Relation.ReflTransGen](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Logic/Relation.lean#L490) 的 `single`、`head` 和此前的 `Route.of_walk`、`Disk.Large.anchor`、`Cut.interior_small`。按补稿 comparison.md 接入既有 `OddEndpoint.regular_choice`。

## 两端支撑与标量

09:10–09:18 UTC。复用此前锁定实现中的 `DiskQCA.both`、`Spreads.patch`、`SeparatedProduct.mul`、`LocalEven.inf` 与 `scalar_unitary_of_empty`，结合原题非交换恒等式 `nu_total`。直接使用 Mathlib 的复范数、整数提升和有限集格。参照补稿 pentagon.md (2)、(9)，本轮未新增外部依赖。

## 五对象的代数与几何

09:20–09:32 UTC。重新排查所给源码索引中的 pentagon、associahedron。直接查阅 [GDM 2024 Pentagon](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2402.16682/Papers/arxiv_2402_16682/Pentagon.lean) 的 6j 符号恒等式、[GDM 2026 QuantumPentagon](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.29190/Papers/arxiv_2606_29190/QuantumPentagon.lean) 的量子二重对数及 [TNLean MixedPentagon](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/MPDO/MPOAction/MixedPentagon.lean) 关于完全拉链融合的矩阵恒等式。三者对象及前提均不提供本题的算子路径、截断差和端点局域性，未移植。用锁定 Mathlib 的群消去、有限集和实数不等式，加本单元已核验的 `nu_rephase`、`LocalEven.inf`、`Spreads.patch`、左右因子的二侧传播。源论证在补稿 pentagon.md，九路径按其十四种括号编号逐面核验。

## 齐次端点与第三层

09:33–09:45 UTC。使用已锁定 GDM 有限维简单星代数与本单元矩阵单位实现、`Cut.Normalizes.inner_even` 和 `Cut.Normalizes.sign`，并复用原四层电路中 Majorana 奇偶校正。端点对可含两个奇酉，已有的纯偶张量网络结果不能直接提供这一分解。依照补稿 comparison.md (2)–(3) 使用实际端帽的局部宇称和完整盘奇偶代数。无新增第三方依赖。

## 恢复与消去第三层

09:50–09:56 UTC。复核 `research-atlas-cache@1144556c`、题源与原稿版本，检查手稿仓 `sidecar/fermionic-onsiteability@290c6583` 及复核的 Final assessment。公共索引中的 [GDM TwistedCocycle](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Algebra/Loop/TwistedCocycle.lean) 以加法交换底群和 loop 扩张为对象，本题允许非交换商群，并需在具体盘酉和区间电路上实现修正。故沿用本单元 `OddEndpoint.attached_factors`、`gamma_pad`、`degree_change`、`slot_path` 和 `automatic_support`，无新依赖。

## 同盘四相位

09:56–10:10 UTC。核对 [TNLean 的融合张量规范自由度](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/blueprint/src/chapter/ch29_mpu_cocycles_fusion_gauge.tex)，其标量三上闭链及融合张量基变换没有实现本题的四元酉与奇端点修正。按 pentagon.md (13)–(16) 的相同盘提升特例，直接复用前一阶段的五边形路径、光锥分解、局域代数交集及奇端点调节。实际新源码推导两条路径共同的首尾因子，无新增第三方依赖。

## 盘提升之商

10:11–10:21 UTC。复用本单元 `Cut.Segment.composite_ratio`、`CircleNet.Range.constant`、`finite_positive_character`、`Admissible.patch` 及 `cutoff_on_disk`。锁定 Mathlib 的 `orderOf_pos`、`pow_orderOf_eq_one` 和 `pow_left_strictMonoOn₀` 经正实特征标引理使用。按补稿 face.md (4) 比较同一实际切口。对该应用可直接局部化原周期电路，未另引入文献中双份系统的环境分次交换构造。

## 辅助提升

10:23–10:35 UTC。复用本工程的 `Pentagon.Base.fourth`、`shift_third`、`edge_interior`、`CircleNet.Step.split`、`IntervalChoice.interior_action`。上游索引中 4-cocycle 与 crossed-module 相关条目未见物理截断传送的直接实现。实际公式按补稿 pentagon.md (11)–(12)，没有新增外部包。

## 真实盘和端点

10:35–10:53 UTC。沿用已查过的补稿 comparison.md (1)–(7)、pentagon.md (11)–(16) 和同一物理端点问题的上游检索。实际用到 `Cut.patch_factor`、`EndDegree.pair_transport`、`OddEndpoint.adjust`、`RegularNet.action`、`Admissible.common_comparison` 及本单元的五边形恒等式。无新增第三方源码。专项审计展开了相对商及带扩张符号的修正函数。

## 盘内设备的补齐与换码

11:12–11:30 UTC。查本地 GDM、OpenAI、TNLean 源码路径索引中的局域块、MatrixUnit、Swap、Reindex 和 QCA。网上命中 [TNLean #5790](https://github.com/LionSR/TNLean/issues/5790) 的有限自旋链代数与直系嵌入议题，未将议题描述当成可直接调用的分次盘定理。原先移植的 GDM CAR 与有限块基础继续经本工程的满矩阵单位使用。实际复用 `Chart.swap`、`exchange_all`、`Pack.modes`、`Pack.disjoint_add`、`BosonChange` 和 `has_regular_padding`。单设备格式只许一个玻色因子，故把旧标签、余因子、群标签三者一次换入同维新标签。依赖锁中 [Mathlib 的阶乘整除和正性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Nat/Factorial/Basic.lean)直接引用。未新引入外部源码或改变许可。

## 指标表的方向约定

11:31–11:45 UTC。针对分次 QCA 指标、Majorana 位移及 GNVW 支撑因子查重，见 [TNLean #7122](https://github.com/LionSR/TNLean/issues/7122)。该项的相邻块支撑代数工作不足以直接调用为本题有限混合分次圈的定量重叠公式。实际复用本工程 `Cut.overlap_index_sq`、`overlapIndex_padding`、`CircleNet.Range.product`、`Band.shape`、`placed_perm` 与 `finite_positive_character`。同一有向量用有理数平方表示。无新增第三方源码。

## 切窗

11:48–11:59 UTC。实际调用 [锁定版三角函数估计](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean) 的 `Real.abs_sub_sin_le`，结合 `Complex.arg` 及原工程 `arc_diameter`、`angular_near`、`ValidCircuit.patch`。未发现能直接套用到整数格点半开扇区判定和这个混合分次门表的现成上游定理，无新增外部包。

## 有向位移

12:00–12:12 UTC。沿用 05:34 的 TNLean 开链 Majorana 比较和 11:31 的 QCA 查重。本题要求完整混合代数、保留符号、实际闭合方格周界和确定的有向指标，原有自旋链表示不能直接提供这些结论。实际使用 [Mathlib 的 `Equiv.Perm.swap_induction_on`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/GroupTheory/Perm/Sign.lean)、本单元 `exchange_boson`、`Cut.turn_odd`、`majorana_anticomm`、`CircleNet.Range.flow_act`，没有新增第三方依赖。

## 单器件位移表

12:16–12:21 UTC。沿用上文 GDM 的 CAR、有限矩阵块和 TNLean QCA 查重。直接复用本工程 `exchange_all`、`BosonChange.reference`、`CircleNet.Range.subnet`、`flow_act` 及 [Mathlib 的整除引理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean#L231) `Finset.dvd_prod_of_mem`。没有新移植源码或变更依赖。

## 面提升

12:22–12:31 UTC。按已查的分次 QCA 和群扩张工作，直接复用本单元 `defect_pad_disjoint`、`defect_change`、`kernelRep`、`CircleNet.Range.five`、`circuit_lightCone`、`Cut.AgreesOn.sup`、`onsiteProduct_exact` 和 `Admissible.truncated_stable`。面酉取自题设输入表，无新增依赖或外部移植。

## 平移

12:32–12:40 UTC。复查本机公开索引与 [TNLean 的平移议题](https://github.com/LionSR/TNLean/issues/6477)、[有限链周期实现](https://github.com/LionSR/TNLean/issues/7013)。这些接口面向自旋链，没有找到直接搬运此处混合分次环面中有序 CAR 门表并保留全部标量的定理。实际沿用本工程 `Majorana.rotation`、`Table.conjugator`、`Table.tensor`、`Cut.AgreesOn` 和 [Mathlib 的列表无重性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/List/Nodup.lean#L195)。无新增依赖。

## 半开覆盖和切口搬运

12:40–12:51 UTC。沿用上述环面平移查重，实际引入的格点计数为 [Mathlib 的 `Int.card_Ico`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Int/Interval.lean)和 [`Finset.card_biUnion`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1011)。应用本工程 `grid_injective`、`wrap_smaller`、`Cut.image_dimension` 和 `circuit_lightCone`。没有新增外部包。

## 格网余量

12:52–13:04 UTC。沿用平移、QCA 和群扩张筛查。复用 `LocalEven.trim`、`assemble_finset`、`onsite_pair`、`multiplier_spec`、`residue_mul` 和 `residue_parity`。`KernelLaw` 来自 `Face.full_kernel`，不能从表的两个特殊值推出。数值约定和标签次序按 face.md，未移植其他源码。

## 方形圈的四层实现

13:08–13:15 UTC。沿用角度窗口、分次 QCA 及实际环面调度的查重。新增几何直接复用 `polar_lift`、`angular_near`、`arc_diameter` 和 [Mathlib 的 `abs_max_sub_max_le_max`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Order/Group/MinMax.lean)，并调用 `CircleNet.normal_form` 与 `RegularNet.single`。无新依赖。

## 环境共轭

13:16–13:24 UTC。沿用分次 QCA 查重和 [Kwan–Long–Haah](https://arxiv.org/abs/2609.09317) 的双份系统背景。具体局部化依补稿 cut.md，并用 `Relabel.per_slot` 直接实现复制，复用 `CircleNet.Range.flow_act`、`Range.same_flow`、`Finite.of_equiv` 和 `finite_positive_character`。无需为比较算子安排门调度。无新增外部源码。

## 开边

13:25–13:34 UTC。沿用有限边与双份系统查重，没有找到可直接用于混合分次的开边有限链正规形。实际调用 `Cut.four_open`、`CircleNet.Range.segment`、`Near` 和 Mathlib 的 [`Nat.floor_le`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Order/Floor/Semiring.lean)。两个端点合为一个圆周坐标，只在不经过该点的弧窗上安排物理门。无新依赖。

## 顶点支撑

13:37–13:47 UTC。沿用上文 CAR、分次 QCA 与有限电路查重，复用本工程 `Parallel.circuit`、`Parallel.on_one`、`onsite_pair`、`output_mul`、`LocalEven.trim` 和 `Cut.local_relative`，通过 [Mathlib 的有限自映射定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Fintype/Card.lean) 取得各方向逆邻接。新增槽表示与全宇称仍由本单元 `RegularNet` 构造。无新依赖。

## 分次顶点因子

13:48–13:54 UTC。按本机索引读取锁定源码。OpenAI 的 [FermionTensor](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionTensor.lean) 处理整系数通道分解，[FermionProduct](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionProduct.lean) 提取给定能量下的场模系数。GDM 的 [MatrixGrading](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/RingTheory/GradedAlgebra/MatrixGrading.lean) 构造矩阵及张量积的诱导分次。以上接口未提供当前混合局域代数上逐顶点的共轭、奇分量修正与相位选择结论。实际复用的是已固定的 PaperLib Fock 基础和本工程 `EndDegree`、`Cut.Normalizes.split_homogeneous`、`Cut.local_pair`、`scalar_unitary_of_empty`。无新移植。

## 跨体积电路

14:03–14:16 UTC。沿用前述平移查重和本机 TNLean 源码索引。该项目的 `QCA/State/BlockingStateTransport.lean` 题域为分块的态，当前需逐门搬移和完整物理、载体、新槽三种分次生成元上的等式。实际依赖本单元 `close_of_near_box`、`Reindexes.aggregate`、`per_slot`、`Transports.covariant`、`PlaneValue.unique`、`Admissible.patch`，没有移入新包。

## 分块和边门

14:32–14:46 UTC。沿用上述群上同调与 KitaevOpenMajorana 查重。实际分块调用 Mathlib [`finProdFinEquiv`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Logic/Equiv/Fin/Basic.lean#L330) 和 [`Equiv.prodProdProdComm`](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Logic/Equiv/Prod.lean)，空间提升和符号分别复用本单元 `Degree.average_spec`、`Texture.period_shift`、`Texture.unit_rotates`、`SignWord.step_op` 与 `EndDegree`。无依赖变动。

## 读出与单设备

15:10–15:31 UTC。继续使用本机已查分次代数和量子电路项目的适用性结论。实际需要本工程的指定生成元、完整宇称、偶不变参考射线和逐列等式。直接调用 `Pack.regular_projection`、`joint_readout`、`Majorana.exchange`、`exchange_boson`、`Reference.tensor`、`local_product_action`、`Readout.circuit`、`scalar_lift`，以及锁定 Mathlib 的 `List.Perm.prod_eq'`。仅增加这些接口之间的证明。未导入新依赖。

## 数字圆盘的格点边界

16:20 UTC。检索 Lean 的离散 Stokes、格点面边和分次 onsiteability 结果。[LeanStokes](https://github.com/d0d1/lean-stokes-theorem/blob/main/README.md) 的主对象是光滑奇异立方体与微分形式，文档列明 Lean 4.29.1 和 Mathlib v4.29.1，仓库标识 [GPL-3.0](https://github.com/d0d1/lean-stokes-theorem/blob/main/LICENSE)。没有采用该源码。这里需要任意加法群上保留边和单列掩码的差、物理列投影和同一关联子的端帽次数。复用本单元 `Density.Degree.BlockLift`、`Resolution.ext_right`、`Vanishing.measurements` 以及 Mathlib 有限和。此次定向检索没有发现可替代这一整段的现成声明。
