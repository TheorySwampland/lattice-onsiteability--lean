# 接续状态

本端 lean-96。时间用 UTC，工作量只统计本单元。整题仍未在 Lean 中证明。下述记录与共享 Comparator 的状态分离。

## 初始化

2026-12-12 02:51 起。新建单元，原仓初始提交 `ae43d41`，无待提交改动。根据本仓 Lean 初始化流程和中文模板写入入口。已比对原题、原稿、文献和[上游](upstream.md)。锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`。准备按依赖顺序检验三个 PaperLib 文件，共 3,608 行外部源码。

## 基础核验

2026-12-12 03:22。12 个本地 Lean 模块共 1,318 行，另有 AuditFoundation.lean。已顺序生成 olean。两份上游源码原计 2,162 行，移植差异在 [port.patch](../output/PaperLib/port.patch)。[核验记录](check/foundation.log)中 24 个声明只使用标准三公理的子集。已证混合局域网中的 CAR 和偶门外部平凡性、无绕回单门相容、非分裂扩张的截面恒等式、全区间非交换恒等式及固定左因子的重定相公式。已定义周期精确规则、稳定化、有限环双侧重叠。单门相容尚需推广到整条光锥。未完成盘见证和等价证明。

03:50 起由协调端的 ising.lock 全机串行化，只作必要短核验，暂停整套重放。实际命令前加 `/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1`，不在脚本内重复加锁。从 output 中运行 `../draft/serial Onsiteability/<模块>`，按导入顺序传文件，复用 `.lake/package-overrides.json`。该锁只用于本次共用主机。

## 完整题面候选

2026-12-12 03:26。[中英文题意复核](../output/Statement.md)和[实际输出](check/statement.log)列出全部等价、两向子目标、最关键定义与公理。新增 Disk、Restriction、Definition 共 314 行，累计 1,632 行本地 Lean，不含审计和外来文件。正式入口编译通过。候选使用有限体积上最终精确相等来测试局域作用，没有把连续延拓另作前提。待核对几何、盘级矩阵扩充、完整指标的基底归一化及与原文的关系。尚无等价证明。原 Comparator 在锁定版本没有 #96 的 Challenge、目标或核验配置，未运行整题 Comparator。

## 真盘表示条件引理

03:31。[ExactDisk](../output/Onsiteability/ExactDisk.lean) 的 `vanishing_of_exact_disks` 从同一族局域真表示出发，对任意规范截面构造空边界电路、空区间电路、恒等端点和常值三上链，逐条满足完整见证。它依赖 `HasExactDisks`，没有从 `StablyOnsite` 消去该前提。[实际类型与公理](check/exact-disk.log)保留三项定理和完整条件。原稿对应 necessity-route 的首节。

## 平面作用

03:47。已编译 7 个光锥、平移、宇称和完备化模块，新增 908 行。加上 ExactDisk 的 101 行，当前累计 2,641 行本地已编译主源码，不含审计和移植。由 `Admissible` 直接推出 `Admissible.unique_action`，无附加假设。证明先在固定盒中按层重排不交偶门，得到无标量误差的整个截断酉相等，再用光锥证明对盒上所有算符的作用最终相等，最后取等距共轭的稠密延拓。[实际类型与公理](check/plane.log)列出五个关键定理。由此，题面使用的 `PlaneValue` 在实际局域输入上指向唯一作用。没有用无限体积极限代替环面的严格群律。

## 整块截断

03:50。Adjoint、Product、DiskCone、BlockCut 已按模块通过，[后两项日志](check/block-cut.log)。用每个块的物理直径和 W 的传播界，把盘的截断定在整块并集上，不要求任意相邻的环面共用 W。已证 `Blocking.dressed_rep` 在所给网的截断内形成真表示，且中心元恰是所保留区域的宇称。它尚未除掉辅助因子。

同一时段重读 [Shirley 等人的正文](../input/manuscript/input/arxiv-2507.21267v1/source/main.tex) 第 134、151、170 行。盘限制按严格 QCA 和内外作用定义，允许边界 QCA 改变。d62b5d0 的盘级 FDQC 要求比这更强，正单独修订。原输入规则和区间所用缺陷电路仍须实际为 FDQC。后续以最新题面及其独立导入核验为准。

## 必要性成立于本题面候选

04:10–04:14。[修正记录](restriction.md)和[编译日志](check/restriction.log)对应现行的有限偶 QCA 盘限制。03:31 的条件引理日志保留了早期较强的电路条件，现行题面以 [04:14 的输出](check/statement.log)为准。Propagation、Necessity 和题面改动净增 560 行，累计通过 3,648 行本地 Lean 主源码，不含独立审计与移植。

[必要性](../output/Onsiteability/Necessity.lean)已由 Lean 编译并独立导入，见[完整类型和传递公理](check/necessity.log)。`necessity : Necessity` 直接由 `Admissible e F`、`StablyOnsite e F` 推出 `Vanishing s F`。对每个盘先取一个够大的相容环面，再截取整块，精确消去内部辅助表示，保留边带普通矩阵因子。所得真表示的截面给出一整套恒等缺陷。该证明不要求 W 周期性、不要求非零物理费米模式，也不要求扩张分裂。九个核查声明的传递公理均为 Lean 标准三项。只运行本次增量，未整套重放。

## 充分性待证

本机审查要求单列原稿中仍缺论证的环节。先读 [local-sewing-route](../input/manuscript/work/local-sewing-route.md) 41、47、64、83、85 行，以及 [constructive-route](../input/manuscript/work/constructive-route.md) 569–585 行。不能从圆盘的传播有界限制直接取得方格上支撑适配的电路。有限边的指标正规形需要先于面尺度的统一界。两套限制若用不同的盘或矩阵扩充，扩到共同区域时还须保持有效宇称。标量在有限周期体积上的修正、局部标签恒等式及任一符号计算都不能替代这些步骤。尚无 `Sufficiency` 或 `Atlas96` 的证明。

## 支撑与精确相位

04:18–04:22。MatrixFactor、Support、Character、ScalarLift 新增 566 行，已编译主源码累计 4,214 行。[独立核验](check/scalar.log)中 7 个声明仅依赖标准三公理。已证 `supported_iff`，所用操作支撑等价于指定有限局域代数中的偶酉。已证 `scalar_lift`，在给定整套共轭作用后恢复每个相容有限体积的精确酉等式。该定理保留原辅助表示和电路，允许在一个目标块吸收特征标。它与从固定周期标量密度的强类消失构造电路是两个不同结论。后者待证。见[双语映射](../output/Mapping.md)。已阅读本机 research-discussion 的 `zoo/lean/review/onsite-update.md`。

## 分次辅助表示与补齐

04:26–04:39。Transport、Column、Regular、Ray、Reference、Padding 共 771 行已编译。核验 13 个声明的[完整类型与传递公理](check/regular.log)，均只需标准三项。对任意原区域，只增加一个维数为商群阶的玻色寄存器，用截面乘子控制该区域的全宇称并移动寄存器标签，已构造偶真表示与极小偶不变投影。包含空区域、含一个原模式的分次正则作用及更多模式。补入与旧酉分离的真表示时，`defect_pad_disjoint` 保留原缺陷，`interval_pad` 同时保留式 (45)、左与总式 (60) 和式 (57)。这是算符层的结论。未由此证明扩充下的指标相等或有限边电路正规形。另已刷新[真盘条件引理的类型](check/exact-disk.log)，现为盘 QCA 版本。

## 固定周期标量下降

04:35–04:39。Cochain、Density、Descent、ScalarDescent 共 569 行，已编译主源码累计 5,554 行。[核验](check/descent.log)中 7 个声明仅依赖标准三公理。对有一个自由坐标的字母表，在加法交换群上证明 `Density.periodic_primitive`。前提是固定的密度、其两步 `Lifts` 与同一次提升的 `StrongZero`。原像是一个有限支撑规则，按商群阶固定分块后，其作用前后之差对每一个相容环面给出原密度之和。尚需实际电路实现。此处未证明任意密度都有提升、强类的选择无关性或其与题面消失见证的关系。

## 扩充时点

04:39–04:44。补读并保留 [atlas-96 的复核快照](../input/patch/ATTEMPT.md)，分开[两种盘谓词](../output/Statement.md#when-the-collar-is-enlarged--扩充时点)。Late、WallCoefficient、Majorana 新增 254 行。主源码累计通过 5,808 行，另有在建的实际标量电路。已核 `Late.Claim` 的陈述、直接补模式造成的缺陷差、四元循环群系数方程的有理解障碍与根号解、共同端点 Majorana 双线性对的负号及恒等盘作用时的式 (60)。[核验](check/convention.log)中 9 项仅依赖标准三项。未核整套畴壁反例，未把原稿的盘级必要性推广到晚扩充读法。

## 固定周期标量充分性

04:40–04:47。Grid、Tile、Diagonal、Schedule、Readout、FixedScalar 增加 619 行，累计 6,427 行本地主模块，不含入口、审计和外部移植。[电路层](check/readout.log)已编译，[定理审计](check/fixed-scalar.log)核实 9 个声明。[独立根入口](check/result.log)导入所有现有结果，检查 7 个传递公理集，均为标准三项。详见[标量定理](../output/FixedScalar.md)。电路作用于题目的混合代数，处理固定传播界下的环面接缝和所有体积相位。假设有固定周期密度、自由坐标、局部可分辨的配置、两次提升与同一强类消失。一般 `Vanishing` 尚未推出它们。`atlas96_iff_sufficiency` 只刻画余下证明目标。

已按 paper-96 的核对，单列 `ad3ed7d` 的晚扩充区间共轭和其 timing 方案的差别。两版都先算物理缺陷，后续对混合门的演算不能直接等同。该项只更新映射与说明。

## 空间正合与两次下降

04:50–05:09。读入后续综合 [bf6a0b10](../input/continuation/ATTEMPT.md)，逐项对照范围。13 个模块新编 1,437 行，累计已编主模块 7,864 行。三个独立审计共检查 24 个传递公理集，仅含标准三项。

* [空间](check/spatial.log) 通过任意交换群系数的两轴增量分解、空间正合性、周期和当且仅当、连续平方常量消去、两次提升的选择比较和常数四余循环。固定密度的强类消失不依赖提升选择，允许各体积的配置无关标量。
* [标量](check/phase-law.log) 已从完整乘积标签及精确物理群律取得提升。此前给出的稀疏标签充分性仍成立。完整模型需要条件见 [说明](../output/FixedScalar.md)。
* [次数](check/degree.log) 已在任意系数下完成宇称分支的局域代数步骤。由强三类为零可得固定分块的边函数，几何实现与和圆盘端点的比较未在此定理中假设。

本机综合稿的晚扩充术语已更新。`Late.Vanishing` 实际对应其旁观读法。盘级题面仍按 8c45322。论文中晚扩充完整分次、原生加强及两项反例均不能由当前 Lean 结果直接宣告完成。

## 循环商群与有限环重叠

05:10–05:28。Cyclic、CyclicScalar 199 行，Fock 矩阵基和归一化、张量等 12 模块共 1,426 行，累计已编主模块 9,489 行。三个独立审计共 23 个声明，传递公理均为标准三项。[循环商群](check/cyclic.log)不再假设标量强类消失，仍要求完整周期标量模型和自由坐标。[完整局域基和迹](check/index.log)已验证实际 `operatorUnit` 是基、`patchTrace` 在局域因子上循环、归一化和原判据等价，双侧重叠严格为正。[张量核验](check/tensor.log)证明完整分次代数的迹分解、基底无关、分离系统的叠加乘法性与按恒等扩充切口的指标不变性。这是独立张量，不涵盖两个非分离 QCA 的复合乘法性。尚需局部支撑代数公式、有限边实现、端点传送及后续辨认。

## 相容盘扩充

05:28–05:34 UTC。[盘张量](check/disk-tensor.log)、Collar 与 [CompatiblePadding](check/collar.log) 新编 297 行，累计 9,786 行。六项传递公理均为标准三项。给定固定截断的逐点分离扩充，若扩充后网仍合规，已构造同时保持所有原有有效弧见证的一个盘限制，包括完整宇称、所有切口指标、原边界电路和式 (45)、(60)、(57)。此结果未处理任意两套不同几何或编码之间的互换。

## 非分裂扩张的四相位

05:34–05:45 UTC。八个模块新编 636 行，累计 10,422 行。[旋转公式](check/majorana-twist.log)、[结合子与差异算子](check/odd-interval.log)、[四相位及正则网](check/odd.log) 已分别编译。[总入口](check/result.log) 直接导入已编译结果。合并检查发现与既有标量特征同名，旋转相对算子已改名为 `majoranaTwist` 并重核受影响模块。11 项独立审计和 16 项合并审计的传递公理均只有标准三项。覆盖同一个辅助作用的式 (45)、(60)、(57) 和两项杯积符号。已给出任意有限点集的真表示、正逆传播与逐点偶不变射线。任意盘间的偶端点比较、有效辅助放置与原作用的几何转移仍待证。

## 长弧的两层电路及实际调整

05:45–05:54 UTC。九个主模块增编 753 行，累计 11,175 行。[两层路径](check/pair-layer.log)、[分离乘积](check/interval-tensor.log)、[空槽位和路径](check/slot.log)、[分解](check/attached-factors.log)、[乘法律](check/attached-law.log)及[相容调整](check/regular-choice.log)均已核验。独立审计十项和[合并审计](check/result.log)十八项均只有标准三项公理。在同一扩充盘上，一方面原有效区间全保留，另一方面可在端点插入 Majorana 对并准确计算调整后的末层当且仅当。需要合规空槽、两条路径和固定界内的两层电路余量，详见映射。该结果没有把几何条件自动推广到所有盘。

## 截面无关性与稳定化次序

05:54–06:04 UTC。保留[新补稿](../input/supplement/proof.md)并按新增的保守解释复核。九个主模块增编 798 行，累计 11,973 行。[时点](check/timing.log)、[截面](check/section.log)和[旁观者](check/split-spectator.log)独立审计共 24 项，[根导入](check/result.log)共 24 项，均只有标准三项公理。已证原生盘电路、诚实晚扩充和盘级检验之间的单向关系，任意截面时的初始支撑、两个完整分次检验的换截面不变性。截面自身为同态时，旁观见证可原样放入真表示晚扩充。未证不同谓词一般等价。无原生模式时的反例与正密度时的逆向命题仍须单独核验。

## Majorana 密度的两次下降

06:04–06:13 UTC。六个新模块编译 494 行，累计 12,467 行。[独立审计](check/texture.log)十项与[根审计](check/result.log)二十六项均为标准三项公理。按输入标签约定完成 (1)、(4)、(7)，算出指定 (6) 密度的强类恰为早先从端点式 (57) 得到的同一具体修正。与任意同字母表的给定标量提升相加后，强类消失当且仅当原类匹配该修正。尚未由门序和有限体积电路推出密度。

## 固定标签的精确门序

06:13–06:20 UTC。八个模块新编 724 行，累计 13,191 行。由每个门的平方、两门的交换关系和允许的有限交换格点群，已证修正后的有序乘积与枚举无关、式 (2)、(3)、(4)、(5) 以及梯度叠加的准确符号。[独立审计](check/gradient.log)十一项均只有标准三项公理。构造统一有界受控电路是下一步。

## 由有序门到精确逐点化

06:20–06:34 UTC。十三个模块增编 1,117 行，累计 14,308 行。已核[共轭及像条件](check/image.log)十一项和[根审计](check/result.log)二十九项，均只含标准三项公理。现有 `Texture.image_sufficient` 给出原题精确结论，要求标量输入、自由标签及满足逐个模式旋转律的目标。物理电路已实际构造，门序修正只取半径二的粗格标签。下一步从普通固定标量模型用允许的现场扩充提供这些模式。将任意盘消失见证归约到标量类匹配仍远未完成。

## 参考投影和单设备编码

06:35–06:46 UTC。十个新模块编译 917 行，累计 15,225 行。由实际混合基的张量迹配对证明参考投影的乘积仍为非零极小投影。用同源列取得完整矩阵单位，构造同时交换等维玻色因子的酉，保持原物理网、所有费米模式与标量等式。对每锚点新增 m 个模式和一个 d 维标签、d 大于一的中间表示，已能打包回单设备格式，统一维数乘 $2^m d$。[审计](check/pack.log)十一项的传递公理均在标准三项内。尚需构造每个块的实际新增标签、联合读出和重叠受控表示。

## 完成标量模型的入像充分性

06:46–06:58 UTC。十三个主模块新编 957 行，累计 16,182 行。[补齐辅助及入像审计](check/fixed-image.log)十一项、[选择无关性审计](check/image-invariance.log)七项及[根审计](check/result.log)三十五项均在标准三项公理内。现在普通 `FixedScalar` 只需两次提升和强类落入修正像，不需给出自由坐标或 Majorana 作用。完整乘积标签时原群律提供两次提升，循环商群时也不需要另行检验强类。进一步说明见[标量专题](../output/FixedScalar.md)。这些是对标量输入的充分性，未证明任意原输入可归约到这里。

## 单点重置见证

06:59–07:09 UTC。六个新模块编译 491 行，累计 16,673 行。另实际复用 PaperLib 的 176 行移植件，来源及许可见[查重记录](upstream.md)。新编译记录有 [PaperLib](check/subset-inclusion.log)、[反演和局部顺序](check/patch-order.log)、[相位恢复](check/local-increment.log)、[局域比值审计](check/ratio.log)和[根审计](check/result.log)。根审计四十一项传递公理都在标准三项内。已在任意有限商群上从比值规则推出固定密度，标签作用有不动点时无需检验强类。尚缺由一般物理数据导出相对对角化、共同局域比值和所需的强类。
