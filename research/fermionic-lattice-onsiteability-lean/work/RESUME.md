# Atlas #96 恢复点

## 2026-12-12 18:54 UTC lean-96-next 交付

**原盘级完整宇称已证一般双向，同盘匹配已编。** 入口 `import Onsiteability.MatchedResult`。主定理 `Onsiteability.atlas96 : Onsiteability.Atlas96` 在 `ad7f04f`，同盘配对 `Face.matched_disks` 在 `0081701`。`1769fb2` 仅投影两种 After、Bare 的一般充分性和 Late 在所选截面乘法时的充分性。见[增量核验](Verification.md)与[旧稿边界](restriction.md)。

原题约定交 Owner 复核，共享 Comparator 保持 Blocked。无待续编译或证明缺口，未改旧入口、未推送。周余最后实测 1%，本单元按完成交接。旧条目均为当时范围。

## 2026-12-12 18:50 UTC 同盘配对已编

原盘级双向见 `ad7f04f`，扩充时点见 `1769fb2`。[Face.matched_disks](../output/Onsiteability/MatchedResult.lean) 从原假设取得同一格网的两次真实提升、同盘同东弧同界的共尾试验和原全弧见证。不同试验允许各自的盘限制。核对新增模块与日志，补交付说明。周余 1%。

## 2026-12-12 18:48 UTC 扩充时点验收

`ad7f04f` 的盘级双向已核。[TimingResult](../output/Onsiteability/TimingResult.lean) 已附两种 After、Bare 的一般充分性及 Late 在指定截面乘法时的投影。旧稿和现稿见[版本记录](restriction.md)。实测周余 1%，下一步完成同盘配对与交付汇总。

## 2026-12-12 18:45 UTC 原盘级一般双向已编

周余实测 1%。[AtlasResult](../output/Onsiteability/AtlasResult.lean) 已编 `sufficiency : Sufficiency`、`atlas96 : Atlas96`，附展开的 `vanishing_iff_stablyOnsite`。新入口导入 `Onsiteability.AtlasResult`，原题与主干未改。已通过 [独立导入](check/atlas-result-audit.log)。完成核对任务范围与文档，Comparator 维持 Blocked。

## 2026-12-12 18:42 UTC 分次单设备

实测周余 1%。已到 `InputVolume.grade_trial`，由真实体积、门表、两帽和读数构造同一设备的分次试验。下一步取 `Setup` 的 `firstPair_schedule`，拼 `Wired.round_program`、`physical_score`、`grade_trial`，再用 `InputVolumes` 做共尾 `GradeTrial.cofinal`，最后 `InstalledTail.sufficient_of_grade`。

## 2026-12-12 18:37 UTC 分次端帽

周余实测 1%。已编 `Face.physical_score`，输入 `round_program` 输出的两个 Profile 及 0 传播参考，给两端传播后所需的区域和 `GradeRead`。下一步 `Packing.products` + `Registers.select` 盘内外分割真表示，`TestFrame` 与 `sector_reading` 搬运，再补盘外真表示并解包，取 m=(initialCost n)^2。最后拼 `Setup` 全部接口与共尾数值界。

## 2026-12-12 18:29 UTC 分次盘排程

周余 1%。已编至 `Wired.round_program`。下一步取 `Letters.array` + `actualPairs` + `zone_chart` + `Uses.relative_profile`，`Setup.relative_group/target_motion/target_zones`，代入此定理。设备用 `Packing.products`、`TestFrame`、`sector_reading`。读数时用 `GradeDisks` 所容许的额外 Z 补回外侧目标真表示，w 取解包乘物理基变换。端帽用南极点邻域扩充至完整 zones，求 `arcBits` 有限和，`GradeRead`。余下统一开销及总拼装。

## 2026-12-12 18:26 UTC 分次边带

周余 1%。已到 [wired_sectors](../output/Onsiteability/BeltWords.lean)。由 `Wired.crop` 得盘内条件，`BeltRoom`、`WordPlacement` 只剩实际几何和数值余量。下步取 ζ=2*rimRoom，w=2*n*d+gradeWidth n a d+ζ，τ=Round.pad w，ρ₀=Round.wide w+τ+diskCost，β=defectReach (margin ρ₀) (diskCost^2)。m 覆盖 β、rimRoom、8*rimDepth²、wide；i=m+8*(wordCost+wordCost)^2。`D=Round.disk (2*n*d) ℓ w`。另须端帽总和及装配。

## 2026-12-12 18:24 UTC 三段合成

周余 1%。`NeutralOn.join_sectors` 已编，见 [数量界](GRADE.md)。接 `relative_belt`、`rim_remainder` 和 `Profile.neutral`，用 `Implemented.unroll`、`NeutralOn.unroll` 送入三段合成，再拼几何和设备。

## 2026-12-12 18:20 UTC 周余 1% 断点

lean-96-next，默认 codex 实测周余 1%，无 Credits。已编到 `Wired.crop`，见 [分次接续及数量界](GRADE.md)。继续零次数边带余量的 `Profile.neutral` 和三段弧拆分。`GradeDisks` 尚缺物理扇区、几何、同盘搬移及装配。`ScalarDisks` 已证，奇阶全部双向。只用前述单锁串行增编手段，禁止整套重放。

## 2026-12-12 18:14 UTC 分次门词

从 `c5c79ab` 至 [GradedProduct](../output/Onsiteability/GradedProduct.lean)。`Uses.relative_profile` 给出真实两段控制和次数。`PairPanel.program` 统一排整表、`partialFill` 与 `currentEdges`，`Wired.*_read`、`disk_profile`、`rim_remainder` 已编。接续 [分次方案](GRADE.md)，先从真实两段控制及 `Products` 证明 `Setup.relative` 的统一 `Mobile`；由 `full_remainder` + `Profile.entire` 截零次数部分，另用 `PairPanel.agrees` 截边词，得内区比较。`residueDefect` 的支撑需由全域律推出，再 `rim_remainder` + `Profile.neutral`、三段弧、帽内总和和设备回填。

## 2026-12-12 17:59 UTC 分次重置电路

[分次计划](GRADE.md)第 1–2 项的通用重置已编至 `Profile.neutral`，列为三号纯玻色标签在全环面的分配。下步把 `Letters.single` 交给 `pattern_readout` 得 `LabelArray`，由 `Setup.first_schedule` 与 `second_schedule` 的相对作用取得 `L.residue`，再 `Uses.edge_action` 得 `Profile`。同时用 `Face.zones_window` 构造 `BlockChart`。式 (2)、(4) 共用的关键是带掩码的实际双线性门词和 `Profile.paired`。

## 2026-12-12 17:43 UTC 标量盘完成

实际标量盘及奇阶商群已编并独立审计。续接 [ScalarResult](../output/Onsiteability/ScalarResult.lean) 的 `Setup.InstalledTail.sufficient_of_grade`。只缺 `GradeDisks`。沿 [match.md](../input/supplement/match.md) 式 (2)–(5)；复用 `Round.*`、`Packing.products`、`Registers.retained`、`TestFrame`、`InputVolumes`。分次电路依赖四邻标签、奇门词符号与扇区截断，需逐列实证。审计与命令见 STATE。

## 2026-12-12 17:37 UTC 余下标量几何

`bd09804` 后 [DensityTail.round](../output/Onsiteability/DensityTrial.lean) 已编。只差 `∀ j h, Face.RoundTrials j n d h` 可得 `ScalarDisks`，此项无算符前提。下一步用中心零、半径 `p*N+padding` 的真圆盘，数字盘 `cells N`，`p=2*n*d*d`。角向按 `angular_near`、`Disk.cap_close`，东半弧由南到北。`GradeDisks` 仍需分次构造。

## 2026-12-12 17:33 UTC 标量内区

从 `5fac9a1` 续到 [ScalarCore](../output/Onsiteability/ScalarCore.lean) 和 [36 项专项](check/scalar-core-audit.log)。`Packing.products/change`、`packed_input`、`Copies.density` 提供单设备物理计算。下步 `Registers.retained` + `pattern_readout` 选择盘和全体积，再 `scalar_core` + `TestFrame.scalar`。给定 `Admissible.choose_volume` 取 `2*n*(d*(d*N))`，要求控制着色整除；`Layout` 和 `Covers` 由数字圆盘对真圆盘的内缩估计给出。分次侧需另构造。

## 2026-12-12 17:24 UTC 有限读数

接续 `73021cf`。[单盘装配](../output/Onsiteability/ScalarTrial.lean)与[投影保留](../output/Onsiteability/PlaneRegisters.lean)已验。下一步 `Face.Bundle.global` 和 `Setup.products` 把 `Letters.single` 搬至 `Bundle.single` 的 `net`，取得 `Registers`。用 `Letters.select` 把 `QuantumAt` 的列公式限制在实际分配上。将环面总和分出 `cells n` 相位，余项在内区平凡。另需原盘几何及分次侧受控截断。

## 2026-12-12 17:17 UTC 扇区排程

lean-96-next，Owner 指定主端单独接续，周余实测 2%。[ScalarLayout](../output/Onsiteability/ScalarLayout.lean) 已编并独立验收。不要复跑历史命令。下步由 `Layout.sectors/ends/disk`、`scalar_sectors`、`scalar_read` 和 `Blocking.sector_reading` 拼出一次物理盘。再用实际现场投影及 `joint_readout` 取得 `ReadsInside` 和精确 `Shifts`，证明圆盘 `Layout` 与内区共轭。分次侧仍缺 (2)、(4) 与符号重排。`GradeDisks`、`ScalarDisks` 均未整体取得。

## 2026-12-12 17:09 UTC 交接

Owner 额度线已触及，本端和编译队列释放。**一般充分性仍未证。** 最后完整专项为 `e74a849` 的 [Blocking.sector_reading](../output/Onsiteability/SectorReading.lean)，见[16 项专项](check/sector-reading-audit.log)。根报告为 `8af9034` 的 [364 项](check/result.log)。[奇阶循环商群等价](../output/Onsiteability/OddCyclicResult.lean)和任意有限群的必要性均已通过。主读法和锁定版本见下文。最近提交号可用 `git log -1 -- .` 取得。

1. 三个新增模块单项已编到 [ScalarSectors](../output/Onsiteability/ScalarSectors.lean)，其中 `scalar_sectors` 和 `scalar_read` 给出对角盘的真实西、东南、东北三段分解。尚未加入根审计，先补这三个模块的 `#check` 和 `#print axioms`。
2. [待验稿](https://github.com/TheorySwampland/lattice-onsiteability--lean/tree/d906ef2cca182d06e84cfa497e660a07626eb78e/research/fermionic-lattice-onsiteability-lean/draft/next)依次为 `PlaquetteSchedule`、`WindowSample`、`RimCircuit`。在 `output/Onsiteability` 确认新文件名未占用后分步放回。原 `WindowSchedule` 是 `ControlSchedule` 的依赖，曾因重名出现导入环及异常内存占用，原源码、日志和缓存已恢复。不要用旧名字。先拆开 `sample_local` 的标签差异与可检测性，显式给出 `gate_on` 和 `window_schedule` 参数，避免展开大型定义。编译用原单锁、低优先、单线程和每次一个模块的 `../draft/serial`，已加普通导入预检和 2048 MiB 限制。不得撤销上限。
3. 由 `Interaction.Depends`、`Resolution.gate_on` 和 `joint_readout` 给读数区域和各扇区窗排程。然后证明数字圆盘到原盘的几何界和内区共轭一致性。分次侧仍须构造 (2)、(4) 的受控截断、电路和重排后的局域相位。将两套计算代入 [LiftedReduction](../output/Onsiteability/LiftedReduction.lean) 的 `GradeDisks`、`ScalarDisks`。不可把这些条件当作已取得的物理见证。

## 早期记录

2026-12-12 09:46 UTC，按 Owner 指令在此节点保存，09:50 UTC 获准继续。下文记录恢复前的状态。最新范围见[接续状态](STATE.md)。**整题未证**。正式工程截至本仓 `926c3f6475af4bc4699da49ea15403bfe36cf658`。入口为 [题面](../output/Statement.md)、[Lean 根模块](../output/Onsiteability.lean)、[双语映射](../output/Mapping.md)和[已验收的根类型与传递公理](check/result.log)。后续保存只涉及本单元的说明和独立草稿。

## 口径

[锁定原题](../input/atlas/source/entry.md)来自 `research-atlas-comparator@72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。该版 #96 为 Blocked，无对应 Lean Challenge 可供 Comparator 验收，未改共享状态。现有 `Atlas96` 是供 Owner 复核的题面候选。主读法 `Vanishing` 允许盘阶段边带扩充，盘限制双向传播有界，使用完整盘宇称。`After.Vanishing` 先在初始盘测缺陷，后扩充用现场真表示提升盘酉及宇称。`Late.Vanishing` 保留为旁观读法，非分裂情形下不能默认它等同于 `After`。`Bare` 另列。见[原稿与次序补稿](../input/README.md)、[核对记录](../output/Statement.md)和[次序审计](check/timing.log)。

## 验收范围

* 主候选的[必要性](check/necessity.log)已证。`atlas96_iff_sufficiency` 给出待证方向的精确定位。周期标量定理有自己的[子类与前提](../output/FixedScalar.md)。
* [圆盘与切口](../output/Cut.md)涵盖全分次支撑、实际指标测试、四层偶电路、同盘共同扩充。`After.initial_iff_circuits` 的两侧都要求原盘相容和原始缺陷支撑。见[专项报告](check/boundary.log)。
* [区间与端点](../output/Interval.md)涵盖截断分解、切点独立、余量、奇端点修正和自动端点支撑。`third_cocycle` 给出原关联子的齐次分解所定义的唯一二元三上闭链。`four_cocycle` 在同一套实际区间数据有偶关联子时给出唯一四相位及闭性。`four_change` 固定总区间算子，`compare_degree` 和 `difference_closed` 允许同盘不同电路表。详见[第三层](check/third-layer.log)、[五对象](check/pentagon.log)和[修正判据](check/correction-criterion-audit.log)。
* 正式 `output/Onsiteability/*.lean` 共 26,652 行。09:44 UTC 最后一次正式增量验收中，根报告 111 项传递公理均限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。按资源指令没有整库重放。使用 [Lean 4.37.0-rc1](../output/lean-toolchain) 和 [Mathlib 31ce06ea](../output/lake-manifest.json)，[恢复说明](../output/README.md)、[第三方来源及许可](../output/PaperLib/README.md)、[查重记录](upstream.md)均随单元保留。

## 已恢复的独立稿与缺口

[DegreeExtension.lean](../output/Onsiteability/DegreeExtension.lean) 为 60 行独立草稿。收束指令到达前已启动的一次模块编译于 09:46 UTC 自然完成，[日志](check/degree-extension.log)记录当时在 `output/Onsiteability/` 的路径。随后原样移至草稿目录，SHA-256 为 `3ce0f5909a048cb4687ab9f29d9a93fa2a7cd05c358e4bd40765a0967abb9b91`。未接入根模块，未对新增声明另作类型和公理审计，不计入 111 项。内容仅为扩大界、加入正则现场作用时保持已给定的端点次数。

09:56 UTC 该稿已原样移回工程，由[专项审计](check/third-criterion-audit.log)和更新后的根审计覆盖。`third_iff_even` 已完成第三层余边界与同一扩充盘上实际偶端点选择的等价。次序反例仍只收录部分代数系数引理。

## 现有续接点

11:59 UTC。不同切口的[物理补齐](../output/Cut.md#common-disk--不同盘切口的物理补齐)、第三层、带符号四相位、[逐弧相容见证合成](../output/Interval.md#arbitrary-cut--不同切口的合成与测量)、[纯物理盘指标](../output/Cut.md#physical-table--纯物理盘的有限指标表)和[方格统一指标表](../output/Cut.md#square-table--从一个真圆盘到所有足够大的方形)均已核验。根报告 164 项，正式模块 34,308 行。下一步按补稿 face.md 式 (7) 构造方形周界的定向位移。仍需处理开边和角点的统一控制、空间下降与原盘读数的相容匹配，最后接到一般稳定现场化。

12:21 UTC。[有向位移](../output/Cut.md#rim-shift--真实玻色与-majorana-位移)和[单器件整表](../output/Cut.md#shift-table--单个合规器件上的整表实现)已验。`Tangent.Carrier.stabilized_table` 在面尺度前固定单个器件、辅助真表示和扩大后的参考表示。根报告 171 项，正式模块 35,494 行。接下来按式 (7) 与物理门截断相乘，保留完整宇称并核算实际乘法缺陷。

12:31 UTC。[方形面式 (7)](../output/Cut.md#face-lift--固定面的完整乘法缺陷)已在 `Vanishing.face_table`、`Admissible.face_table` 验收。固定面酉表在所有充分大相容环面上与同一真表示稳定化的输入在全分次内区相合，任意两群元的乘法缺陷沿面周界指标一。见[完整声明](check/face-table-audit.log)。正式模块 36,127 行，根审计 178 项。接下来处理补稿 face.md 的格网乘积、开边和式 (8)–(10)，随后仍需顶点、下降、盘匹配及总拼装。

12:51 UTC。[格网面表](../output/Grid.md)和[精确平移](check/torus-move.log)已验。`Vanishing.tiled_table` 的[展开声明](check/tiled-table-audit.log)提供同一面原型及现场、参考表示在每个兼容环面上的全套搬移。根审计 188 项，正式模块 37,420 行。接续使用 `Face.TileData`、`Mobile` 和 `Parallel.over` 计算面乘积与格网余量。未证整题。

13:04 UTC。[格网余量](../output/Grid.md#residue--标签下的格网余量)已达 `Vanishing.grid_table`。`Face.GridEquations` 的[展开报告](check/grid-table-audit.log)含同一实际格网上的式 (8)、(9) 和 (10) 中段共轭、全群误差、固定标签传播界。正式模块 38,328 行，根审计 197 项。待从 `Mobile` 和 `strip` 推出开边窗口、环境共轭和指标乘法，再把 `Face.edge` 替换为有界偶电路。顶点、下降、盘匹配与一般充分性未完成。

13:24 UTC。`ce27c69` 的[面缺陷并行四层](check/grid-circuit-audit.log)和[环境共轭](check/ambient-flow-audit.log)已验。`Face.TileData.edge_index` 仍需一个坐标见证，其活动集为加宽格网，步长有界，周期足够大。当前 39,431 行，根审计在 197 项阶段。下一步让每条边的中段单独绕圆一周，其余支路收在同一坐标，再从开边四层构造取得中段实际实现。

13:34 UTC。[开边四层实现](../output/Grid.md#open-edge--真实开边上的四层偶电路)现已通过 `Vanishing.edge_table` 接到主候选。[展开报告](check/edge-table-audit.log)含实际矩形与新增分次正则槽。正式模块 40,215 行，根审计 210 项。`OpenGates` 中的选择依边及环面，仍需固定模式。下一步将相离的开边电路并放，按式 (10) 消去中段，处理顶点、控制、跨体积局域下降与原盘匹配。

13:47 UTC。主路径到 [`Vanishing.vertex_table`](../output/Grid.md#vertex-support--顶点支撑与精确群律)。[专项报告](check/vertex-table-audit.log)和[根报告](check/result.log)已验。共 41,008 行，根报告 219 项。固定标签时的中段共轭消去及各顶点代数正规化已证。下一步从 `Cut.Normalizes.split_homogeneous` 和 `Face.corner_split` 取式 (11)–(12) 的分次因子。跨体积原型、控制、下降、匹配和一般充分性未证。

13:57 UTC。已验 [`GradedTable`](../output/Onsiteability/GradedTable.lean)、[式 (11)](check/vertex-factor-audit.log)和[式 (12)](check/graded-table-audit.log)。正式 41,599 行，根报告 232 项。下一步处理固定标签光锥可读范围以及跨环面原型。此前 `EdgeTable` 允许各边独立实现，`Piece.read` 仅在同一命名代数且作用相同时给出字面相同的选择。仍需统一平移规则、量子控制、两次下降、原盘匹配和一般充分性。低优先级逐项编译保持单锁。

14:16 UTC。`1420c62` 的四相邻面读取和[开边固定原型](../output/Grid.md#uniform-edge--跨体积的开边原型)已验。正式 42,893 行，[根审计 243 项](check/result.log)。由 `UniformEdge` 提供 `Mesh.Installed` 的同一门表，下一步以 `FullShift`、`Window` 和 `Links.location` 比较基准顶点和目标顶点。要对新增正则表示选相容平移，并搬移基准 `Piece` 因子，注意仅限定共轭时有逐点相位。受控电路、下降、匹配和一般充分性仍待完成。

14:27 UTC。正式 43,710 行。`f8a4e2a` 的统一开边已延伸到 [`Vanishing.uniform_vertex`](check/uniform-vertex-audit.log)。每个足够大环面的顶点分次因子都是同一四标签原型的实际平移。通过 `Setup.Uses` 的乘积次数和 `RuleLaw` 的乘法求面标签密度，注意输出标签须先换为输入标签再调用 `Degree.Laws.lifts`。尚待盘匹配、实体受控电路、整体相位下降、最终一般充分性。

14:31 UTC。由 `f90be2b` 的统一顶点表接到 [`VertexDescent`](../output/Descent.md)，[根审计 254 项](check/result.log)，正式 43,877 行。实际次数按输入标签换元完成，尚需按补稿 match.md 式 (1) 去掉常值弱项并保留同一个三上闭链，再与实体边门、盘上端点次数比较。强三类消失、标量层、受控实现和稳定现场化待证。

14:52 UTC。`0546408` 的实际分块和边门已接到 [`ParityReduction`](../output/Descent.md#conditional-scalar-step--条件性的标量化)。正式 44,982 行，[根报告 268 项](check/result.log)。有条件的 `Setup.ScalarStep` 在全部标签向量上给出实际标量与精确群律。继续时先具体实现末块门，检查 `Piece.unitary` 的局部依赖并把其相位固定在可平移的代表上，再组装控制层。仍需匹配盘次数、局部标量比和第四层。不得从当前结论直接认定整题。

15:19 UTC。正式 46,475 行，[根报告 280 项](check/result.log)。由 `f3b1797` 的条件标量化接到[四段共轭](../output/Descent.md#quantum-reduction--量子标签与实际共轭)。原顶点表、强三类条件、全周期非零读出、统一开销和精确逐列公式已接在一起。下一步将 `Mesh.ref_all` 化为格点乘积，把三种辅助槽的真表示及参考态装到题面的设备，再处理标量比的平移局域性与盘比较。强三类消失及第四层消去仍未证。

15:31 UTC。`0099a54` 的四段控制已接到 [`Potential.stable`](../output/Onsiteability/ProgramTail.lean)。正式 47,072 行，[根报告 290 项](check/result.log)。已解决带原系统的逐格点装配和单设备回填。下一步用标签二的既有分次正则表示实现 `Texture.Modes`，把第四层像条件接到 `Setup.QuantumAt.finish`。固定相位的局域增量、盘三类和四类比较仍待证明。`Potential` 是带跨体积同一原像的充分条件，不代替一般下降。

15:43 UTC。由 `8e1289e` 继续完成[第四层像条件](../output/Descent.md#scalar-image--第四层的像条件)，正式 47,816 行，[根报告 300 项](check/result.log)。`DensityTail.single` 在给定同一强四类提升的像检验下结到原题。要在 `UniformEdge` 后选 `regular_columns` 取得带实际投影的 `q`，再对这个 `q` 构造 `Setup` 与 `Erases`，不能从任意 `RegularCopy` 推出 `HasColumns`。下一步以粗场单点比值导出 `DensityTail`，另须证明原盘比较给出对应强三类消失和四类落像。盘见证尚未直接推出这些条件。

15:51 UTC。由 `6c2055f` 继续完成[同一见证下的归约](../output/Descent.md#reset-comparison--单格点重置与原盘入口)。正式 48,238 行，[专项 27 项](check/reset-density-audit.log)，根报告停在 300 项。下一步证明 `Setup.ResetLocal`，从 `Face.vary_product` 逐层传递物理酉之商。需共用坐标变换。符号边门词用 `Texture.unit_mul` 只取改变的边和交叉符号。原盘强三类、四类匹配仍另待证明。

16:00 UTC。由 `76e74f4` 的重置归约推进到[跨体积逐层比较](../output/Onsiteability/SignedSandwich.lean)，正式 48,761 行。三段普通层用 `PairAt.parallel`，符号边门用 `PairAt.signed`。从局部算符 1 开始按末块、边词、开边、面门的方向递推，每层半径加 6，再用 `Admissible.patch` 及辅助作用的现场性证明 `Linked`。需选同一个大窗口的平移，对两组输入及其群移位都成立。`ResetLocal` 尚未完成。奇阶循环商群只差这一项，一般情形另缺两次盘匹配。

16:12 UTC。由 `79923bb` 的逐层比较得到[四层完整的求商和支撑](../output/Onsiteability/ControlVariation.lean)，正式 49,706 行。对来源足够大的基准环面，取中心 0，目标取 `L.W (Reset.center d o)`。`Reset.cells` 给出保留门的配对。还需在半径 `(2*n*d)*(a+d+25)` 的物理框上建立输入的 `Interlaces`。物理部分用 `Admissible.patch` 和 `Transports.covariant`，载体按 `tile_cases` 及 `Paired.carrier`，正则槽按 `RegularCopy`。然后代入 `Patch.linked`、`ResetLocal` 和 `InstalledTail.sufficient`。盘匹配仍待证。

16:18 UTC。由 `aaf7de8` 的四层比较取得真正的 `ResetLocal` 和 `InstalledTail.common_density`。正式 50,115 行，[根审计 331 项](check/result.log)。[奇阶循环商群双向等价](../output/Onsiteability/OddCyclicResult.lean)已核，见[专项 18 项](check/odd-cyclic-audit.log)。一般充分性从 [`Vanishing.labelled_grid`](../output/Onsiteability/InstalledTail.lean) 和 [`InstalledTail.two_lifts`](../output/Onsiteability/TwoLifts.lean) 续接。剩余为 [match.md](../input/supplement/match.md) 上端点次数与强三类、标量四相位与强四类模修正像的两次匹配。不要复查已验主干。比较须作用于完整盘级真表示与同一组区间数据，先处理圈上有向边和截断关联子的次数。

16:30 UTC。由 `dfcf003` 接到[数字圆盘和端点次数](../output/Matching.md)，正式 50,617 行，[专项 37 项](check/measured-grade-audit.log)。`IntervalChoice.GradedColumns` 只涉及盘和区间，现有证明给出结合子次数与强三类。物理上要把分次门表示 (2) 截到内缩盘，证明 (4) 的实际边带电路并选一条半平面弧，运回原盘。标量层应继续作 (6)–(7) 以及同一半区间作用的精确四相位。

16:41 UTC。由 `37c0173` 接到[标量端点和两次条件检验](../output/Matching.md#oriented-scalar-arc--标量层与有向长弧)。正式 51,223 行，根审计 347 项。两次检验已连到同一装配。续接请从 [ColumnReduction](../output/Onsiteability/ColumnReduction.lean) 和 [comparison](../input/supplement/comparison.md) 的扩大盘回到原盘。应先处理正则槽深部真表示的消去与盘级乘子，证明共轭把结合子、两半差异和四相位运回原盘。次数须在有余量的小帽上分解后用 `EndDegree.pair_transport`，不应假设整盘酉在固定题面帽上逐列齐次。实际 (2)、(4)、(7) 电路及弧几何、物理支撑和传播界仍待证。

16:48 UTC。由 `198e22d` 接到 [LiftedReduction](../output/Onsiteability/LiftedReduction.lean)，正式 51,661 行。[专项 20 项](check/lifted-reduction-audit.log)已验。原盘与工作基的恒等式已接通，下一步在 `Blocking` 上用 `ancillary_restriction`、`region_split` 和 `cutoff_on_disk` 实现 `Cut.withoutBulk_agrees`。然后构造 (7) 的对角边带电路和截弧、(2)–(4) 的受控门。`GradeDisks`、`ScalarDisks` 仍是未证前提。

16:55 UTC。由 `1116d06` 推到 [Blocking.calculated_disk](../output/Onsiteability/CalculatedDisk.lean)。正式 51,951 行，根报告 364 项。续接在 [Matching](../output/Matching.md#calculated-disk--从环面电路截到物理圆盘)。把全缺陷写作补弧乘第一段乘第二段，用逆电路在弧中部的作用计算与按支撑截断所得酉的商，再以 `Cut.patch_factor` 获得题面端帽。工作盘及三段物理电路、原作用的内区比较仍待实现。

17:00 UTC。由 `8af9034` 接到 [Blocking.sector_reading](../output/Onsiteability/SectorReading.lean)，正式 52,316 行。已解决同一盘电路的选弧、截断差与半区间。继续用 `Resolution.gate` 形成输出标记上的标量盘密度，合成真表示截面，再用 `defect_change` 和 `defect_phase` 算出三个扇区的精确乘积。要把测量时的标签投影局限在移位完整的读数区域。其后还需物理格点支撑、内区局域一致性及分次顶点版。
