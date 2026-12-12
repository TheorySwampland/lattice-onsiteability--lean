# Atlas 96 · 增量核验

## 入口

| 范围 | 结果 | 独立导入 |
| --- | --- | --- |
| 原盘级完整宇称，任意有限商群 | [sufficiency、atlas96、vanishing_iff_stablyOnsite](../output/Onsiteability/AtlasResult.lean) | [类型与公理](check/atlas-result-audit.log) |
| 实际盘的两次下降 | [分次盘](../output/Onsiteability/GradeResult.lean)、[标量盘](../output/Onsiteability/ScalarResult.lean)、[同盘配对](../output/Onsiteability/MatchedResult.lean) | [共同几何及两项结论](check/matched-result-audit.log) |
| 保守扩充与旁观读法 | [TimingResult](../output/Onsiteability/TimingResult.lean) | [三条充分性](check/timing-result-audit.log) |

主定理采用 [Definition](../output/Onsiteability/Definition.lean) 的 `Atlas96` 和 [Restriction](../output/Onsiteability/Restriction.lean) 的原量词。证明使用 `8c45322` 已确立的有限偶 QCA 盘限制。题源约定与第一稿差异见[版本记录](restriction.md)及[题面说明](../output/Statement.md)。`After` 两种取值和 `Bare` 只给一般充分性。`Late` 的充分性要求选定截面乘法。共享 Comparator 的 Blocked 状态不变。

## 范围和计数

以 `0d26194dd415c0243ba4e469d685ce026ea38dc8` 为基点，至 `a5450d2`。2026-12-12 17:12–18:49 UTC 增量编译。Lean 工具链、Mathlib 锁、第三方引文和许可见[工程说明](../output/README.md)。

* `output/Onsiteability/*.lean` 新增 101 个模块，增加 6,111 行，从 52,500 行到 58,611 行。扣除三份已转正草稿的 163 行后，非审计 Lean 净增 5,948 行。另有 17 个独立审计文件共 998 行。此口径不含移植、聚合入口、文档、日志和缓存。
* 按完整名称核对 395 条 `#check` 及 395 条 `#print axioms`，共 395 个不同声明。其中 380 条为本次新增模块的定理或引理，另有 `Resolution.evenChange` 和上批待审计的 14 个声明。计入跨行输出以及 `does not depend on any axioms`。`Plaquette.Round.close_grow` 不依赖公理，其余 394 条只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。末次等价的三条声明各用这三项。另有 140 条普通 `#print` 命令，单独计数。
* 本批纳入版本的 137 份日志中，122 份为成功记录，含修改后的同模块检查。按模块取最后的成功记录，共 101 个正式模块和 17 个独立审计，均有对应的本地编译产物。保留的 15 份初稿失败日志均有同模块的后续成功记录。其余调试草稿未计入日志数。最后记录中 [ReferenceScore](check/reference-score.log)、[SectorTrial](check/sector-trial.log)、[MatchedDisks](check/matched-disks.log) 各有一条未使用节变量提示。
* [FirstControls 初稿](check/first-controls.log) 在保留字 `prefix` 处报错并触发 2048 MiB 限制，进程自行退出。改名并拆出 `RelativeRead` 后已[通过](check/first-controls-checked.log)。未调高上限。旧 `WindowSchedule` 和所有既有正式模块未修改。
* 未重跑历史根审计、历史主干或全编。旧 [364 项根报告](check/result.log) 与本表分开。未做清缓存后的独立重建或共享 Comparator 验收。

## 检查方式

从 `output/` 执行，每次一个模块。下列命令分别对应主定理和其独立导入。其他模块使用相同前置与各自的模块路径。每次退出即释放全机锁。

```sh
/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1 ../draft/serial Onsiteability/AtlasResult
/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1 ../draft/serial AuditAtlasResult
```

[串行脚本](../draft/serial)先核查导入环，再用已选工具链和现有缓存执行 `lean -j1 -M 2048`。完整测试入口从 `Onsiteability.MatchedResult` 导入，包含主定理及扩充时点推论。历史聚合入口未改。

## 专项索引

| 按通过时间排序的独立导入 | 类型及公理各自的条数 | 普通打印条数 | 输出 |
| --- | ---: | ---: | --- |
| [AuditScalarSectors](../output/AuditScalarSectors.lean) | 14 | 10 | [日志](check/scalar-sectors-audit.log) |
| [AuditScalarLayout](../output/AuditScalarLayout.lean) | 22 | 12 | [日志](check/scalar-layout-audit.log) |
| [AuditPlaneRegisters](../output/AuditPlaneRegisters.lean) | 23 | 8 | [日志](check/plane-registers-audit.log) |
| [AuditScalarCore](../output/AuditScalarCore.lean) | 36 | 10 | [日志](check/scalar-core-audit.log) |
| [AuditDensityTrial](../output/AuditDensityTrial.lean) | 8 | 7 | [日志](check/density-trial-audit.log) |
| [AuditOddOrderResult](../output/AuditOddOrderResult.lean) | 46 | 12 | [日志](check/odd-order-result-audit.log) |
| [AuditNeutralSchedule](../output/AuditNeutralSchedule.lean) | 70 | 16 | [日志](check/neutral-schedule-audit.log) |
| [AuditGradedProduct](../output/AuditGradedProduct.lean) | 75 | 36 | [日志](check/graded-product-audit.log) |
| [AuditGradedCrop](../output/AuditGradedCrop.lean) | 21 | 5 | [日志](check/graded-crop-audit.log) |
| [AuditSectorJoin](../output/AuditSectorJoin.lean) | 17 | 1 | [日志](check/sector-join-audit.log) |
| [AuditBeltWords](../output/AuditBeltWords.lean) | 7 | 7 | [日志](check/belt-words-audit.log) |
| [AuditRoundProgram](../output/AuditRoundProgram.lean) | 12 | 5 | [日志](check/round-program-audit.log) |
| [AuditCapResult](../output/AuditCapResult.lean) | 15 | 1 | [日志](check/cap-result-audit.log) |
| [AuditPackedGrade](../output/AuditPackedGrade.lean) | 10 | 2 | [日志](check/packed-grade-audit.log) |
| [AuditAtlasResult](../output/AuditAtlasResult.lean) | 10 | 6 | [日志](check/atlas-result-audit.log) |
| [AuditTimingResult](../output/AuditTimingResult.lean) | 3 | 0 | [日志](check/timing-result-audit.log) |
| [AuditMatchedResult](../output/AuditMatchedResult.lean) | 6 | 2 | [日志](check/matched-result-audit.log) |
| 合计 | 395 | 140 | 17 项专项 |
