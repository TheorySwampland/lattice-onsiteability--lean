# Lean 形式化

**原盘级完整宇称口径已证一般双向。** [主定理](output/Onsiteability/AtlasResult.lean)采用 [现行题面](output/Statement.md)，覆盖任意有限商群。见[分次盘](output/Onsiteability/GradeResult.lean)、[标量盘](output/Onsiteability/ScalarResult.lean)、[同盘匹配](output/Onsiteability/MatchedResult.lean)、[扩充时点的单向推论](output/Onsiteability/TimingResult.lean)和[交付核验](work/Verification.md)。

完整结果从 `Onsiteability.MatchedResult` 导入，单独的等价从 `Onsiteability.AtlasResult` 导入。旧聚合模块和根报告保留原范围。题意与扩充时点仍供 Owner 复核，共享 Comparator 保持 Blocked。[接续状态](work/STATE.md)和[交接](work/RESUME.md)。

## 任务

### 形式化目标

按 [Atlas #96 原题](input/atlas/source/entry.md) 写出可逐项审核的完整 Lean 陈述，并证明其中的等价。题面锁定在 research-atlas-comparator 的 `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。对每个满足精确群律、宇称和周期局域偶门条件的系统，要证明同一套限制选择下四层依次可平凡化，当且仅当在允许的逐点辅助表示和有界分块下存在统一有界的偶电路精确共轭。保留奇算符、有限体积标量相位、非分裂扩张、零费米模式、量词顺序和各项一致界。

### 已有材料

先读[输入说明](input/README.md)、[原稿](input/manuscript/output/proof.md)、[查重记录](work/upstream.md)与[接续状态](work/STATE.md)。原稿提出肯定解，仍待独立复核。共享题库的[阻塞记录](input/atlas/statement.md)和[复核](input/atlas/review.toml)说明了待建定义。按原题和所引文献第 5 节审查每个约定，特别是普通矩阵稳定化的作用范围与式 (45)、(57)、(60)。

### 资源和权限

* 操作范围限本单元。其余仓库、已缓存的依赖和公开源码索引只读。保留 Owner 同步设置，按自然批次只提交本目录，不推送、不对外发布，不写共享 Comparator。
* 可联网检索原文、源码和依赖。新增模块先查重，记明定理、版本、公理、许可和不能直接引用的原因。仅在里程碑、实质阻塞和完成时向 t13y 简报。
* 共用 M2，Ising 优先。使用 elan 和相同版本的 Mathlib 缓存，Lake overrides 只放在本地。所有 Lean 核验共用一条队列，设置 `LEAN_NUM_THREADS=1`，模块增量构建，大型全编先协调。按 Owner 的周额度限制执行，不把账号总消耗归于本单元。

## 证明推进

先解决分次局域代数、周期门、稳定化和盘至区间的相容见证，再推进两向证明。用同一组边界数据计算各层。不能添加物理假设、计算公理或目标占位，也不能把原题一向放入对象的定义。条件引理、子类、完整题面和整题证明分别登记。

未完成草稿与辅助工具放在 `draft/`。在 [work/STATE.md](work/STATE.md) 记录新增源码、验证范围、时间、缺口及后续入口。中断后先完整重读本入口。

## 交付

[正式工程](output/)须含可独立恢复的源码、依赖锁定和第三方许可。保留原文到 Lean 的中英文对照、实际完整类型与传递公理报告。核验可适用的 Comparator 目标，明确范围。题意由 Owner 复核，证明由 Lean 核验。

## 旧路径

`input/` 保留读取时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
