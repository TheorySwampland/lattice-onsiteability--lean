# 接续状态

本端 lean-96。时间用 UTC，工作量只统计本单元。整题仍未在 Lean 中证明。下述记录与共享 Comparator 的状态分离。

## 初始化

2026-12-12 02:51 起。新建单元，原仓初始提交 `ae43d41`，无待提交改动。根据本仓 Lean 初始化流程和中文模板写入入口。已比对原题、原稿、文献和[上游](upstream.md)。锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`。准备按依赖顺序检验三个 PaperLib 文件，共 3,608 行外部源码。

## 基础核验

2026-12-12 03:22。12 个本地 Lean 模块共 1,318 行，另有 AuditFoundation.lean。已顺序生成 olean。两份上游源码原计 2,162 行，移植差异在 [port.patch](../output/PaperLib/port.patch)。[核验记录](check/foundation.log)中 24 个声明只使用标准三公理的子集。已证混合局域网中的 CAR 和偶门外部平凡性、无绕回单门相容、非分裂扩张的截面恒等式、全区间非交换恒等式及固定左因子的重定相公式。已定义周期精确规则、稳定化、有限环双侧重叠。单门相容尚需推广到整条光锥。未完成盘见证和等价证明。

本机下一次核验统一由协调端的 proof.lock 串行化，实际命令前加 `/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/proof.lock /usr/bin/env LEAN_NUM_THREADS=1`，不在脚本内重复加锁。从 output 中运行 `../draft/serial Onsiteability/<模块>`，按导入顺序传文件，复用 `.lake/package-overrides.json`。该锁只用于本次共用主机。

## 完整题面候选

2026-12-12 03:26。[中英文题意复核](../output/Statement.md)和[实际输出](check/statement.log)列出全部等价、两向子目标、最关键定义与公理。新增 Disk、Restriction、Definition 共 314 行，累计 1,632 行本地 Lean，不含审计和外来文件。正式入口编译通过。候选使用有限体积上最终精确相等来测试局域作用，没有把连续延拓另作前提。待核对几何、盘级矩阵扩充、完整指标的基底归一化及与原文的关系。尚无等价证明。原 Comparator 在锁定版本没有 #96 的 Challenge、目标或核验配置，未运行整题 Comparator。

## 真盘表示条件引理

03:31。[ExactDisk](../output/Onsiteability/ExactDisk.lean) 的 `vanishing_of_exact_disks` 从同一族局域真表示出发，对任意规范截面构造空边界电路、空区间电路、恒等端点和常值三上链，逐条满足完整见证。它依赖 `HasExactDisks`，没有从 `StablyOnsite` 消去该前提。[实际类型与公理](check/exact-disk.log)保留三项定理和完整条件。原稿对应 necessity-route 的首节。
