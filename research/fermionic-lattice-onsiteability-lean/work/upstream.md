# 上游核对

## 查重范围

2026-12-12 UTC。读过本机 research-discussion 的 `zoo/lean/review/solved-blocked.md`、`review/statement.md`、`review/upstream.md` 与 `screen/upstream.md`。初查时缺少的 `screen/core.md` 已于 02:56 补读，该轮覆盖 #102、#62、#61，未专门核对 #96。检索公开索引、题名、arXiv 号、模块名及专业文献，未定位到已覆盖锁定 #96 的完整 Lean 解答或相同全部约定的外部数学解答。查重范围有限，不能据此判定首创。下列版本均由 `git ls-remote` 对照默认分支 HEAD。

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
