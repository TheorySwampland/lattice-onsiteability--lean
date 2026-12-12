# 题源核定

2026-12-12 UTC。检索针对全分次、二维、有限群含非分裂中心扩张、精确周期电路和有限维逐点稳定化的**同一可兼容四层**候选。结论限于公开、可检索的记录。

## 版本

* 经 GitHub 核对，[Atlas 上游](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/96-fermionic-lattice-onsiteability.md) 的 HEAD 为 `a722fedb9ed234a86b93970e30ffcc32a6a0c9f5`。该文件在默认分支和本地 [problem.md](../../problem.md) 的 Git blob 均为 `02474c80f483b3f6eddd8abc3cad380285c42b2d`。本地清单的取材提交较早。
* [Chavda–Kobayashi](https://arxiv.org/abs/2608.12455) 最新为 v3（2026-09-26）。[§5](https://arxiv.org/html/2608.12455v3#S5) 的式 (41)、(45)、(49)、(57)、(60) 固定本文的符号。[§8 猜想 1](https://arxiv.org/html/2608.12455v3#S8) 仍未给出一般二维证明。§3 的充分性为一维空间且扩张分裂。§5.2 用逆指标作用消去有理层的计算技巧在本题不可用。
* [Shirley–Zhang–Ji–Levin](https://arxiv.org/abs/2507.21267) 仅见 v1。原文允许盘限制相差沿边界的 QCA。其反例说明省略有理层有风险。未从反例得出本题四层相容为零。[Kawagoe–Shirley](https://arxiv.org/abs/2507.07430) 最新为 v2，处理玻色四类和必要性。
* [Kwan–Long–Haah](https://arxiv.org/abs/2609.09317) 最新为 v2（2026-12-07）。[§5.5](https://arxiv.org/html/2609.09317v2#S5.SS5) 讨论一维拼接和指标乘法，[§6](https://arxiv.org/html/2609.09317v2#S6) 放宽局部维数条件。单个 QCA 的分类本身并未给出本题需要的共同群作用共轭。

## 后续著述和勘误

[INSPIRE 引文入口](https://inspirehep.net/literature/3190820) 以查询 `refersto:recid:3190820` 得四项。另用 `(refersto:recid:2944568 or refersto:recid:2955208) and date > 2026-08-01` 筛出 17 条两篇前序论文的后续记录。结合 arXiv 版本及题名、作者、onsiteable、onsiteability、fermionic anomaly 等检索，未找到改变本题结论的勘误或等效解答。

| 相关论文 | 与本题的区别 |
| --- | --- |
| [Kobayashi–Inamura–Shiozaki](https://arxiv.org/abs/2609.12042) | 非逐点对称和可逆相的相容性，例子允许指数衰减的准局域实现。 |
| [Crystalline Equivalence Principle for Anomalies](https://arxiv.org/abs/2611.15857) | 玻色反常和晶体等价。 |
| [Kawasumi–Tachikawa](https://arxiv.org/abs/2611.35862) | 一维空间的超融合范畴和连续反常。 |
| [Fermionic Villain model](https://arxiv.org/abs/2612.05797) | 特定模型的边界和试探对偶。 |
| [Symmetry Relocalization and Gauging of Lattice Dirac Fermions](https://arxiv.org/abs/2611.31366) | 空间非局域正则变换，未给出所有相容环面上的有界深度共轭。 |

## 机构和注册库

子端 source 在同日独立查询。三家官方域名按问题题名、论文编号及关键词没有命中解决原题的结果。邻近结果中，[OpenAI](https://openai.com/index/step-toward-defining-the-standard-model/) 对应 [Craig 论文](https://arxiv.org/abs/2610.09093)，研究四维欧氏格点手征费米子测度。[Anthropic](https://www.anthropic.com/research/claude-black-hole-physics) 所列为黑洞相变及模自举。[Google DeepMind](https://deepmind.google/blog/finding-faster-quantum-algorithms-with-agents-and-formal-verification/) 的该项工作为量子算法优化。

[Hexagon](https://hexagonmath.org/api/v1/works?limit=100) 3,335 个唯一条目，[Palomar](https://data.palomar-registry.org/api/v1/results) 第 2521 版 2,578 个唯一条目，按题名、摘要及可用元数据筛查。Palomar 还以 onsiteability、onsiteable、fermionic anomaly、fermionic symmetry、quantum cellular automata 查询索引。邻近的[有限环 CAR 条目](https://data.palomar-registry.org/entries/PALOMAR-2026-12-06-000014-v1.json)涉及高斯态噪声支撑。没有逐篇通读注册库全文，未命中不意味着不存在尚未收录的证明。

## 约定的文字边界

再次查询上游以 onsiteability 及 2608.12455 为关键词的议题和提交记录，未查到专门的澄清。[初筛](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/records/hep-th-broad-expansion-screening-2026-10-22.md) 和[准入审计](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/records/broad-expansion-admission-audit-2026-10-22.md) 都强调精确提升、辅助真表示、相容性和不得添加逆指标作用。它们未明确说允许在**选取盘提升**时就使用新费米矩阵，亦未明说这一点被禁止。

本机锁定的题源源码均在 `Topic/lattice-onsiteability/research/fermionic-lattice-onsiteability/input/`。CK v3 的 `draft.tex` 第 499–530 行允许边界 FQCA 改变截断，第 565–581、655–663 行须结合完整区间恒等式辨认上标。SZJL v1 的 `main.tex` 第 134、151、159、170 行分别说明盘限制按 QCA 理解、截断提供存在性、边带 QCA 电路等价中的稳定化和选择盘时的边界 QCA 自由。它们没有专门处理原格点零模式而要改变完善前输运的情况。

`research-discussion/zoo/lean/review/onsite-update.md` 的后续补审（读到的 SHA-256 为 `4d2cd4db0653ce8099211e81f2f8ae090a55f1e1ea7fde4b7c91a4fcea307077`）第 108 行起区分两种稳定化次序，并给出原胞有模式时借用外带和补充玻色寄存器的办法。本端 [native.md](native.md) 的二维移位实现与端点校准不需要添加玻色寄存器。题面各操作版本的关系和可核验的分离见 [proof.md](proof.md)。

补审进一步更新至第 157 行起的 `Scope after revision`（本次读取 SHA-256 为 `eec458bddeadcdb05a5ee13fcb6dd57af58248e9e400bf34b695ff0378bccca7`）。它核对了 `d4900c36` 和 `c862b7c7` 的三处补证，未报告新的阻断性错误，建议核准前保留 Partial，并将先计算原盘缺陷的读法列为保守首选。该轮没有审查后来加入的旁观反例。初审读取的 SHA-256 为 `b568fd13b34cd9f74069960e2c1d018bdf0a86b57559f41bef11847f5f49eda2`。

本端在 `c862b7c7` 用三价槽位和路径翻号实现原生模式的输运。现版 [native.md](native.md) 用 [FPPV 型四步交换](https://arxiv.org/pdf/1703.07360#page=3) 简化了这一步，直接列出两个槽的有符号轨迹，原论证可由提交历史复现。原生无检验辅助结论不变。[spectator.md](spectator.md) 的有限群构造受 [Benson 的单对生成元思路](https://mathoverflow.net/questions/498707/cup-square-obstructions-via-j-hkg-mathbbf-2-to-hkg-mathbbc/498724) 启发，所用非零性是三对版本的直接整数链证明。
