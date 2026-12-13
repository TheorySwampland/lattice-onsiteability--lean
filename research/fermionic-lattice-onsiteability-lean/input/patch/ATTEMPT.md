# Atlas 96 · atlas-96 · 圆盘下降

* **目标**　判定[原题](../../problem.md)的精确周期、全分次代数、允许的逐点稳定化下的双向命题。
* **路线**　用同一圆盘内的完整输运指标确定正方形面所需的边界修正。用相离的面和均匀有限边电路把作用化为顶点问题。再在圆盘内比较奇偶与标量下降，保留式 (60) 的固定取法。
* **状态**　2026-12-11 晚（PST，UTC 2026-12-12）开始。已核原题和公开来源，正在证明充分性。初始登记的 Proof 不作推理依据。
* **一句话结论**　目前没有查到覆盖此精确候选的公开解答，旧证明中盘、边和相容选择的连接需要补证。

## 范围

本端为 **atlas-96**，与 t15w 的 Lean 单元和 t16n 的独立稿件分开。本目录只负责数学论证。主端 Lacia 负责综合与核验，使用 GPT-6.3-Astra persistent 子端分别查重（source，只读）、研究局域指标（cut）、偶端点比较（pentagon）和费米修正电路（texture）。各子端的草稿在接入主证明前单独审定。

查重与版本见 [source.md](source.md)。读者可据下列位置追溯基线。

* 原单元在本机 `Topic/lattice-onsiteability/research/fermionic-lattice-onsiteability/`，下称旧稿。基线为 [70cb5d3](https://github.com/ACACIA0047/lattice-onsiteability/tree/70cb5d33a3f1449119fd098a38658087bbb59876/research/fermionic-lattice-onsiteability)。沿用其正规表示辅助因子、面标签、局域空间散度、标量相位提取及相位密度提升思路。
* 审阅为 `research-discussion/zoo/lean/review/onsite-update.md`，本轮读取的 SHA-256 为 `b568fd13b34cd9f74069960e2c1d018bdf0a86b57559f41bef11847f5f49eda2`。特别保留非分裂扩张下直接补恒等会改变乘法缺陷的检验。
* [37c54d6](https://github.com/ACACIA0047/lattice-onsiteability--lean/tree/37c54d62f5ff21c66547c7eb8ddb7257e325e787/research/fermionic-lattice-onsiteability-lean) 的有限环面必要性及其盘级解释可复用。本端没有重编 Lean。盘允许的普通稳定化与物理输入中新增的逐点真表示须逐次区别。
* `research-task/problem/fermionic-onsiteability-96/status.toml` 为原登记。本端不修改它，也不借用任何其它题目的内容。

## 恢复

先读本入口和 [source.md](source.md)，再看本目录各分支的实际证明。关键问题是指标的局域化、顶点奇偶在有控制寄存器时的下降、端点余链变化和同一个固定周期。未逐一闭合前，不把四层分别消失当作充分性。
