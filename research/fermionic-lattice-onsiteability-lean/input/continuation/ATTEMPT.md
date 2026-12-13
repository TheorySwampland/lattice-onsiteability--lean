# Atlas 96 · atlas-96 · 圆盘下降

* **目标**　判定[原题](../../problem.md)的精确周期、全分次代数、允许的逐点稳定化下的双向命题。
* **路线**　用同一圆盘内的完整输运指标确定正方形面所需的边界修正。用相离的面和均匀有限边电路把作用化为顶点问题。再在圆盘内比较奇偶与标量下降，保留式 (60) 的固定取法。
* **状态**　2026-12-11 晚（PST，UTC 2026-12-12）开始。已给出[主定理和证明](proof.md)、[严格分离反例](wall.md)和[原生费米模式加强版](native.md)。为独立纸面论证，未编译 Lean，未更改原登记。
* **一句话结论**　在一致完整分次下充分性成立。盘级边带可扩充时等价，若原系统零模式且先算盘缺陷才允许添费米矩阵则必要性可失败，有任一原生模式的周期胞则连无扩充盘电路版也等价。若把后加费米矩阵作为旧盘宇称不覆盖的旁观因子，充分性也会失败。

## 范围

本端为 **atlas-96**，与 t15w 的 Lean 单元和 t16n 的独立稿件分开。本目录只负责数学论证。主端 Lacia 负责综合与核验，使用 GPT-6.3-Astra persistent 子端分别查重（source，只读）、研究局域指标（cut）、偶端点比较（pentagon）和费米修正电路（texture）。另有 adversary、walltest、stokestest 分别针对非交换传送与符号、分离例、实际圆盘下降作只读挑错。

查重与版本见 [source.md](source.md)。读者可据下列位置追溯基线。

* 原单元在本机 `Topic/lattice-onsiteability/research/fermionic-lattice-onsiteability/`，下称旧稿。基线为 [70cb5d3](https://github.com/ACACIA0047/lattice-onsiteability/tree/70cb5d33a3f1449119fd098a38658087bbb59876/research/fermionic-lattice-onsiteability)。沿用其正规表示辅助因子、面标签、局域空间散度、标量相位提取及相位密度提升思路。
* 审阅为 `research-discussion/zoo/lean/review/onsite-update.md`，本轮读取的 SHA-256 为 `b568fd13b34cd9f74069960e2c1d018bdf0a86b57559f41bef11847f5f49eda2`。特别保留非分裂扩张下直接补恒等会改变乘法缺陷的检验。
* [37c54d6](https://github.com/ACACIA0047/lattice-onsiteability--lean/tree/37c54d62f5ff21c66547c7eb8ddb7257e325e787/research/fermionic-lattice-onsiteability-lean) 的有限环面必要性及其盘级解释可复用。本端没有重编 Lean。盘允许的普通稳定化与物理输入中新增的逐点真表示须逐次区别。
* `research-task/problem/fermionic-onsiteability-96/status.toml` 为原登记。本端不修改它，也不借用任何其它题目的内容。

## 阶段结果

* [wall.md](wall.md) 给出严格分离。七个玻色量子位的周期电路沿 $C_4\to C_2$ 拉回，原盘指标要求正有理 $r$ 满足 $2r^2=1$。稳定逐点化证明仅用 [cut.md](cut.md)、[face.md](face.md) 和 [descent.md](descent.md)。小型可复算检验见 [wall.py](wall.py)。首批证据 `0d4f3430`。
* [t16n 的独立稿](https://github.com/ACACIA0047/lattice-onsiteability/tree/35bff4b5c928f6b83d2354a5f47a31084583ad02/sidecar/fermionic-onsiteability/article) 明取盘级扩充。与本端独立得到的相切转移、面提升、有限环面必要性方向一致。稳定化分离例由两端独立提出，本端采用三价格槽位实现。
* 本端用 [pentagon.md](pentagon.md) 的偶箭头计算跟踪式 (60)，用 [texture.md](texture.md) 的正方格门定序直接算实现类。[comparison.md](comparison.md) 与 [match.md](match.md) 现已接合两项，批次 `d4900c36`。

* [spectator.md](spectator.md) 单列不完整分次的边界。通过两个整数 bar 循环区分 $w^2/2$ 和所有 $T_\omega$ 像，得到非分裂正密度反例。[cycle.py](cycle.py) 复算整数边界并对任意二值上链作形式配对，未枚举全群。子端 squareclass 独立核了三对生成元的整循环，nativecheck 挑错后增加整圈同时调整。

## 恢复

从 [proof.md](proof.md) 读定理、量词和六步依赖，按各步链接进入证明。先判明盘级矩阵使用时点与整个边带的分次，再应用相应方向。若只需核定零模式的分离，读 [wall.md](wall.md) 即可按需回溯有限边和次数下降，完全绕开端点代数。关于原文读法的证据见 [source.md](source.md)。
