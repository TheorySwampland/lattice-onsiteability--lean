# Atlas 96 · atlas-96 · 圆盘下降

* **目标**　判定 [#96 原题](../../problem.md) 的精确周期、全分次代数、允许逐点辅助真表示的双向命题。
* **路线**　以圆盘切口确定方形面的完整输运修正，化归到周期顶点作用，再在实际圆盘上比较奇偶与标量下降，最后用定序的 Majorana 偶电路实现相容的标量修正。
* **状态**　2026-12-11 晚开始（PST，UTC 2026-12-12）。本端给出[分约定的完整纸面证明](proof.md)，包括反例和更强的正密度定理。待人工核准，未作 Lean 形式化，未改控制面登记。
* **一句话结论**　按先在原格点算缺陷、再诚实扩充电路的保守读法，充分性成立，零模式反例否定一般必要性，若允许从盘提升起扩充边带或要求每周期胞至少一个复费米模式，则双向成立。

## 判定

$\mathsf S$ 表示原文的稳定逐点化。按 [Atlas 上游 a722fedb](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/96-fermionic-lattice-onsiteability.md) 第 28、63–78 行，普通稳定化明确提到的对象是边界电路代表。原文没有明写可在选盘提升时提前加费米寄存器，也没有排除原来零个费米模式。以下分开判定。查重和文字证据见 [source.md](source.md)。

| 检验 | 检验通过推出 $\mathsf S$ | $\mathsf S$ 推出检验通过 |
| --- | --- | --- |
| 原盘算出缺陷后，才以完整宇称和逐点真表示补位，$\mathsf Z_{\rm late}$ | 成立 | 一般不成立。[七量子位反例](wall.md) 只用玻色原格点 |
| 盘提升时可在边带补矩阵，盘本身只需有界双向传播，$\mathsf Z_{\rm col}$ | 成立 | 成立，对应 `37c54d6` 的盘级约定 |
| 提前开放边带矩阵，但盘本身须在该系统上用统一偶电路实现 | 成立 | 与第一行相同 |
| 每周期胞至少一复费米模式，检验全程不添矩阵，盘本身也用偶电路 | 成立 | [成立](native.md)，因而此输入范围的前三行也等价 |
| 区间后加费米矩阵只作旁观因子，旧盘共轭补恒等且宇称不覆盖它们，$\mathsf Z_{\rm sp}$ | [不成立](spectator.md)，每点有费米模式仍可失败 | 零模式时仍有第一行反例 |

末行单列一种不完整分次的操作，不把它与原题对物理辅助输入的诚实表示要求混同。[order.md](order.md) 给出精确的区别。第一行等价于 $\mathsf S$ 加上原生输运可实现性 $J_0$，后者在零模式时只需看唯一指标修正表是否全为有理数。[criterion.md](criterion.md) 把 $\mathsf S$ 化为三个依次执行的有限检验，无须先找到存在量词中的整族见证。

## 证明入口

从 [proof.md](proof.md) 的定理与六步依赖进入。只核对保守读法的反例时，[wall.md](wall.md) 使用下表前三行，不依赖后面三行或一般充分性。

| 步骤 | 证明和需要核对的等式 |
| --- | --- |
| 有限边 | [cut.md](cut.md) 式 (1)–(5) 给支撑代数及重叠，式 (7)–(10) 给双副本局部化及偶门正规形。 |
| 圆盘到周期面 | [face.md](face.md) 式 (3)–(7) 仅转移完整指标表，式 (9)–(12) 处理非分裂中心元、相离顶点和奇实现子。 |
| 有限支撑 | [descent.md](descent.md) 从周期密度消去弱项、修正次数、保留每个环面上的标量。 |
| 同盘比较 | [pentagon.md](pentagon.md) 式 (9)–(16) 用左右偶箭头保持式 (60) 的精确取法。[comparison.md](comparison.md) 式 (4)–(7) 以独立正则因子处理两个奇端点。 |
| 实际圆盘 | [match.md](match.md) 式 (4) 造实际边带偶电路，式 (5) 读整个标签空间的左端次数，式 (6)–(7) 读出 $-[\kappa_4]$。 |
| 费米修正 | [texture.md](texture.md) 式 (5)–(7) 从平方格 Clifford 门次序直接给出 $T_\omega[\chi]=\frac12[\chi\smile\chi+\omega\smile\chi]$，与比较所得同类。 |

## 证据与复用

本端为 **atlas-96**，与 t15w 的 Lean 和 t16n 的论文分开。下列工作均按只读证据使用。

* 本机旧单元 `Topic/lattice-onsiteability/research/fermionic-lattice-onsiteability/` 的 [70cb5d3](https://github.com/ACACIA0047/lattice-onsiteability/tree/70cb5d33a3f1449119fd098a38658087bbb59876/research/fermionic-lattice-onsiteability) 提供正则辅助、面标签、局域散度与有限体积相位提升思路。`research-task/problem/fermionic-onsiteability-96/status.toml` 的原 Proof 登记未作前提。
* `research-discussion/zoo/lean/review/onsite-update.md` 初审指出共同宇称、边界几何和四层相容问题。[37c54d6](https://github.com/ACACIA0047/lattice-onsiteability--lean/tree/37c54d62f5ff21c66547c7eb8ddb7257e325e787/research/fermionic-lattice-onsiteability-lean) 的有限环面必要性在 [proof.md](proof.md) 重述。补审记录及本端增量见 [source.md](source.md)。
* [t16n 的独立稿](https://github.com/ACACIA0047/lattice-onsiteability/tree/35bff4b5c928f6b83d2354a5f47a31084583ad02/sidecar/fermionic-onsiteability/article) 明取盘级扩充。两端独立得到 $C_4$ 拉回的分离，本端采用三价格七量子位实现。两种晚扩充互不蕴涵中的小群方向由 t16n 提示。旁观充分性反例及三对生成元的整数检测循环见 [spectator.md](spectator.md)。
* Lacia 使用 GPT-6.3-Astra persistent 子端。source 查重，cut、pentagon、texture 分别独立撰写同名引理。adversary、walltest、stokestest、nativecheck、squareclass 只读核查相位、分离、实际截断、原生模式及整数循环。主端负责各步连接、几何、下降、两个反例、精确分界和复算代码。各子端未作 Git 提交。

## 恢复和核验

所有路径均相对本目录。运行 `uv run --no-project python -B <文件名>`，无第三方依赖。以下为局部核验，不代替数学证明。

| 入口 | 检验 |
| --- | --- |
| [wall.py](wall.py) | 100 个构型的槽位电路、补集互逆、盘平方整数绕数。 |
| [pump.py](pump.py) | 16 个不同半径和中心的圆盘，四层带符号交换的内部恒等与单位净流。 |
| [word.py](word.py) | 五边形证明中非交换乘积的自由群消去，包括式 (9)–(12)、(15)–(16)。 |
| [phase.py](phase.py) | 96 组非交换非分裂构型，乱序 Clifford 乘积和两种逐链下降。 |
| [cycle.py](cycle.py) | 165 项和 48 项整四循环，任意二值二上链的形式配对。 |

首批提交为 `5a1b5977`（题源）、`0d4f3430`（分离）、`d4900c36`（相容计算）、`c862b7c7`（合成证明）、`bf6a0b10`（旁观反例）。以后以本目录的 Git 历史为准。剩余的解释问题是上游选择哪一种盘级稳定化，当前文字不足以用一项未声明的约定抹平表中差别。周期条件以外的一般格点猜想、连续反常判据及全题机器证明均不在本端结论内。
