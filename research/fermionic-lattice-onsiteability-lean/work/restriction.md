# 盘限制的解释与核对

## Source

[Atlas 题源](../input/atlas/source/entry.md) 先约束输入是一族固定周期的有限深偶门电路，再要求盘限制具有统一局域性，在深处与原作用一致，在远处恒等。它还要求使用两份来源的截断和指标演算。

* [Chavda–Kobayashi §5.1](../input/manuscript/input/arxiv-2608.12455v3/source/draft.tex) 第 528 行允许截断因边界一维费米 QCA 改变。第 539–549 行在边界缺陷有电路代表后才截到区间。Atlas 禁止用该处叠加逆有理指标的办法满足条件。
* [Shirley–Zhang–Ji–Levin](../input/manuscript/input/arxiv-2507.21267v1/source/main.tex) 第 134、151、170 行分别说明限制的局域含义、来自原电路的存在性、用边界 QCA 改变限制的自由。后一操作可以改变单个限制的输运指标。
* [原稿的必要性说明](../input/manuscript/work/necessity-route.md) 明确区分原系统、辅助系统和留在边带中的有限矩阵因子。原稿充分性部分还用到了面限制的传播界。后续调用面限制时应说明具体需要的是传播界还是盘上的电路分解。

## Correction

第一版 `d62b5d0` 把盘上的具体选择也要求为给定盘寄存器上的电路。来源对限制的定义是严格局域作用。若直接禁止边界 QCA 改动，则可能丢失本来允许的余边界变换。`8c45322` 在 `Restriction.Agrees` 将 `Implemented` 换成 [DiskQCA](../output/Onsiteability/Propagation.lean) 并保留电路足以满足它的单独引理。该修订不改变输入、稳定化或缺陷和区间的电路要求。

* `Supported R u` 要求 u 是某个有限矩阵区域内的偶酉，并固定 R 以外的**全部**有限局域代数。有限性排除了仅在某个无限尾部扇区上取相位的算符。这里的操作支撑与局域子代数成员关系之间的比较可以独立核验。
* `Spreads` 测试每个实际格点的完整代数，并要求输出属于有限半径内某个具体的星子代数。正逆都测，半径不依赖盘大小。对多个格点的结论按生成元延伸。未使用寄存器上的作用必须为恒等。
* 只在边带开放有界矩阵扩充。盘的中心元对应实际可用的全部寄存器的宇称。未使用的表示空间只作忠实表示用，不能贡献新的对称作用。四层测试仍针对同一盘算符、同一边界缺陷和相应区间电路。

## Scope of the two versions

[盘级双向](../output/Onsiteability/AtlasResult.lean)对应 `8c45322` 的题面。旧稿要求直接给盘电路。按 [diskQCA_of_circuit](../output/Onsiteability/Propagation.lean) 这足以给出现稿的传播条件。现稿的必要性证明将保留块上的真表示除去内部辅助作用，转移的是双向传播界，不从商的支撑推断它有仅用所余寄存器的盘电路。两版均在盘层允许有界的边带矩阵因子，均对实际活动寄存器使用完整宇称。不能将现稿的必要性倒推给旧稿。旧稿也不同于全程禁止盘辅助因子的 `Bare`。

[时点推论](../output/Onsiteability/TimingResult.lean)给出先检验原缺陷、再以完整宇称扩充的两种 `After` 和原生 `Bare` 的一般充分性。旁观扩充 `Late` 只用已选截面满足 `∀ g h, omega s g h = 1` 的情形。没有由盘级等价推出这些候选的必要性。[独立核验](check/timing-result-audit.log)。

## Necessity argument

The torus used for a disk may depend on that disk. The patch theorem provides one threshold for the full matrix algebra of its core. Taking the maximum over the finite group lets one use a single torus and a single onsite conjugator there. This supplies an alternative to the compactness argument in the manuscript.

Retain exactly those blocks lying inside the disk. Truncate the conjugator to those blocks and conjugate the product of their target representations back. The resulting representation V is genuine and has the parity of the enlarged retained set. On the core, its action agrees with the original torus operator times the ancillary product. In particular, on the algebra T of auxiliary factors anchored in the core, conjugation by V agrees with conjugation by their honest subproduct Z. The quotient Y(g) = Z(g)⁻¹ V(g) fixes every element of T. Thus Y(g) commutes with every Z(h), which proves the group law for Y without assuming that V(g) and Z(h) commute. The equality at p cancels the parity of T exactly. On the remaining active algebra the adjoint action of Y agrees with that of V, so the propagation estimates transfer unchanged. Only collar factors remain. The section of Y now gives identity multiplication defects, hence one common family of trivial representatives through the last phase test.

The Lean scope of each assertion is tracked separately in [STATE](STATE.md). The argument uses neither a thermodynamic state nor a non-onsite auxiliary symmetry.
