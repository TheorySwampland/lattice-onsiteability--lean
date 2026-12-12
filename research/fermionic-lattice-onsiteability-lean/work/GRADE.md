# 分次盘接续

**已完成。** 下文保留当时的方案。[一般双向](../output/Onsiteability/AtlasResult.lean)、[同盘匹配](../output/Onsiteability/MatchedResult.lean)和[核验索引](Verification.md)给出实际结果。

从 ea9f830 的 `Face.Setup.InstalledTail.sufficient_of_grade` 只需给出 `GradeDisks`。下述为方案，已编范围以 STATE 的专项为准。

1. 用 `pattern_readout` 在整个环面的三号标签槽设分配投影 P。在原 `recorded` 网内，固定列的物理算符只在 `balanced` 的互不相交 `zones` 作用。用 `BlockAction` 记录逐列分布，0 分布子群下的电路要逐门成立。基准作用为 `L.T g * p.action g`，第一、二控制后相对算符的列为 `L.residue g z`。
2. 式 (2) 和 (4) 都先右除相应的受控 Majorana 边门词。余项每列每块次数零。用一个通用引理调度此余项 E。重置一处标签的酉之商正是 E 与单点标签平移的交换子在该列上的值；按着色顺序用有限个已重置位置作共轭，得到真正局域的逐点差分门。全体乘积望远镜消去，余下固定背景用 `BlockAction.even_blocks`。E 在某区域支撑时，区域外的重置门恒等。依此兼顾全盘与边带，不略去重排标量。
3. 全体积 (2) 截到内缩盘。按 `Plaquette.edge` 取边，按内盘截 0 分布电路。保留大盘真表示；计算时补回盘外真表示，让全体标签都移动。缺陷完整宇称抵消。用 `defect_current` 和有限投影把 (3) 接到 (4)，用 `Round.*` 处理弧窗。三段乘积的次数用逐列共轭不变性，长弧用 `east`，与标量的 `rightHalf` 横差一格。
4. `Packing` 将实际门表搬至单设备，`TestFrame` 与 `sector_reading` 产生物理检验。可将外部真表示也并入 `GradeDisks` 允许的 Z，把 w 再乘解包酉。左区取容纳原帽像且不切开 zones 的区域，右区与之分离。读数用 `GradeRead`，最后回填一般等价。

## 数量界和装配次序

`Setup.relative` 在 recorded 网用两段控制 W，参考 `L.target p`。先选 n,d 和统一规则半径 a，再定 `s=relativeCost n m`，`j=diskCost n a d s`，`k=wordCost n a d`。E 截于 A=D.core ζ，边门须在 A 内，τ 取 `Round.pad w`，ρ≥τ+j，`Wired.crop` 在 D.core (margin ρ) 一致。`relative_belt` 的误差支撑于 A 去掉 D.core (defectReach (margin ρ) (j*j))，传播 3*j*j。再右除三个扇区门词，传播 r'=3*j*j+3*k*k。取 ζ≥2*(r'+2*(2*n*d))，w≥2*n*d+gradeWidth n a d+ζ，选 D=Round.disk (2*n*d) ℓ w。把零次数余量交给 `Profile.neutral`，门限于真实盘带 S，宽度覆盖上述内区深度及 r' 的邻域。体积在所有开销和盘后选，使每个着色周期整除 L。

中性门表按角坐标拆 Q₀ P₀ H₀，分别为西、东南、东北。仿 ConeSplit 加逐门 Neutral。乘以对应边词 Q P H 时将 P₀ 改为 Q⁻¹ P₀ Q，H₀ 改为 (QP)⁻¹ H₀ (QP)。用 `Implemented.restrict_change` 和 `Cut.patch_sector`，次数由 `Profile.by_action` 保持。以完整标签环面上的 T 做参考，除测量外可直接和其盘内限制用 AgreesOn 比较。
