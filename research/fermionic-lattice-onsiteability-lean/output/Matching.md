# Disk comparison · 原盘匹配

## Endpoint degree · 左端次数

[Match (1)–(5)](../input/supplement/match.md#次数的算符实现) uses unit faces indexed by their upper right vertices. [PlaquetteMask](Onsiteability/PlaquetteMask.lean) retains an edge if either incident face is present. Subtracting the curl of the masked face field from the masked curl leaves only the exterior neighbor’s coefficient. The full boundaries agree because the divergence of the curl is zero.

[EastBoundary](Onsiteability/EastBoundary.lean) cuts the edge field by the half-plane $v_1\ge0$. At a constant value $z$ the only nonzero divergence lies where the half-plane cut crosses the mask boundary. If column zero is the integer interval $[l,h]$, the lower point $(-1,l-1)$ carries $z$ and the upper point $(-1,h)$ carries $-z$. This is proved in arbitrary additive coefficients and for the round mask $v_1^2+v_2^2\le n^2$. It uses no traversal order outside that column.

[CurrentMap](Onsiteability/CurrentMap.lean) and [DegreeCurrent](Onsiteability/DegreeCurrent.lean) sample the actual blocked cochains with the spatial shifts used by the controls. The defect and associator expressions give (3) and (5) as equalities of functions. [CapScore](Onsiteability/CapScore.lean) sums over any finite cap containing the lower point and excluding the upper point. A column with output labels $x$ uses the input $(gh)^{-1}x$ for the two-cochain. The order of the four factors in (45) gives the negative of the additive coboundary, which agrees with it in coefficients modulo two.

[ColumnGrade](Onsiteability/ColumnGrade.lean) and [GradeAssociator](Onsiteability/GradeAssociator.lean) compute parity of the actual operator on moving columns. The disk’s own input degree cancels in the conjugation. [GradeTest](Onsiteability/GradeTest.lean) uses *all* projections and their sum to obtain one operator equality. [MeasuredGrade](Onsiteability/MeasuredGrade.lean) invokes the previously proved comparison of physical disks.

[专项 37 项](../work/check/measured-grade-audit.log)打印了输入条件和公理。`Vanishing.measured_grade` 是条件引理。它需要在任意要求的尺度以上，找到一套合法盘、边带电路和长弧因子，使同一分辨率上的盘酉逐列齐次，区间酉保持标签且次数等于上述截断边场的帽内总和。它不预设结合子次数、强类消失或不同盘的见证相同。数字圆盘的格点恒等式已证，题面物理圆盘上的这套构造及其角坐标、传播和支撑界仍待证。

## Oriented scalar arc · 标量层与有向长弧

[Match (6)–(7)](../input/supplement/match.md#标量的圆盘计算) starts from an ordinary lift of the scalar density. [ScalarBlocking](Onsiteability/ScalarBlocking.lean) removes both constant weak terms by a group sum and a block of side $|B|$. It retains the original third cochain $c$ and therefore its fourth coboundary. The primitive for this weak correction uses no division in the circle group.

[ScalarFlux](Onsiteability/ScalarFlux.lean), [ScalarArc](Onsiteability/ScalarArc.lean) and [RimSum](Onsiteability/RimSum.lean) implement the oriented sum. For each axis $p$ the positive terms occupy $(M+p)\setminus M$ and the negative terms occupy $M\setminus(M+p)$. Cutting by $v_1>0$ leaves a telescoping difference along column zero. If that column is $[l,l+n)$, its two sampled values are at $(1,l)$ and $(1,l+n)$. The order in (45) reverses this difference. [ArcAssociator](Onsiteability/ArcAssociator.lean) accordingly reads the lower endpoint with a minus sign on the input $(ghk)^{-1}y$.

[LabelDiagonal](Onsiteability/LabelDiagonal.lean) and [DiagonalDelta](Onsiteability/DiagonalDelta.lean) use a single resolution of the identity. With the interval and its actual first part diagonal on that resolution, (60) gives the identity. [FourScore](Onsiteability/FourScore.lean) computes (57) as the phase of $-\kappa_4$. [ScalarColumns](Onsiteability/ScalarColumns.lean) also checks both endpoint supports and evenness as explicit premises. The comparison gives $-\kappa_4+T_\omega(\chi)=\delta z$ in additive notation. Negating the equality supplies the required primitive for $\kappa_4-T_\omega(\chi)$. The same closed $\chi$ is used throughout.

[MeasuredScalar](Onsiteability/MeasuredScalar.lean) 和 [ColumnReduction](Onsiteability/ColumnReduction.lean) 将两种逐列检验连回同一个 `Vanishing` 和同一套装配。第一次的结论允许做次数修正，随后提取的实际密度才进入第二次检验。两次比较可以用不同的盘。每次都要求先固定统一余量，再选足够大的盘、边带和实际区间分解。参见[专项 37 项](../work/check/measured-scalar-audit.log)。这是条件充分性。物理盘上的局域截断、真实电路、边帽和基变换仍需构造。共轭前在某个块帽内的齐次性也不能直接当作共轭后在题面帽内的齐次性。
