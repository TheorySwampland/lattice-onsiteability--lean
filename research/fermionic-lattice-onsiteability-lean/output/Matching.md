# Disk comparison · 原盘匹配

## Endpoint degree · 左端次数

[Match (1)–(5)](../input/supplement/match.md#次数的算符实现) uses unit faces indexed by their upper right vertices. [PlaquetteMask](Onsiteability/PlaquetteMask.lean) retains an edge if either incident face is present. Subtracting the curl of the masked face field from the masked curl leaves only the exterior neighbor’s coefficient. The full boundaries agree because the divergence of the curl is zero.

[EastBoundary](Onsiteability/EastBoundary.lean) cuts the edge field by the half-plane $v_1\ge0$. At a constant value $z$ the only nonzero divergence lies where the half-plane cut crosses the mask boundary. If column zero is the integer interval $[l,h]$, the lower point $(-1,l-1)$ carries $z$ and the upper point $(-1,h)$ carries $-z$. This is proved in arbitrary additive coefficients and for the round mask $v_1^2+v_2^2\le n^2$. It uses no traversal order outside that column.

[CurrentMap](Onsiteability/CurrentMap.lean) and [DegreeCurrent](Onsiteability/DegreeCurrent.lean) sample the actual blocked cochains with the spatial shifts used by the controls. The defect and associator expressions give (3) and (5) as equalities of functions. [CapScore](Onsiteability/CapScore.lean) sums over any finite cap containing the lower point and excluding the upper point. A column with output labels $x$ uses the input $(gh)^{-1}x$ for the two-cochain. The order of the four factors in (45) gives the negative of the additive coboundary, which agrees with it in coefficients modulo two.

[ColumnGrade](Onsiteability/ColumnGrade.lean) and [GradeAssociator](Onsiteability/GradeAssociator.lean) compute parity of the actual operator on moving columns. The disk’s own input degree cancels in the conjugation. [GradeTest](Onsiteability/GradeTest.lean) uses *all* projections and their sum to obtain one operator equality. [MeasuredGrade](Onsiteability/MeasuredGrade.lean) invokes the previously proved comparison of physical disks.

[专项 37 项](../work/check/measured-grade-audit.log)打印了输入条件和公理。`Vanishing.measured_grade` 是条件引理。它需要在任意要求的尺度以上，找到一套合法盘、边带电路和长弧因子，使同一分辨率上的盘酉逐列齐次，区间酉保持标签且次数等于上述截断边场的帽内总和。它不预设结合子次数、强类消失或不同盘的见证相同。数字圆盘的格点恒等式已证，题面物理圆盘上的这套构造及其角坐标、传播和支撑界仍待证。
