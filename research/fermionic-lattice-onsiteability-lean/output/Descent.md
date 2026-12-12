# Vertex descent · 顶点次数下降

## From the physical rule · 从物理顶点原型到强三类

[VertexClass](Onsiteability/VertexClass.lean) starts with the same disk data as the [uniform vertex construction](Grid.md#uniform-vertex--跨体积顶点原型). It retains all the original operators in the conclusion. The [audit](../work/check/vertex-class-audit.log) prints the exact hypotheses, the extracted class and the conditional primitive.

[VertexDensity](Onsiteability/VertexDensity.lean) evaluates the four-label tuple at $0,e_y,e_x,e_x+e_y$. Let $V$ be the selected table and $\epsilon_g$ its degree. The right-action cochain on **input** configurations is
$$
d_g(x)=\epsilon_g(g\cdot x).
$$
The projective action on each vertex gives $d_{gh}(x)=d_g(h\cdot x)+d_h(x)$. [VertexDescent](Onsiteability/VertexDescent.lean) uses the verified product of the degrees in every actual torus to obtain the zero total of $d_g$ for every periodic input, including configurations meeting the seam.

The [spatial lift](Onsiteability/Degree.lean) gives a constant three-cocycle. Its vanishing test is independent of the lift for the given density. The [primitive](Onsiteability/DegreePrimitive.lean) under that test gives two finite-coordinate edge controls after blocking by the group order.

[下降补稿式 (1)–(3)](../input/supplement/descent.md#强类与分块)在这里使用输入标签。左模上链与本工程右作用约定之间的换元在一次上链处已显式完成。三上闭链取自当前的顶点表。**仍需把该类与原盘见证匹配**，才能由题设的偶结合子推出强三类消失。这里未把消失判据当作原题新前提。
