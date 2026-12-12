# 若区间的额外费米矩阵不受盘宇称分次，充分性也会失败

**条件性的反例。** 本节单独处理一种可能的逐字操作。先在原格点选盘提升 $U_D(g)$，以原盘宇称计算原缺陷。之后给每个边带缺陷 $\Omega$ 添普通恒等矩阵，做 $\Omega\widehat\otimes1$ 的偶电路代表、区间和端点。计算式 (45)、(57)、(60) 时将盘截面共轭在新矩阵上延拓为恒等，即使用 $f_g\widehat\otimes{\rm id}$，**不**用新因子的真表示截面补盘提升。记此检验为 $\mathsf Z_{\rm sp}$。新矩阵只参与计算，不给物理输入添加任何对称作用。以下构造有

$$
\mathsf Z_{\rm sp}(\alpha)\quad\text{且}\quad \neg\mathsf S(U)
\tag{S}
$$

的精确周期作用，原来**每点就有一个复费米模式**。式 (60) 在所给分解上直接计算，所得差支撑和四标量检验均通过。若把检验用的额外费米子也计入有效盘宇称并要求完整的盘乘子关系，本节的操作不被允许。因而 (S) 不反驳 [proof.md](proof.md) 的完整分次结论。

## 两个整循环检测到的差

写 $\iota:\mathbb F_2\to\mathbb T$ 为 $\iota(1)=1/2$。我们需要一个有限群 $G$ 和两条归一化二上闭链 $w,\omega$，使

$$
\sigma=\iota_*[w\smile w]\notin
\operatorname{im}\bigl(T_\omega:H^2(G,\mathbb F_2)\to H^4(G,\mathbb T)\bigr),
\qquad T_\omega[b]=\iota_*[b\smile b+\omega\smile b].
\tag{1}
$$

构造受到 [D. Benson 在 MathOverflow 对杯平方问题的答复](https://mathoverflow.net/questions/498707/cup-square-obstructions-via-j-hkg-mathbbf-2-to-hkg-mathbbc/498724) 中中心扩张思路的启发。下面改用三对生成元并直接写出整系数检测循环，不以该答复中的单对算例或谱序列断言为前提。

取 $G$ 的元素为 $(a,b,c)\in C_4^3\times C_4^3\times C_2$，乘法为

$$
(a,b,c)(a',b',c')=(a+a',b+b',c+c'+a\cdot b'\bmod 2).
$$

末项是双线性中心乘子。以 $x_i,y_i$ 表示 $a,b$ 的第 $i$ 个单位生成元，$z=(0,0,1)$。于是 $x_i y_i=z y_i x_i$，不同编号的对彼此交换，$z$ 中心且阶二。将最后一坐标改为模四，保持同一乘法，得到 $G$ 的中心二重覆盖。取 $c=0,1$ 的截面，得到闭二上链

$$
w((a,b,c),(a',b',c'))=\left\lfloor\frac{c+c'+a\cdot b'}2\right\rfloor\bmod 2 .
$$

特别地 $w(z,z)=1$。另取

$$
\omega((a,b,c),(a',b',c'))=a_2 a'_3\bmod 2.
$$

它是两个模二坐标特征标的杯积。取 $G_f=C_2\times_\omega G$，$p$ 是核的生成元。$x_2,x_3$ 交换但其提升不交换，故这个用于物理群的扩张不分裂。不要将它与定义 $w$ 所用的覆盖混同。

采用平凡系数、非齐次、归一化整数 bar 复形，边界从首项删去开始交替相加，中项合并相邻两元。凡两条链所用的两个子群彼此交换，令 $\times$ 表示带符号的 shuffle 积后映入 $G$。有
$\partial(A\times B)=\partial A\times B+(-1)^{\deg A}A\times\partial B$，
因为相邻异组字母合并的项在交换次序后取反号相消，其余是各组边界。交换两个因子给 Koszul 符号。

记 $L_j=[z|\cdots|z]$（$j$ 项），并设

$$
B_i=[y_i|x_i]-[x_i|y_i]+[z|y_i x_i].
$$

于是 $\partial B_i=L_1$，$\partial L_2=2L_1$，$\partial L_4=2L_3$，且 $L_1\times L_2=(1-1+1)L_3=L_3$。定义

$$
T=B_1\times L_2-B_1\times B_2-B_1\times B_3+B_2\times B_3,\qquad Z=L_4-2T.
$$

每一项都在彼此交换的子群上作积。取边界时，第一项给 $L_3+2 B_1\times L_1$，后三项正好给 $-2 B_1\times L_1$。所以 $\partial Z=0$。再令

$$
C=2B_1-L_2,\qquad E=[x_2|x_3]-[x_3|x_2],\qquad Q=C\times E .
$$

两条二链均闭，所用子群交换，所以 $Q$ 也是整四循环。

对任意二上链 $d$，在模二配对中 $Z$ 可用 $L_4$ 代替，$Q$ 可用 $L_2\times E$ 代替。后者是两个 $z$ 与 $x_2,x_3$ 的十二个排列，每个只出现一次。按首尾两对互换，两两配对且无不动点。因此 $\langle d\smile d,Q\rangle=0$。而 $\omega\smile d$ 在其中只有 $[x_2|x_3|z|z]$ 一项可能非零，且 $\omega(z,z)=0$。得到

| $\mathbb T$ 值四类 | 在 $Z$ 上 | 在 $Q$ 上 |
| --- | --- | --- |
| $\iota_*[w\smile w]$ | $1/2$ | $0$ |
| $T_\omega[d]$，$d$ 闭 | $\iota(d(z,z))$ | $\iota(d(z,z))$ |

可取归一化 $d$，因为任意闭二上链的单位元常值能以常数一上链的上边界减去。杯积给出的类只依赖上同调类。上边界在两个整循环上都取零，表格证明 (1)。[cycle.py](cycle.py) 按整数稀疏链复算两个边界，并把每个 $d(g,h)$ 作为独立二值变量检验表格。运行 `uv run --no-project python -B cycle.py` 即可，不必展开全群的 bar 矩阵。

## 实际周期作用

每个格点取标签 $b_v\in G$ 和一个复费米占据数 $\eta_v$。用上述 $\omega$ 的分次正则表示

$$
R_v(p^\epsilon s(g))|b,\eta\rangle
  =(-1)^{\eta(\epsilon+\omega(g,b))}|gb,\eta\rangle .
$$

记 $R$ 为乘积。现在只用 [texture.md](texture.md) 的二元**标量公式**，其中取 $\chi=w$，去掉该文与 $\tau$ 有关的项。明确地，在标签场上令 $P=1+T_1,\ Q_0=1+T_2$（此处 $P$ 表示空间差分），

$$
t_g(v)=w(g,g^{-1}b_v),\qquad
a_i(v)=w(b_v,b_v^{-1}b_{v+e_i}),\qquad
d_g=(a_1+a_2)P Q_0t_g+(Pt_g)(Q_0t_g).
$$

所有运算在 $\mathbb F_2$ 中。取输入

$$
U_L(p^\epsilon s(g))=(-1)^{\sum_v d_g(v)} R(p^\epsilon s(g)).
\tag{2}
$$

密度门只读单位方格标签，按两坐标模二分层即可，有统一周期和有限深度。它们是偶门，输入同一周期规则适用于每个充分大的相容环面。按输出标签作用，$\delta t=w$、$g a_i=a_i+(1+T_i)t_g$。由 [texture.md](texture.md) 式 (4)、(7) 的前两项计算，逐链有

$$
\begin{aligned}
\delta d&=P A_1+Q_0 A_2,\quad
 A_1=t\smile Q_0t,\quad A_2=t\smile Pt,\\
\delta A_1&=Q_0 B,\qquad \delta A_2=P B,\quad B=w\smile t,\qquad
\delta B=w\smile w .
\end{aligned}
\tag{3}
$$

这些恒等式不含 $\omega$，因为 $R$ 对标签函数的共轭只有左移位。第一式在环面逐项平移相消，$d_1=0$（此处下标是群单位元）。故 (2) 是字面真表示，$p$ 为完整宇称。后三式经 $\iota$ 给标量强类 $\sigma$，分层周期扩大不改变它。

**不可稳定逐点化。** 若 $\mathsf S(U)$，由 [proof.md](proof.md) 必要性一节的有限盘论证取得完整盘级零见证。另一方面 [match.md](match.md) 末节在同一圆盘的规范对角限制算出偶结合子和四类 $-\sigma=\sigma$。在比较两者时，所有因子均用完整宇称补齐。由 [comparison.md](comparison.md) 式 (7) 得 $\sigma\in\operatorname{im}T_\omega$，与 (1) 矛盾。此处只用有限环面必要性和同盘比较，不用待辨读的原题充分性。

## 旁观检验却为零

取每个真实大圆盘上的规范对角限制。按 [match.md](match.md) 式 (6)–(7) 用方格中心和有界缓冲，(3) 使整圈缺陷已有对角偶电路，所有原盘缺陷的指标为一。每条充分长的弧取对应格路段，任一指定弧端可沿周向移有界距离到格路顶点。规范的 $\Gamma_\ell$ 是相位 $\iota B$ 的局域对角酉，末端为反相位，$\Delta_\ell=1$，四标量逐项为 $(-1)^{(w\smile w)(g,h,k,l)}$。弧向反转也不变。

**只在这时**给整圈电路的恒等因子配一列旁观复费米模式。给其中的 Majorana 记号 $c_j$。对每条弧的同一个原区间代表 $C^0$，取

$$
C_{g,h}=C^0_{g,h}(c_\ell c_r)^{w(g,h)}.
$$

这是固定整圈电路截断后允许的两端齐次调整。实际左右半因子取原对角半区间分别乘 $(c_\ell c_m)^{w(g,h)}$ 和 $(c_m c_r)^{w(g,h)}$。它们均由相邻双线性偶门的路径乘积实现，分层只需修正一个符号。所有盘、弧有统一界。

在 $\mathsf Z_{\rm sp}$ 的操作下，原盘截面共轭固定每一根旁观 Majorana。式 (45) 的附加部分为

$$
(c_\ell c_r)^{w(g,h)+w(gh,k)-w(h,k)-w(g,hk)}
$$

其中指数取整数代表，必为偶。这是整体符号，分配给右端即可。左结合子仍逐项为原来的偶酉。式 (60) 中两个双线性算符共享一根 $c_\ell$，故**由该分解算出**额外 $\Delta_\ell=(-1)^{w(g,h)w(k,l)}$。式 (57) 中原对角结合子与旁观双线性算符对易，原来的四标量正被此项逐点抵消。三上链可取恒等。于是 (S) 成立。

若改成实际盘完整扩充，保持旧缺陷不变须用宇称正确的真表示截面作用在补位系统上。此时 [comparison.md](comparison.md) 的计算多出 $\iota_*[\omega\smile w]$，而 (1) 表明不可能另选相容数据使全部四层为零。这精确定位了旁观约定失效的环节。

## 为何不能混用两个分次

还有一个更小的规范性检验。取 $G=C_2^2$，坐标分别为 $x,y$，$\omega=x\smile x$，原作用为分次正则逐点作用。盘提升是逐点截面，$\Omega=C=\Gamma=1$。若区间另有一根盘共轭固定的旁观 Majorana $d$，在半区间切点 $m$ 选原模式的 Majorana $c$，令 $J=cd$。对同一个 $C_{k,l}=1$ 选左右因子 $J^{\xi(k,l)},J^{-\xi(k,l)}$，其中 $\xi=x\smile y$。两因子在总体上都是偶门，且只用两半允许的固定重叠。原盘宇称却在 $J$ 上给负号。因此式 (60) 给 $(-1)^{\omega(g,h)\xi(k,l)}$，四类为 $\iota_*[x^3 y]$，而空分解给零。前者非零，因为在两个标准生成元 $u,v$ 的整数归一化 bar 循环 $[u|u|u]\times[v]$ 上配对为 $1/2$。这一例只说明不完整分次会使式 (60) 依赖分解。上面的 (S) 则不用在内切点插入任意互逆门，给出实际的充分性反例。
