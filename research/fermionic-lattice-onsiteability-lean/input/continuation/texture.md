# Majorana 电路的标量强类

设 $G=G_b$，归一化截面 $s$ 满足 $s(g)s(h)=p^{\omega(g,h)}s(gh)$，其中 $\omega=\omega_2$。给定任意 $\chi\in Z^2(G,\mathbb F_2)$，下文构造题面许可的逐点真表示 $R$ 和偶电路 $C$，使每个相容环面上都有精确等式

$$
C^\dagger R(p^\epsilon s(g))C=D(g)R(p^\epsilon s(g)).
$$

$D(g)$ 是仅依赖玻色标签的局域对角相位。其固定周期密度的空间 Koszul 强类为

$$
\boxed{\ \iota_*[\chi\smile\chi+\omega\smile\chi]\in H^4(G,\mathbb R/\mathbb Z),\qquad
\iota(1)=\tfrac12.\ }
$$

证明直接计算有限环面的算符符号及其局域上链下降。它不需要比较两套盘限制，也不假设任意见证与规范标量限制之间的差属于上述像。

## 逐点表示与控制

取正方格元胞，记两个单位步为 $x,y$。每个元胞 $v$ 增加一个玻色 $G$ 寄存器和一个复费米模式。局部基为 $|b,\eta\rangle$，其中 $b\in G$，$\eta\in\mathbb F_2$ 为费米占据数。取

$$
R_v(p^\epsilon s(g))|b,\eta\rangle
=(-1)^{\eta(\epsilon+\omega(g,b))}|gb,\eta\rangle .
$$

这是左正则表示在中心元本征基下的形式。直接相乘时，$\omega(h,b)+\omega(g,hb)=\omega(g,h)+\omega(gh,b)$ 给出真表示律。$R_v(p)$ 为完整局部宇称，$|G|^{-1/2}\sum_b|b,0\rangle$ 是偶不变向量。取 $R=\bigotimes_v R_v$。令 $\gamma_v$ 为该模式上交换 $|0\rangle,|1\rangle$ 的奇 Majorana 算符，保留 $b$，故 $\gamma_v^2=1$，不同点的 $\gamma$ 反对易。

除最后映入相位群外，以下系数都在 $\mathbb F_2$。群按 $(g f)(\boldsymbol b)=f(g^{-1}\boldsymbol b)$ 作用于标签函数，$\delta$ 为非齐次群上边界。空间平移按 $(X f)_v=f_{v+x}$、$(Y f)_v=f_{v+y}$ 作用，置

$$
P=1+X,\qquad Q=1+Y,\qquad
\nabla u=(Pu,Qu),\qquad z(a)=Qa_x+Pa_y .
$$

这里 $P$ 是差分算子。对每个标签构型取

$$
\begin{aligned}
t_g(v)&=\chi(g,g^{-1}b_v), & \tau_g(v)&=\omega(g,g^{-1}b_v),\\
a_x(v)&=\chi(b_v,b_v^{-1}b_{v+x}), &
a_y(v)&=\chi(b_v,b_v^{-1}b_{v+y}).
\end{aligned}
$$

将二上链的闭性方程分别用于 $(g,h,h^{-1}g^{-1}b_v)$ 及 $(g,g^{-1}b_v,b_v^{-1}b_{v+x})$ 和 $y$ 方向的对应三元组，得到

$$
\delta t=\chi,\qquad \delta\tau=\omega,\qquad
g a=a+\nabla t_g,\qquad g z(a)=z(a).
\tag{1}
$$

最后一式用了 $PQ=QP$。逐点计算还给出
$R(s(g))\gamma_v R(s(g))^\dagger=(-1)^{\tau_g(v)}\gamma_v$。

## 边门定序

在边长 $n\ge 4$ 个元胞的周期环面上，先对任意二值边场 $a$ 定义 $C(a)$。令

$$
E_v=\gamma_v\gamma_{v-y},\qquad N_v=\gamma_v\gamma_{v-x}.
$$

把所有 $E_v^{a_x(v)}$ 写在所有 $N_v^{a_y(v)}$ 左边。两组各自任选书写顺序。对下列每对门，若实际书写顺序与指定顺序相反，就乘上相应的标量修正。

| 指定顺序 | 反序修正 |
| --- | --- |
| $E_{v+y}$ 在 $E_v$ 左边 | $(-1)^{a_x(v+y)a_x(v)}$ |
| $N_{v-x}$ 在 $N_v$ 左边 | $(-1)^{a_y(v-x)a_y(v)}$ |

定义 $C(a)$ 为修正后的乘积。每组中恰好这些不同门共享一个 Majorana，故相邻换位的算符符号与修正相消。$C(a)$ 与实际书写顺序无关，表中指定的比较只逐对使用，无须在环面上同时实现为线性序。

对两组二值边场 $a,c$，有

$$
\begin{aligned}
C(a)C(c)&=(-1)^{\mathcal B(a,c)}C(a+c),\\
\mathcal B(a,c)
&=\sum_v\left[
a_x Qc_x+a_y(1+X^{-1})c_y+
a_y(1+X^{-1})Q c_x\right]_v .
\end{aligned}
\tag{2}
$$

确切地说，把右词中的每个门移到左词同门旁，平方 $E_v^2=N_v^2=-1$ 给出同门项。对同组反对易的两门 $i,j$，若 $i$ 在 $j$ 左边，则换位贡献 $a_j c_i$。一项反序修正的极化为 $a_j c_i+a_i c_j$，正好把贡献改成表中指定顺序。跨组时 $N_v$ 与 $E_v,E_{v+y},E_{v-x},E_{v-x+y}$ 反对易，给出最后一项。这逐项证明了 (2)。

由 $(1+X^{-1})(1+P)=P$，

$$
\mathcal B(a,\nabla u)=\sum_v[(a_x+a_y)PQ u]_v .
\tag{3}
$$

另有逐点恒等式

$$
(Pu+Qu)PQ w+(Pu)(Qw)+(Qu)(Pw)
=P(u\,Qw)+Q(u\,Pw),
\tag{4}
$$

由 $P(fh)=(Pf)Xh+f Ph$ 及对应的 $Q$ 公式即得。定义 $q(u)=\sum_v[(Pu)(Qu)]_v$。在环面上求和 (4) 消去右边，结合 (3) 得

$$
\mathcal B(\nabla u,\nabla w)=q(u+w)+q(u)+q(w).
$$

于是 $u\mapsto(-1)^{q(u)}C(\nabla u)$ 是加法群的真表示。取单位点场 $e_v$，有 $q(e_v)=1$。这时两组内都无反序修正，且

$$
C(\nabla e_v)=E_v E_{v-x}N_v N_{v-y}
=(\gamma_v\gamma_{v-y}\gamma_{v-x}\gamma_{v-x-y})
(\gamma_v\gamma_{v-x}\gamma_{v-y}\gamma_{v-x-y})=-1 .
$$

四个不同 Majorana 的乘积平方为 $+1$，两括号相差一次换位。因此上述真表示在每个生成元上恒等，给出没有剩余线性符号的精确公式

$$
C(\nabla u)=(-1)^{q(u)}1 .
\tag{5}
$$

## 有限环面等式

现在令边场为 (1) 所用的标签函数，以每个门自己的邻近标签作控制，将 $C(a)$ 组成电路 $C$。即

$$
C=\sum_{\boldsymbol b}|\boldsymbol b\rangle\langle\boldsymbol b|\otimes C(a(\boldsymbol b)).
$$

所有控制投影都与所有 $\gamma_v$ 对易，每个受控双线性门及标量修正门均为偶酉。$C(a)$ 中 $\gamma_v$ 出现次数模二等于 $z(a)_v$。共轭 $R(s(g))C R(s(g))^\dagger$ 在输出标签 $\boldsymbol b$ 上取输入边场 $g a$，并对每个 $\gamma_v$ 乘上 $(-1)^{\tau_g(v)}$。因 $z(ga)=z(a)$，这个块等于

$$
(-1)^{\sum_v[\tau_g z(a)]_v} C(a+\nabla t_g).
$$

用 (2) 消去左乘的 $C(a)^\dagger$，再用 (3)、(5)，得到

$$
\begin{aligned}
C^\dagger R(s(g))C R(s(g))^\dagger
&=D(g)=(-1)^{\sum_v \sigma_g(v)},\\
\sigma_g&=(a_x+a_y)PQ t_g+(Pt_g)(Qt_g)+\tau_g z(a).
\end{aligned}
\tag{6}
$$

这在全分次空间成立。因 $C$ 为偶，代入 $p^\epsilon s(g)$ 得到同一 $D(g)$。特别地没有随环面大小另取的标量。

式 (6) 的密度以一个元胞为周期。边门和反序修正门的控制与物理支撑都在其基点的 $\ell^\infty$ 半径一内。按门种类与两坐标模 $4$ 的余数分层，两类边门和两类修正门各最多 $16$ 层，总深度至多 $64$。同组书写顺序就取该周期层序，表中反序亦成为周期规则。故若元胞边长为 $q_0$，可取 $4q_0$ 的任一固定倍数为共同周期，所有相容环面均适用同一规则，跨缝亦用周期 CAR。若另有固定分块，只需取共同倍数。

## 空间下降

对群上链取通常的杯积，即 $(f\smile h)(g_1,\ldots,g_{r+s})=f(g_1,\ldots,g_r)\,(g_1\cdots g_r)h(g_{r+1},\ldots,g_{r+s})$，其中 $r,s$ 是两者的次数。令

$$
\begin{aligned}
A_x &= t\smile Qt+\omega\smile a_y,&
A_y &= t\smile Pt+\omega\smile a_x,\\
B&=(\chi+\omega)\smile t .
\end{aligned}
$$

固定 $g,h$，记 $u=t_g,w=g t_h$，则 $t_{gh}=u+w+\chi(g,h)$。空间差分消去常数 $\chi(g,h)$。对 (6) 前两项取 $\delta$，由 $ga=a+\nabla u$ 分别得

$$
(Pu+Qu)PQ w,\qquad (Pu)(Qw)+(Qu)(Pw).
$$

其和由 (4) 化成散度。末项上边界为 $\omega(g,h)z(a)$。再用 (1) 及杯积的上边界公式，逐链得到

$$
\begin{aligned}
\delta\sigma &= PA_x+QA_y,\\
\delta(A_x,A_y)&=(QB,PB),\\
\delta B&=(\chi+\omega)\smile\chi .
\end{aligned}
\tag{7}
$$

在第二行，例如 $\delta(t\smile Qt)=\chi\smile Qt$，因为 $Q\chi=0$，而 $\delta(\omega\smile a_y)=\omega\smile Qt$。应用 $\iota$ 后正负号在其像上相同，故 (7) 恰为相位密度 $\iota\sigma$ 对空间 Koszul 微分 $d_1=(X-1,Y-1)$、$d_2=(-(Y-1),X-1)^{\mathsf T}$ 的下降，常值四上链即所求代表元。

为核对强类与选择无关，把局域相位函数模去常数。指定一个参考字母后，逐个坐标作“在该坐标取参考值”和“恒等减去取参考值”的分解，得到按非空有限支撑直和的函数模。每个支撑的平移轨道自由，故每个轨道上的空间复形等于系数在某个阿贝尔群中的有限 Laurent 和的 Koszul 复形。$X-1$ 在有限和上单射，模去其像就是令 $X=1$，此后 $Y-1$ 仍单射。这给出 $d_2$ 单射和 $\ker d_1=\operatorname{im}d_2$。因此改变第一步原像只能给第二步原像增加一个群上边界及一个常数，末行的上同调类不变。密度增加空间散度时，相应改变第一步原像一个群上边界即可。

沿两轴再按 $m$ 分块时，令 $S_X=\sum_{i=0}^{m-1}X^i$，$S_Y=\sum_{i=0}^{m-1}Y^i$。前三个密度依次改成 $S_XS_Y\sigma$、$(S_Y A_x,S_X A_y)$、$B$，即满足以 $X^m,Y^m$ 为平移的 (7)。故实际门调度和后续分块都保留这个强类。与另一标量作用叠加时，密度和下降逐项相加。若另一强类正是上式，二者之和为零，因为 $\iota$ 的像被二消去。整个过程只需添加上述逐点真表示，再共轭该辅助系统。
