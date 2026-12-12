# 固定周期标量充分性 · Periodic scalar sufficiency

[Lean theorem](Onsiteability/FixedScalar.lean) · [Actual type and axioms](../work/check/fixed-scalar.log) · [Descent audit](../work/check/descent.log) · [Original argument](../input/manuscript/work/constructive-route.md#local-phase-module) · [Additional review](../input/patch/descent.md)

## Result

Let $B=G_b$ act on labels $X$. Assume a quotient coordinate $\lambda:X\to B$ satisfying $\lambda(gx)=g\lambda(x)$. A free regular coordinate is one way to supply it. Use one fixed local density $d_g$ with values in the additive unit circle. For all sufficiently large $m$, suppose the torus of physical side $qm$ has the following data.

* An allowed blocking and honest ancillary representations with even invariant reference vectors, and honest target onsite representations. Write their products with the original input and over target blocks as $A_g,V_g$, respectively, for $g\in G_f$.
* Even orthogonal projections $P_i$ summing to one in the enlarged algebra, with periodic label fields $x_i$ of side $m$. Any one-coordinate difference between two fields can be distinguished by an even operator in a fixed-radius physical window about the corresponding cell. The projectors may have multiplicity. In a product basis the local test can be the projector on the given letter at that cell.
* For all $g$ there is a configuration-independent scalar angle $z_g$. For each $i$ there is $j$ with $x_j=\bar g x_i$ and $P_j V_gP_i=V_gP_i$, satisfying
  $$
  A_gP_i=\exp\!\left(2\pi i(z_g+S_m d_{\bar g}(x_i))\right)V_gP_i .
  $$
  Here $S_m$ sums a fixed density over all $m^2$ cell origins. Phases in Lean are unitaries in $\mathbb C$, written additively. The displayed exponential just identifies them with angles modulo one. The volume may change the constant.

For these data, if the same prescribed density has the spatial lifts and vanishing strong class described below, [fixed_scalar_sufficient](Onsiteability/FixedScalar.lean) proves uniform stable onsiteability, with literal finite-volume equality. Neither a splitting of the extension nor a circuit conjugating these two actions is required by the hypothesis.

## Cochain convention

We read phases on the input configuration. Pullback is $\rho_h f(x)=f(hx)$, so $\rho_{gh}=\rho_h\rho_g$. In particular $\delta f(g)=\rho_g f-f$ and $\delta d(g,h)=d_h-d_{gh}+\rho_h d_g$. If a formula uses a phase on the output after a label permutation, its input phase is the output function evaluated at $\bar g x$. This convention fixes the sign of the final inverse circuit.

Let $T_i$ translate coordinates, $D_i=T_i-1$. [Lifts](Onsiteability/ScalarDescent.lean) asks for two two-cochains $a,b$ and one three-cochain $c$ of local functions with

$$
\delta d=D_1 a+D_2 b,\qquad
\delta a=-D_2c+r,\qquad
\delta b=D_1c+s .
$$

Here $r,s$ are independent of the configuration. The condition **StrongZero** asks for a configuration-independent three-cochain $t$ with $\delta c=\delta t$. This keeps the same $c$. The proof needs no choice of inverse for a group order in the phase circle.

[The primitives](Onsiteability/Density.lean) evaluate a cochain at the quotient label of the origin and the corresponding orbit representative. Their support is contained in a finite union over $B$. After subtracting $t$ from $c$ one contracts the closed lift. The remaining constant classes are removed after a fixed blocking by $N=|B|$ using a sum over the last argument. This gives one finite-coordinate $f$ such that

$$
S_{Nn}d_g(x)=S^{(N)}_n f(gx)-S^{(N)}_n f(x)
$$

for all periodic inputs of side $Nn$. The superscript restricts origins to the coarse sublattice. The equality follows by [exact telescoping](Onsiteability/ScalarDescent.lean).

## Circuit

Choose $k$ so that $f$ reads a square of radius $k$, and let $r$ bound the physical readout radius, blocking diameter and auxiliary dimensions. Each copy of $f$ is implemented by a diagonal spectral sum. If its phases differ on sectors $i,j$, some local test $Z$ separates them. For any external operator $Y$, one has $P_i YP_j=P_i ZYP_j=P_i YZP_j=0$. This proves exact localization using [supported_iff](Onsiteability/Support.lean), also for odd $Y$.

Each gate is supported in a wrapped physical window of radius $a=r+qk$. Coloring centers by their coordinates modulo $2a+1$ gives disjoint supports within every layer, including at the seam. The proof uses the new period $qN(2a+1)$, diameter at most $2a$ and depth at most the number of sites in the radius-$a$ box. The [scheduled circuit](Onsiteability/Readout.lean) $C$ has phase $S_n^{(N)} f(x_i)$ on every sector. Consequently $C^{-1} A_g C$ and $V_g$ differ by $z_g$ only. [scalar_lift](Onsiteability/ScalarLift.lean) absorbs the remaining character at one target site.

## 适用范围

本定理从已给定的固定周期标量形式和指定强类证据出发。辅助真表示、逐点参照、局域标签、一个不随体积改变的有限支撑相位规则以及该规则的提升都需提供。分块选择和整体相位可以随环面改变。结论给出所有足够大的相容尺寸上的实际偶电路和精确共轭。它不要求相位是有理数，也不要求群扩张分裂。一般见证如何给出这样的标量形式、以及如何把指定强类与原题规定的四相位比较，仍是充分性证明的独立步骤。

## Extracting the lifts · 自动构造提升

[FullScalarAt](Onsiteability/FullScalar.lean) adds one hypothesis to the preceding model. Every periodic label configuration has a nonzero sector. This is the situation for independent product letters. [FullScalar.extract](../work/check/phase-law.log) then obtains the two lifts from admissibility. It constructs a four-cocycle and identifies the vanishing test with a constant three-cochain primitive. In particular the universal lift test of `full_scalar_sufficient` has actual witnesses.

* [The exact phase law](Onsiteability/PhaseLaw.lean) follows from composing the two true representations on every nonzero input sector. Their values at the section multiplier agree because their values at parity agree. This yields $\delta z_n+S_n\delta d=0$ on all fields.
* To [anchor one coordinate](Onsiteability/Anchor.lean), evaluate a finite-coordinate function while revealing one more column from a fixed background. Subtract consecutive evaluations. Moving each increment to column zero changes it by a finite forward difference. Doing the same along rows leaves one doubly anchored remainder and a constant. The anchor need not respect the action of the group.
* In the [four-field test](Onsiteability/PeriodTest.lean), cut off a field before or after the two axes and periodize the centered representatives. The mixed difference of the four torus sums of the remainder selects the term at the origin. Every other translate either reads a blank anchoring line or cannot see the changed line through its past support. Hence a label-independent sum forces the remainder to vanish. [Consecutive squares](Onsiteability/Divergence.lean) then detect any constant invisible at all large sizes, even in a group with torsion.
* For [spatial exactness](Onsiteability/Spatial.lean), project a divergence-free pair along the horizontal coordinate. The projected second component is invariant by a vertical shift. A finite-coordinate invariant function is constant by splicing disjoint slabs. Its anchored value at the reference field is zero. This determines a common potential, up to two constants.
* For the scalar density one can remove the constant two-cochain using the two consecutive volume scalars and the identity $(2m+3)m^2-(2m-1)(m+1)^2=1$. [Normalization](Onsiteability/Normalize.lean) retains a true volume scalar and changes the density only by a constant one-cochain. [Comparison of lifts](Onsiteability/Strong.lean) and [comparison of representatives](Onsiteability/SpatialChange.lean) give an invariant vanishing test. [Type and axiom audit](../work/check/spatial.log).

完整标签假设只用于从精确作用提取所有配置上的群律。稀疏标签若已有提升和强类消失证据，仍适用前面的构造。空间正合性和周期总和检验适用于任意加法交换群。特别是 [Degree.Laws.lifts](Onsiteability/Degree.lean) 与 [Degree.primitive](Onsiteability/DegreePrimitive.lean) 也可用于模二顶点次数。后一条给出强三类消失时的两条边控制函数。它们的分块散度的群差等于分块次数。这个结论未将该强三类和原题的端点三次数认作同一类。[实际类型与公理](../work/check/degree.log)。

## Cyclic quotient · 循环商群

[cyclic_scalar_onsite](Onsiteability/CyclicScalar.lean) proves the exact conclusion for a finite cyclic quotient in the full product-label model with an equivariant free coordinate. No separate strong-class vanishing certificate is needed. The [cochain construction](Onsiteability/Cyclic.lean) finds a primitive for every four-cocycle with coefficients divisible by the order of the group, including unnormalized cocycles. Sum over the penultimate argument with the last argument at a generator. The result is a two-cocycle. Integrating around the cycle with one choice of an integer root gives its primitive. A second integration gives the required three-cochain. The residual four-cocycle is zero at the generator in the last argument and invariant under its right translation, hence zero everywhere. [Audit](../work/check/cyclic.log).

该结论的输入仍须有固定周期标量形式，且所有乘积标签出现于非零扇区。即使商群为循环群，也没有从一般盘见证得到这一前提。它适用于新综合稿中标量化完成后的特例。

## Image sufficiency · 标量阶段的像条件

The stronger theorem [fixed_image_sufficient](Onsiteability/FixedImage.lean) now starts from `FixedScalar` itself. The only remaining scalar test after the two lifts is

$$
\kappa(g,h,k,l)-\iota((\chi(g,h)+\omega(g,h))\chi(k,l))=(\delta u)(g,h,k,l).
$$

Here $\chi$ is a closed binary two-cochain, $u$ is a constant circle-valued three-cochain, and $\kappa$ is the strong representative obtained using those lifts. This is precisely `InImage`. A different background letter, different constant recentering, different spatial lifts, or a different normalized section gives the same answer. See the [invariance audit](../work/check/image-invariance.log).

* [Equip](Onsiteability/Equip.lean) supplies the missing free label and actual Majorana modes. All coarse sites in a given block can share one quotient label. Mode addresses are distinct because the displacement between a wrapped coarse site and its block representative is recorded in a fixed box. Thus the extra number of modes at an anchor is at most the cardinality of that box. Both sides use the same new genuine onsite representation.
* [LetterMap](Onsiteability/LetterMap.lean) pulls the old density back to the extended alphabet. The extra labels need not be independent across all sites. Repeated labels are permitted in the sparse model and the algebraic lift identities still hold on the full extended alphabet.
* [Texture](Onsiteability/ImageOnsite.lean) then produces an exact physical circuit. The local input, correction and character have all been transported back to the single-device format. With `FullScalar`, physical unitarity supplies the lifts. In particular, [cyclic_full_onsite](Onsiteability/ImageChange.lean) needs no specified free coordinate or class test. The earlier theorem `cyclic_scalar_onsite` remains available.

[完整类型与公理](../work/check/fixed-image.log)显示，新定理已去掉给定自由坐标和指定目标模式两项要求。固定标量作用、实际标签读出和强类条件仍须证明。原盘见证尚未推出这些前提，故仍为条件充分性定理。

## Local ratio · 从局域相位比到固定密度

The arbitrary function $H_{m,g}$ of the entire label field in [RatioAt](Onsiteability/RatioModel.lean) is the relative phase of the physical columns. A nonzero operator from a reset sector to the original sector reads $H(x)-H(x[v:=o])$ from conjugation by $V_g^{-1}A_g$. We require that this conjugation ratio be given by a common local rule $f_{\bar g}$ at all sites and sufficiently large sizes. The readout radius and the radius of this rule can differ. The nonzero operators also imply full readout. They need no chosen fermionic sign convention.

[Increment.total](Onsiteability/LocalIncrement.lean) gives a concrete density. Let $x_{\leq 0}$ agree with $x$ at the origin and the lexicographically earlier sites and equal $o$ elsewhere. For $m>4r$ the identity is
$$
H_{m,g}(x)=H_{m,g}(o)+\sum_{v\in(\mathbb Z/m)^2} f_{\bar g}((T^v x)_{\leq 0}).
$$

This works over any additive commutative coefficient group. A mixed difference vanishes if the two sites are outside each other's interaction range. By [Möbius inversion](PaperLib/Order/MobiusInversion/SubsetInclusion.lean), all nonzero anchored interactions are cliques. Each nonempty clique has a unique last site in the local lifted order. Assigning its coefficient to that site accounts for every term exactly once, including terms crossing either seam. There is no global linear order on the torus compatible with translation.

[Audit](../work/check/ratio.log) gives the definition of each hypothesis. The image condition suffices for this model. It can be omitted for cyclic quotient or if the label action fixes a letter. In the second case evaluating the last lift at that invariant constant field commutes with the group differential, explicitly exhibiting the strong representative as a coboundary. The invariant letter may differ from the reset letter.

原稿的单点差分已推到实际非零算符上。此处给定了统一的邻域比值和同一个按标签对角的相对酉。仍需从一般见证构造这种约化、证明其局域比值规则并匹配强类。原稿对任意乘积基对角输入只用玻色辅助的更强结论也未据此声称。
