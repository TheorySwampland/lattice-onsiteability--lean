# Proposed affirmative resolution

The exploration produces a constructive proof draft of the specified equivalence in [Physics Atlas 96](../input/96-fermionic-lattice-onsiteability.md). **The result awaits independent review.** This is a claim about the exact periodic finite-volume candidate and its permitted onsite stabilization, not a claim about arbitrary quasi-local symmetries or continuum anomaly cancellation.

The main construction reduces the action to local scalar phases on bosonic group registers. Its essential steps are a finite-edge index argument, a local cohomology calculation retaining finite support, and a Majorana circuit that keeps the scalar trivialization compatible with the earlier choices. Detailed derivations are linked below. In particular, the proof does not assume that separately vanishing representatives of the four layers suffice.

## Statement

Let \((G_f,U)\) satisfy the exact periodic circuit hypotheses in the problem. Interpret restriction data with precisely the ordinary finite-dimensional onsite stabilization permitted in its fermionic QCA calculus. Then

\[
\mathsf Z(\alpha)
\quad\Longleftrightarrow\quad
U\text{ is stably onsiteable under the stated convention}.
\]

All gates used below are parity even. Ancillary symmetry actions are honest onsite representations and admit even invariant product vectors. Every blocking, local dimension, gate diameter and depth bound is finite and independent of the torus size. The final equality includes scalar phases.

## Preliminary algebra

Write \(G=G_b\). The graded regular representation on \(K=\mathbb C[G_f]\), with grading \(P_K=L_p\), is allowed: its two parity sectors both have dimension \(|G|\), and its uniform vector is even and invariant. Thus it is physically one complex fermion times a \(|G|\)-dimensional bosonic space. Adding such a factor supplies an honest onsite reference representation \(R\) on exactly the same enlarged graded space as the given action \(A\), with

\[
A(p)=R(p)=P.
\]

Bosonic regular \(G\) registers are allowed as well. Their uniform vectors are invariant. These constructions apply to nonsplit extensions. See [the regular representation and relative absorption derivation](../work/constructive-route.md#allowed-ancillary-representation).

Any finite graded matrix factor required by the one-dimensional circuit calculus can be padded by a graded regular factor. Its resulting balanced parity sectors are isomorphic to copies of the graded regular representation, so an honest even onsite ancillary action with an even invariant vector can be assigned on that entire factor. The same action is included in both \(A\) and \(R\); it cancels from the initial relative defect. Thus ordinary index stabilization need not give extra fermions a trivial action of \(p\).

An exact conjugacy of honest representations on the full graded matrix algebra, if initially known only as an equality of automorphisms, differs by a character \(\chi_L:G_f\to U(1)\). Correct parity gives \(\chi_L(p)=1\). Multiplying one target site's representation by this character restores literal equality. The conclusion explicitly allows this site and character to depend on \(L\). See [the scalar correction lemma](../work/finite-volume-route.md#scalar-correction).

## Local scalar calculation

This algebraic ingredient explains why the last geometric reduction suffices. Let \(X\) be a finite free \(G\)-set of onsite labels; adding a regular register makes it free. For an abelian coefficient group \(B\), let \(\mathcal F_B\) be functions of finitely many labels on \(\mathbb Z^2\), with values in \(B\). Let

\[
\mathcal Q_B=(\mathcal F_B)_{\mathbb Z^2},
\qquad
\mathcal D_B=\ker(\mathcal F_B\to\mathcal Q_B).
\]

Coinvariants identify local densities differing by a finite spatial divergence. Such divergences telescope exactly on compatible tori. Conversely, a local density summing to zero for every configuration on every sufficiently large square torus is a divergence. Anchored inclusion–exclusion proves this separately on each finite support shape; its constant term vanishes because consecutive squares are coprime.

The module \(\mathcal F_B/B\) is translation-induced, so its two-dimensional spatial Koszul complex is exact. Also \(\mathcal F_B\) is Tate-acyclic for \(G\): on each nonempty finite support, the configuration space is a free finite \(G\)-set. Applying the spatial complex to

\[
0\longrightarrow B\longrightarrow\mathcal F_B
\longrightarrow\mathcal F_B/B\longrightarrow0
\]

and retaining the constant term gives

\[
\begin{aligned}
H^1(G,\mathcal Q_{\mathbb R/\mathbb Z})
&\cong H^3(G,\mathbb R/\mathbb Z)^2
\oplus H^4(G,\mathbb R/\mathbb Z),\\
H^1(G,\mathcal D_{\mathbb Z_2})
&\cong H^2(G,\mathbb Z_2)^2
\oplus H^3(G,\mathbb Z_2).
\end{aligned}
\]

These are finite-support calculations, not cohomology of arbitrary functions of an entire configuration. Blocking by \(N\) in both directions multiplies each weak summand by \(N\) and leaves the strong summand unchanged. Since positive-degree finite-group cohomology is annihilated by \(|G|\), bounded blocking removes the weak summands.

For scalar phases, a zero strong class consequently supplies a finite-support phase density whose translated diagonal gates remove the action. The depth is bounded by coloring their finite overlap graph. For parity, a zero strong class supplies

\[
\epsilon=\delta_G z,
\qquad z=\operatorname{div}\zeta,
\]

with \(\zeta\) of finite support. Controlled gates \((\gamma_v\gamma_w)^{\zeta_e}\) realize this correction and are even. Full proofs, including the norm map under blocking and the scalar descent, are in [the constructive route](../work/constructive-route.md).

## Reduction from faces to vertices

Choose a mesoscopic cellulation and bosonic regular registers on its faces. For a label configuration \(\boldsymbol b\), build controlled circuits \(C(\boldsymbol b)\) and track

\[
S_h(\boldsymbol b)
=C(\bar h\boldsymbol b)^\dagger A(h)C(\boldsymbol b)R(h)^\dagger.
\]

The exact group law gives

\[
S_g(\bar h\boldsymbol b)\,{}^{R(g)}S_h(\boldsymbol b)
=S_{gh}(\boldsymbol b).
\]

Moreover \(S_p=1\). Conjugation by \(R\) on even operators factors through \(G\), including for a nonsplit extension.

First use face gates

\[
C_f(b_f)=A_f(s(b_f))R_f(s(b_f))^\dagger
\]

from the compatible disk restrictions. The covariance defect becomes supported on the collar graph. Along an open edge it depends only on adjacent labels \((a,b)\).

Every such edge action has full index one. This can be shown on the finite torus: set all face labels to \(g\), compare the global action with the ordered product of face restrictions, and measure its one-dimensional support-algebra index at a cut far from every vertex. Multiplication defects of individual faces have index one. Opposite-side circuit commutators are strip circuits. Consequently the residual index at each edge is a homomorphism

\[
G\longrightarrow F,
\qquad F=\mathbb Q_+\cup\sqrt2\mathbb Q_+.
\]

The target group is torsion-free, so this homomorphism is trivial. Cancelling the face multiplication defects gives the same result for arbitrary adjacent labels.

The free action on label pairs supplies an explicit edge primitive:

\[
F_e(a,b)=S_{s(a)}(1,a^{-1}b).
\]

The groupoid identity proves its covariance away from the endpoints. The local index-one theorem supplies even edge-circuit representatives with bounds independent of the edge length. Only then choose the mesoscopic scale larger than these physical propagation bounds. Controlled edge primitives remove the open-edge action, leaving separated physical vertex neighborhoods.

For fixed labels the residue factors, up to a scalar, into homogeneous vertex unitaries \(V_v(h;\boldsymbol b)\). Their degrees \(\epsilon_v\) are local crossed one-cocycles, and their total is zero on every torus because the entire circuit is even. Thus

\[
\epsilon\in Z^1(G,\mathcal D_{\mathbb Z_2}).
\]

The strong class in the parity calculation is exactly \(n_3\). A fixed-cutoff derivation uses cellular boundary maps \(\partial_1,\partial_2\): write \(\epsilon=\partial_1a\) and, after weak blocking, \(\delta_Ga=\partial_2b\). Then \(\delta_Gb=\kappa\) is spatially constant. For a disk cutoff, the boundary current is

\[
t_D(b)=R_E\partial_2b-\partial_2R_Fb.
\]

After an interval cutoff \(R_I\), the associator degree is

\[
\partial_1R_It_D(\delta_Gb)
=\kappa(\delta_l+\delta_r).
\]

The actual pair-Majorana gates telescope to \(\gamma_l^\kappa\gamma_r^\kappa\), up to even endpoint factors and scalar phases. Hence \(\deg\Gamma_l=\kappa\). A bounded buffer for the onsite label action makes every coefficient conjugation exact at the cutoff.

Since the compatible witness has \(n_3=0\), the parity correction from the preceding section makes every vertex factor even. Finally, free action on each finite vertex label tuple gives an even projective groupoid primitive. Its controlled gate removes the nonscalar vertex operator. The result is

\[
R(h)\otimes N_{\bar h}X_{\bar h},
\]

with \(N_g\) diagonal on local bosonic labels. The complete finite-graph, cutoff and controlled-gate derivations are in [the local sewing construction](../work/local-sewing-route.md).

## Retaining the compatible scalar choice

One cannot conclude that the last action's canonical scalar class is zero merely from the existence of some compatible zero restriction data. This is the main compatibility issue in the proof.

Compare two restriction systems with full index one and even associators. Their disk difference has an index cochain \(r:G\to F\) with \(\delta r=1\), so \(r=1\). Its collar circuit can be truncated to transport the interval representatives. The remaining difference has endpoint degree \(\chi\in Z^2(G,\mathbb Z_2)\). Even changes contribute only a scalar coboundary. For the odd change, the prescribed interval factorization gives

\[
[\nu_4']-[\nu_4]
=T_{\omega_2}[\chi],
\qquad
T_{\omega_2}\chi
=\tfrac12(\chi\smile\chi+\omega_2\smile\chi).
\]

This is a lattice calculation. On allowed graded regular ancillas take \(\Omega_I(g,h)=(\gamma_l\gamma_r)^{\chi(g,h)}\), and factor it at an interior Majorana \(\gamma_m\). The canonical \(\Delta_l\) is the commutator of two bilinears sharing \(\gamma_l\), contributing \((-1)^{\chi(g,h)\chi(k,l)}\). Onsite conjugation of the odd Majorana supplies the additional \(\omega_2\smile\chi\) term. No independent adjustment of \(\Delta_l\) is used.

Every such shift is realized by an allowed circuit. For the homogeneous cocycle

\[
n(a,b,c)=\chi(a^{-1}b,b^{-1}c),
\]

put \(\zeta_{ij}=n(1,b_i,b_j)\) on a triangulated label lattice and apply even Majorana pair gates on dual edges. Its divergence is the invariant triangle density \(n(b_i,b_j,b_k)\). The identities

\[
\delta_G\zeta(h;a,b)=t_h(a)+t_h(b),
\qquad
\delta_Gt(g,h;a)=\chi(g,h),
\]

where \(t_h(a)=n(1,h,ha)\), show that the circuit realizes exactly the prescribed endpoint choice. It conjugates an honest onsite ancillary action into a scalar nearly-onsite action with canonical class \(T_{\omega_2}\chi\).

Apply this construction for the difference between the final canonical restriction and the transported compatible witness. The scalar classes cancel, since \(T_{\omega_2}\chi\) is two-torsion. This ancillary layer is produced from onsite ancillas by the conjugating circuit; no non-onsite ancillary symmetry is assumed as an input. Now the scalar cohomology theorem applies. See [the comparison and realization proof](../work/constructive-route.md#comparison-lemma).

## Exact torus implementation

The final diagonal operator need not arrive with a prescribed diagonal gate decomposition. Locality and anchored factorization give a fixed periodic bounded-support phase density \(d_g\), together with a configuration-independent scalar \(c_n(g)\) on an \(n\times n\) torus of cells. Exact group laws imply

\[
\delta_Gd=k\quad\text{modulo spatial divergences},
\qquad
\delta_Gc_n+n^2k=0,
\]

where \(k\in Z^2(G,\mathbb R/\mathbb Z)\) is constant. Thus \(n^2[k]=0\) for all sufficiently large \(n\); consecutive squares force \([k]=0\). A per-cell scalar correction makes \(d\) an actual local crossed cocycle. The residual \(c_n\) is a character and is absorbed at one target site.

The scalar cohomology solution lies in the finite-support module. Its spatial divergence telescopes exactly on every sufficiently large compatible torus. Face, edge, vertex, Majorana-pair and diagonal gates have finite overlap colorings. Although face controls can enlarge a gate to the fixed mesoscopic scale, this scale never depends on \(L\). All later blocking periods and local dimensions are fixed once for the action. Their common multiple gives the required \(q'\). The [finite-volume lemma](../work/finite-volume-route.md#local-diagonal-action-without-a-supplied-gate-density) supplies the detailed lift argument.

This establishes the proposed sufficiency construction with the exact resources and equalities in the question.

## Necessity

For an onsite action conjugated by an even circuit \(W\), take its inside-disk circuit truncation \(W_D\) and define

\[
V_D(g)=W_D^\dagger\left(\bigotimes_{x\in D}u_x(g)\right)W_D.
\]

These are honest restricted representations and \(V_D(p)=P_D\). Their section restrictions have \(\Omega=1\), \(\Gamma_l=1\), and prescribed \(\Delta_l=1\). The bounds are uniform.

If only the torus witnesses are given, their uniform dimension, range and depth bounds allow a diagonal subsequence limit on finite patches. Compactness of the local unitary groups yields such a plane circuit and onsite representations; all local group-law and parity equations are closed identities.

Adding honest onsite ancillas contributes identity multiplication defects to the standard product restrictions. To compare other enlarged restrictions with these, their quotient is supported in a uniformly bounded collar. Thus all ancillary dependence needed in the comparison occurs in finite-dimensional collar matrix factors, precisely the ordinary stabilization permitted in the restriction calculus. The ancillary bulk onsite action cancels in every defect. One may therefore read the vanishing data as stabilized restriction data for the original action; no inverse-index symmetry is adjoined. This proves necessity under the stated stabilized calculus. The direct restriction construction and the zero-fermion convention issue are recorded in [the necessity note](../work/necessity-route.md).

## Dependency and review scope

The mathematical inputs beyond the derived lemmas are the stipulated circuit truncation calculus, the local completeness of the one-dimensional full fermionic QCA index, and the even-operator change-of-restriction calculation of [Kawagoe–Shirley, Appendix D](https://arxiv.org/html/2507.07430v2#A4). The latter is used with the canonical interval-factorized \(\Delta_l\); its cancellations carry over to even fermionic operators. The construction does not use a two-dimensional QCA triviality theorem or infer conjugacy from a blend-classification theorem.

The entire proposed resolution awaits independent review. The points most deserving that review are the finite-edge support-algebra reduction, the buffered parity cutoff calculation, and the comparison of compatible endpoint choices. Their derivations are retained rather than replaced by an appeal to completeness. No numerical test would establish these general statements, and none is presented as a substitute for their proofs.
