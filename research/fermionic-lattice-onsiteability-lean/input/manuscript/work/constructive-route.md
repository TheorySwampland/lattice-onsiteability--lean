# Constructive route

Status: constructive derivation, 2026-11-15, pending independent review. This route derives the local cochain theorem and compatible-choice comparison. Combined with [the local sewing construction](local-sewing-route.md), it gives the [proposed affirmative resolution](../output/proof.md). The early bottleneck discussion below records the route before the later scalar and parity calculations; it should not be read as an additional unresolved gap in that combined draft. Independent review has not been commissioned.

## Source boundary

The authoritative question is [Physics Atlas #96](../input/96-fermionic-lattice-onsiteability.md). The supplied [Chavda–Kobayashi source](../input/arxiv-2608.12455v3/source/draft.tex), Section 3, proves the one-dimensional construction only for a split extension. Its formula `eq:Wblock` (source line 469) is a controlled product of defect fusion operators; the construction relies on even fusion operators and trivial associators.

The bosonic two-dimensional precursor also leaves completeness open: [Kawagoe–Shirley, arXiv:2507.07430v2, Section 7](https://arxiv.org/html/2507.07430v2#S7). Thus reducing the fermionic problem to the known bosonic restriction calculus alone would not complete the proof.

## Allowed ancillary representation

Let \(G_f\) be any finite central extension by \(p\), and let \(n=|G_b|\). Put \(K=\mathbb C[G_f]\), with the left regular representation \(L\), and define its grading operator to be \(P_K=L_p\). Centrality of \(p\) implies that every \(L_g\) is parity even. The \(+1\) and \(-1\) eigenspaces of \(L_p\) both have dimension \(n\). Consequently \(K\) can be realized as one complex fermion tensored with an \(n\)-dimensional bosonic space.

The normalized uniform vector

\[
|+\rangle=|G_f|^{-1/2}\sum_{s\in G_f}|s\rangle
\]

is invariant under every \(L_g\) and is even. Therefore this is an allowed onsite ancillary representation under the candidate's convention, including for a nonsplit extension. No new fermion has trivial \(p\)-action.

For any finite graded local space \(H_x\), the two parity sectors of \(H_x\widehat\otimes K_x\) each have dimension \(n\dim H_x\). There is therefore a grading-preserving unitary identification

\[
J_x:H_x\widehat\otimes K_x\longrightarrow
\mathbb C^{\dim H_x}\otimes\mathbb C[G_f],
\]

where the first factor on the right is purely bosonic. Define

\[
r_x(g)=J_x^\dagger(1\otimes L_g)J_x.
\]

This is an honest, parity-even onsite reference representation satisfying \(r_x(p)=P_{H_x}P_{K_x}\). It follows that, after one uniformly bounded allowed stabilization, a reference onsite representation on exactly the same graded physical space always exists. This assertion concerns the availability of a reference representation, not its local conjugacy to the given action.

## Relative absorption lemma

Let \(A\) and \(R\) be honest parity-even representations of \(G_f\) on the same finite graded space \(H\), with

\[
A(p)=R(p)=P_H.
\]

Choose a section \(s:G_b\to G_f\). On the purely bosonic register \(B=\mathbb C[G_b]\), let \(X_g|b\rangle=|gb\rangle\). Define

\[
C=\sum_{b\in G_b}A(s(b))R(s(b))^\dagger\otimes|b\rangle\langle b|.
\]

Each block is unitary and even, so \(C\) is unitary and parity even. For every \(h\in G_f\),

\[
C^\dagger\bigl(A(h)\otimes X_{\bar h}\bigr)C
=R(h)\otimes X_{\bar h}.
\]

To prove the identity, write \(h s(b)=p^{\epsilon(h,b)}s(\bar h b)\). Its action on \(\psi\otimes|b\rangle\) is

\[
\begin{aligned}
&R(s(\bar h b))A(s(\bar h b))^\dagger
A(h)A(s(b))R(s(b))^\dagger\psi
\otimes|\bar h b\rangle\\
&\quad=R(s(\bar h b))P_H^{\epsilon(h,b)}R(s(b))^\dagger\psi
\otimes|\bar h b\rangle\\
&\quad=R(h)\psi\otimes|\bar h b\rangle.
\end{aligned}
\]

Changing the lift \(s(b)\) by \(p\) leaves \(A(s(b))R(s(b))^\dagger\) unchanged. Thus this relative absorption works for nonsplit extensions with only a bosonic control register, once the reference representation is available.

The control register admits the even invariant uniform vector. The lemma respects literal unitaries and scalar phases. Its limitation is locality: if \(H\) is the whole torus, \(C\) is controlled by one global register and is generally not a uniformly bounded-range circuit.

## Precise local target

After the allowed regular stabilization, denote the given periodic action by \(A_L\) and an onsite reference action on the same space by \(R_L\). Add one bosonic \(G_b\) regular register at each mesoscopic site. For a label configuration \(\boldsymbol b=(b_x)\), seek an even unitary \(T_L(\boldsymbol b)\) with the covariance property

\[
T_L(\bar h\boldsymbol b)
=A_L(h)T_L(\boldsymbol b)R_L(h)^\dagger
\qquad(h\in G_f).
\]

Suppose, in addition, that

\[
C_L=\sum_{\boldsymbol b}T_L(\boldsymbol b)
\otimes|\boldsymbol b\rangle\langle\boldsymbol b|
\]

has an explicit decomposition into parity-even local controlled gates with a uniform bound on depth, gate diameter, and the number of adjacent registers controlling each gate. Direct substitution gives

\[
C_L^\dagger\left(A_L(h)\otimes\bigotimes_x X_{\bar h,x}\right)C_L
=R_L(h)\otimes\bigotimes_xX_{\bar h,x}.
\]

This proves onsiteability under the exact convention. It isolates a concrete sufficient construction target with no projective-lift ambiguity and no forbidden ancillary action.

Crucially, merely knowing that each \(T_L(\boldsymbol b)\), separately for every configuration, is a bounded-depth circuit does not supply such a controlled circuit: its gate choices could depend on distant register labels. Local dependence must be proved as part of the construction.

## Why the restriction hierarchy does not immediately supply the target

The vanishing condition supplies a coherent sequence of disk restrictions, index-one boundary multiplication defects, even endpoint associators, and a trivial scalar four-cocycle. These are the expected ingredients for patching local group labels across a cell decomposition, but the following sewing statement still requires proof:

* For arbitrary independent labels on a bounded-valence two-dimensional cellulation, construct disk, edge, and vertex correction gates whose dependence is only on adjacent labels.
* Show that changes of labels satisfy the displayed covariance as literal operators. The non-Abelian interchange term \(\Delta_l\) must appear with the interval-factorization prescription; it cannot be chosen as an extra free phase.
* Schedule the correction gates in uniformly many layers, on every sufficiently large compatible torus, using only the allowed onsite stabilization.

In one dimension, the ordered defect-fusion product and its \(F\)-move identity provide precisely this extra sewing information. In two dimensions, the scalar pentagon or four-cocycle equation alone is not yet an explicit bounded-depth sewing construction. Treating the cohomology vanishing as if it already furnished such a construction would assume the main completeness assertion.

The most promising next step on this route is an explicit defect-network sewing lemma, preferably first for the split extension and trivial full QCA index, followed by the relative formulation above for a nonsplit extension.

## An exact commuting-factor subclass

There is a simple constructive sufficiency result which does not require evaluating the restriction hierarchy. Assume the extension splits, and write the \(G_b\)-part of the action as

\[
U_L(g)=\prod_a V_{a,L}(g),
\]

where every \(V_{a,L}:G_b\to U(H_L)\) is an honest parity-even representation supported in a bounded-diameter region, different factors commute for every pair of group elements, and their supports have a uniformly bounded overlap number. Add one bosonic regular \(G_b\) register for each factor, placed at a nearby site, and put

\[
C_{a,L}=\sum_{s\in G_b}V_{a,L}(s)\otimes|s\rangle_a\langle s|,
\qquad C_L=\prod_a C_{a,L}.
\]

The \(C_{a,L}\) commute. A finite coloring of their support graph schedules \(C_L\) as a parity-even circuit with uniform bounds. Each individual regular absorption identity gives

\[
C_{a,L}^\dagger\bigl(V_{a,L}(g)\otimes X_{g,a}\bigr)C_{a,L}
=1\otimes X_{g,a}.
\]

Commutativity allows these identities to be combined, yielding

\[
C_L^\dagger\left(U_L(g)\otimes\bigotimes_aX_{g,a}\right)C_L
=1\otimes\bigotimes_aX_{g,a}.
\]

Since \(C_L\) is even, it preserves the physical parity action. Thus the full \(G_b\times\mathbb Z_2^F\) action becomes onsite, with all required equalities exact. This proves the candidate's conclusion for every action with the stated commuting local-representation factorization. It includes diagonal actions once such a factorization has been separately obtained; it does not assert that arbitrary circuit gates can be chosen as representations.

## A proposed sewing reduction

The following is a research plan, not a proved lemma. Tile the plane by mesoscopic faces separated by a collar network. Use face-controlled relative disk restrictions to form a local circuit \(C_0(\boldsymbol b)\). The covariance defect

\[
D_h(\boldsymbol b)=C_0(\bar h\boldsymbol b)^\dagger
A(h)C_0(\boldsymbol b)R(h)^\dagger
\]

acts trivially well inside each face, so it is supported near the interface graph. The intended next steps are to express open-edge defects through the original \(\Omega\), cancel them by controlled index-one boundary circuits, and cancel the remaining vertex operators using even \(\Gamma_l\). This should leave a scalar local phase action on the control labels.

That scalar residue has the form \(D_h(\boldsymbol b)X_{\bar h}\), and therefore obeys a crossed group-cocycle relation. It is not a product-basis diagonal representation with a pointwise character law. Consequently a result for strictly diagonal representations does not by itself eliminate this residue. The final step would need a local scalar-cochain theorem identifying its obstruction with the original \(\nu_4\), together with an explicit local correction when that cocycle is trivial.

This proposal separates the disk-tiling extraction identity for edge and vertex defects from the local scalar-cochain theorem for the remaining shift-plus-phase action. The following sections solve the scalar task and its lower-layer comparison; the general operator extraction belongs to the local sewing route. Treating the free diagonal action on label tuples as sufficient to solve all cochain equations misses locality: scalar rephasings on neighboring tuples overlap on control registers and can retain the group-cohomology boundary anomaly.

## Local scalar theorem

The scalar gap above admits an algebraic solution for a periodic nearly-onsite action. This section derives that solution; the general non-scalar sewing gap remains.

Assume that the action has the form

\[
U_L(h)=D_L(h)R_L(h),\qquad h\in G_f,
\]

where \(R_L\) is an honest parity-even onsite representation, monomial in a fixed product basis and satisfying \(R_L(p)=P_L\), while \(D_L(h)\) is diagonal in that basis and is a product of a fixed periodic rule of bounded-support diagonal gates. Require \(D_L(p)=1\). The local basis is chosen to diagonalize parity. The permutations induced by \(R_L\) on basis configurations therefore factor through \(G=G_b\), while its monomial phases may retain the nonsplit extension.

Add a bosonic regular \(G\) register at each original unit cell. The new local configuration alphabet \(X\) is then a finite free \(G\)-set, irrespective of stabilizers in the original basis action. These registers have the required invariant product reference vector. The action remains nearly onsite, with the same diagonal \(D_L\).

**Result.** Within this subclass, vanishing of the canonical scalar strong class described below implies stable onsiteability by a diagonal parity-even circuit, after a further blocking by a multiple of \(|G|\). This class is \(\nu_4\) for the particular all-diagonal restriction choices used below. The first three layers vanish for those choices. This is a sufficient condition, including for a nonsplit parity extension; it must not be identified with the general existential predicate \(\mathsf Z\) without tracking lower-layer changes of trivialization. Such changes can shift the scalar class by a fermionic quadratic operation, as discussed below.

### Local phase module

Write phases additively in \(A=\mathbb R/\mathbb Z\). Let

\[
\mathcal F=\bigcup_{S\Subset\mathbb Z^2}
\operatorname{Map}(X^S,A)
\]

be the abelian group of functions of finitely many independent local configurations. The diagonal \(G\)-action and lattice translations \(T=\langle t_x,t_y\rangle\cong\mathbb Z^2\) commute. Define

\[
\mathcal M=\mathcal F/A,\qquad
\mathcal Q=\mathcal F_T,\qquad
\overline{\mathcal Q}=\mathcal M_T,
\]

where a subscript denotes coinvariants. Thus a phase density represents the same element of \(\mathcal Q\) after adding a spatial divergence

\[
(t_x-1)a_x+(t_y-1)a_y.
\]

Summing such a divergence on a compatible periodic torus gives zero exactly.

Conversely, if the torus sum of a local density vanishes for all configurations on every sufficiently large compatible torus, that density is a spatial divergence. To see this, fix an anchor configuration \(x_0\in X\) and use the multiplicative/additive Möbius decomposition

\[
f=c+\sum_{\varnothing\ne S\Subset\mathbb Z^2}f_S,
\]

where only finitely many terms occur and \(f_S\) vanishes whenever any coordinate in \(S\) is \(x_0\). For a torus larger than every support diameter, the anchored coefficient on a particular support shape is the sum of the coefficients in its translation orbit. Hence all these orbit sums must vanish. This puts each nonconstant orbit component in the subgroup generated by translation differences. The constant component satisfies \(n^2c=0\) for every sufficiently large integer number \(n\) of original unit cells along a side; two consecutive values of \(n\) imply \(c=0\).

Thus \(\mathcal Q\) describes exactly the local phase-density rules modulo equality of their torus operators.

The honest group law for \(U_L=D_LR_L\) says that the class \(d(g)\in\mathcal Q\) of its phase density is a crossed \(1\)-cocycle:

\[
\delta_G d=0.
\]

The section ambiguity of \(G_f\to G\) does not affect this equation: \(D(p)=1\), and the onsite parity multiplier acts trivially by conjugation on diagonal functions. Conjugation by a diagonal local phase circuit adds a coboundary \(\delta_G f\). The exact scalar onsiteability problem is therefore a question about \(H^1(G,\mathcal Q)\).

### Two acyclicity facts

First, \(\mathcal M\) is a direct sum of translation-induced modules. Indeed, the anchored decomposition identifies it as the direct sum of the nonempty support components. Every finite nonempty support has trivial translation stabilizer. Grouping support components by translation orbit gives modules of the form

\[
\mathbb Z[T]\otimes_{\mathbb Z}B_S
\]

for abelian groups of phase-coordinate slots \(B_S\), each a finite direct sum of copies of \(A\). This decomposition need not respect the \(G\)-action; it is used only for translation homology. In particular the spatial Koszul complex is exact:

\[
0\longrightarrow\mathcal M
\xrightarrow{\ d_2\ }\mathcal M^2
\xrightarrow{\ d_1\ }\mathcal M
\longrightarrow\overline{\mathcal Q}
\longrightarrow0,
\]

\[
d_1(a_x,a_y)=(t_x-1)a_x+(t_y-1)a_y,
\qquad
d_2b=\bigl(-(t_y-1)b,(t_x-1)b\bigr).
\]

Second, \(\mathcal F\) is acyclic for Tate cohomology of the finite group \(G\). For every nonempty finite \(S\), the action on \(X^S\) is free, so \(\operatorname{Map}(X^S,A)\) is a finite direct sum of coinduced \(G\)-modules. Its Tate cohomology vanishes in every degree. The directed union defining \(\mathcal F\) preserves this vanishing because a finite-group complete resolution can be chosen with finitely generated free terms. The empty support adds no exception: constants already lie in every nonempty-support function module.

The exact sequence

\[
0\longrightarrow A\longrightarrow\mathcal F
\longrightarrow\mathcal M\longrightarrow0
\]

therefore gives a translation-equivariant derived identification

\[
\widehat C^\bullet(G,\mathcal M)
\simeq\widehat C^\bullet(G,A)[1].
\]

This is an identification of complexes in the derived category of translation modules, not a claim that a chosen contracting homotopy is translation invariant.

### Cohomology computation

Tensor the last identification with the bounded spatial Koszul complex. The exact Koszul resolution of \(\overline{\mathcal Q}\) identifies the left total complex with \(\widehat C^\bullet(G,\overline{\mathcal Q})\). On the right, translations act trivially on \(A\), so all spatial differentials vanish. Consequently

\[
\widehat H^n(G,\overline{\mathcal Q})
\cong
\widehat H^{n+1}(G,A)
\oplus\widehat H^{n+2}(G,A)^2
\oplus\widehat H^{n+3}(G,A).
\]

Translation coinvariants of the short exact sequence above give

\[
0\longrightarrow A\longrightarrow\mathcal Q
\longrightarrow\overline{\mathcal Q}\longrightarrow0.
\]

The initial injection follows also by evaluating a spatial divergence on a uniform configuration. Under the displayed decomposition, its connecting map

\[
\widehat H^n(G,\overline{\mathcal Q})
\longrightarrow\widehat H^{n+1}(G,A)
\]

is projection onto the spatial degree-zero summand. One way to track this map is to apply the spatial Koszul complex to \(0\to A\to\mathcal F\to\mathcal M\to0\), then augment to the coinvariant short exact sequence. Naturality identifies the connecting map with the augmentation of the \(A\)-Koszul complex, which is exactly that projection.

The projection is surjective in every degree, so the long exact sequence yields

\[
\boxed{\;
H^1(G,\mathcal Q)
\cong H^3(G,A)^2\oplus H^4(G,A).
\;}
\]

This computation retains locality throughout: \(\mathcal F\) contains functions with finite support, and \(\mathcal Q\) identifies only finite sums of spatial differences. There is no unrestricted configuration-dependent phase hidden in the result.

The two \(H^3\) factors are weak, direction-dependent classes. The \(H^4\) factor is the strong scalar anomaly. An onsite character density produces no extra summand: on a free local \(G\)-set, it is already the coboundary of a one-site phase function.

### Blocking removes the weak class

For blocking by \(N\) in both directions, put

\[
\mathcal Q_N=\mathcal F_{\langle t_x^N,t_y^N\rangle},
\qquad
N_i=1+t_i+\cdots+t_i^{N-1}.
\]

The same microscopic phase rule, viewed on the larger unit cell, is represented by the norm map \([f]\mapsto[N_xN_yf]\). Its chain map on the two spatial Koszul complexes is

\[
\begin{array}{c|c}
\text{spatial degree}&\text{map}\\ \hline
0&N_xN_y\\
1&\operatorname{diag}(N_y,N_x)\\
2&1.
\end{array}
\]

The identities \(t_i^N-1=N_i(t_i-1)\) verify this directly. On the constant-coefficient decomposition, the weak classes therefore multiply by \(N\), while the strong class is unchanged:

\[
(\eta_x,\eta_y,\nu_4)
\longmapsto(N\eta_x,N\eta_y,\nu_4).
\]

Positive-degree cohomology of a finite group is annihilated by its order. Taking \(N\) divisible by \(|G|\) kills both weak classes. If the strong class vanishes, the blocked crossed cocycle is a coboundary in \(\mathcal Q_N\). Hence there is a genuinely finite-support phase function \(f\in\mathcal F\) such that

\[
d_N(g)=\delta_G[f](g).
\]

Put \(F_L=\sum_{x\in\mathcal T_{N,L}}t_xf\) and \(C_L=\exp(-2\pi iF_L)\), where \(\mathcal T_{N,L}\) is the set of blocked-cell translations on the torus. The translates of \(f\) give a product of bounded-support diagonal gates for \(C_L\); a finite coloring schedules them in uniformly many layers. Since \(\delta_Gf(g)=g f-f\), the phase of \(C_L^\dagger U_L(g)C_L\) is \(d_N(g)-\delta_GF_L(g)\). It is a spatial divergence and telescopes exactly on every sufficiently large compatible torus. Thus \(C_L^\dagger U_L(g)C_L=R_L(g)\), including all scalar phases. The circuit is even because it is diagonal in a parity eigenbasis.

### Identification of the strong descent

The strong class can be extracted without the derived notation. Lift the crossed cocycle to local phase densities \(d\in C^1(G,\mathcal F)\). Since it is a cocycle in \(\mathcal Q\), choose local edge densities \(a\in C^2(G,\mathcal F^2)\) with

\[
\delta_Gd=d_1a.
\]

Pass to \(\mathcal M\). Exactness of the spatial Koszul complex supplies a corner density \(\bar b\in C^3(G,\mathcal M)\) such that

\[
\delta_G\bar a=d_2\bar b.
\]

Injectivity of \(d_2\) gives \(\delta_G\bar b=0\). Lift \(\bar b\) to \(b\in C^3(G,\mathcal F)\). Then

\[
\omega=\delta_Gb\in C^4(G,A)
\]

is a constant-valued \(4\)-cocycle. Changing lifts changes \(\omega\) by a coboundary; changes of \(a\) by a spatial cycle are \(d_2\)-boundaries in \(\mathcal M\) and have the same effect. This is the \(H^4\) component above.

For a rectangular disk, summing \(\delta_Gd=d_1a\) is discrete integration by parts: the multiplication defect is the product of the diagonal edge gates \(a\). Restricting that product to a boundary interval and using \(\delta_G\bar a=d_2\bar b\) localizes its associator to the endpoint/corner gates \(b\), up to scalar line-density terms. Those line-density terms are closed \(3\)-cochains and do not alter \(\delta_Gb\). All these operators are diagonal and even. Their mutual conjugations are trivial, so the source's canonically factorized \(\Delta_l\) is \(1\); its equation (57) becomes exactly the group coboundary of the corner phase \(b\). Thus the extracted scalar cocycle is \(\omega\), up to the orientation convention and a coboundary. Vanishing is independent of either.

This establishes the canonical-scalar-zero nearly-onsite subclass. By itself, it does not show that an arbitrary witness to \(\mathsf Z\) produces these canonical choices, or that a general action can be transformed into this form. The later comparison lemma supplies the first passage; the general non-scalar sewing construction must supply the second.

## Conditional local parity correction

The same computation gives an exact algebraic result for a parity stage proposed by the local sewing route. This result is conditional on obtaining the stated local parity data from the operator construction; it does not assume that this geometric step has been established.

Use \(A=\mathbb Z_2\) and the same free local \(G\)-set, local function module \(\mathcal F\), and translation coinvariant module \(\mathcal Q\). Let

\[
\mathcal D=\ker(\mathcal F\longrightarrow\mathcal Q)
=\operatorname{im}d_1
\]

be the module of local densities whose total on every sufficiently large compatible torus is zero. Suppose residual vertex operators have a parity density

\[
\epsilon\in Z^1(G,\mathcal D).
\]

Here the crossed \(1\)-cocycle condition is a literal per-vertex parity identity, and the condition \(\epsilon(g)\in\mathcal D\) expresses even total parity for every configuration. Suppose further that changing an edge lift by a local, even operator with odd endpoint factors allows the transformation

\[
\epsilon\longmapsto\epsilon+\delta_G(d_1\zeta),
\qquad \zeta\in\mathcal F^2.
\]

These are exactly the algebraic parity conditions reported by the local sewing route.

Since \(\mathcal F\) is Tate-acyclic, the sequence

\[
0\longrightarrow\mathcal D\longrightarrow\mathcal F
\longrightarrow\mathcal Q\longrightarrow0
\]

gives

\[
H^1(G,\mathcal D)
\cong\widehat H^0(G,\mathcal Q)
\cong H^2(G,\mathbb Z_2)^2\oplus H^3(G,\mathbb Z_2).
\]

Using Tate degree zero in the middle is essential: ordinary invariants of \(\mathcal F\) do not vanish. The previous spatial Koszul calculation applies in every Tate degree and gives the second isomorphism.

The norm map for blocking multiplies the two weak \(H^2\) classes by \(N\) and leaves the strong \(H^3\) class unchanged. After \(N\) divisible by \(|G|\), vanishing of the strong class therefore implies

\[
\epsilon=\delta_G z,\qquad z\in\mathcal D.
\]

By definition \(z=d_1\zeta\) for a pair of finite-support local functions \(\zeta\). Thus precisely the allowed edge endpoint redefinition can make every vertex factor even, with a uniform locality bound after enlarging the mesoscopic block. No infinite-support redefinition is introduced.

The strong class has a shifted descent formula. Choose

\[
\epsilon=d_1a,\qquad a\in C^1(G,\mathcal F^2).
\]

After passing to \(\mathcal M=\mathcal F/A\), solve

\[
\delta_G\bar a=d_2\bar b,\qquad
\bar b\in C^2(G,\mathcal M).
\]

Then \(\delta_G\bar b=0\). A lift \(b\in C^2(G,\mathcal F)\) produces the constant cocycle

\[
\delta_Gb\in Z^3(G,\mathbb Z_2).
\]

If the residual vertex parity comes from the original edge and endpoint restriction calculus, matching this rectangular descent to the original associator parity identifies the strong class with \(n_3\). That matching belongs to the operator sewing route. The algebraic correction theorem above is complete under its stated local-data hypotheses.

## Residual endpoint parity freedom

The canonical scalar \(H^4\) class need not remain fixed when a different fermionic parity trivialization is chosen. This matters because the problem's predicate \(\mathsf Z\) is existential over one compatible sequence of restrictions. The scalar theorem above is therefore stated for canonical scalar zero, rather than claiming that \(\mathsf Z\) automatically implies that stronger condition.

For the local parity problem, two solutions differ by an invariant zero-total parity density \(z_0\in\mathcal D^G\). The same Tate calculation gives

\[
\widehat H^0(G,\mathcal D)
\cong\widehat H^{-1}(G,\mathcal Q)
\cong H^1(G,\mathbb Z_2)^2\oplus H^2(G,\mathbb Z_2).
\]

In particular every strong class \(\chi\in H^2(G,\mathbb Z_2)\) has a finite-support representative \(z_0\in\mathcal D^G\), with an edge primitive \(z_0=d_1\zeta_0\). The strong factor is the freedom to change an endpoint parity \(2\)-cochain by a closed \(\chi\). The local sewing route provides an explicit triangular representative and Stokes descent for this identification.

### Direct calculation with the prescribed \(\Delta_l\)

Here is a lattice calculation of the scalar change caused by this closed endpoint parity cochain. It can be performed on an independent allowed graded-regular ancillary system, so it also applies when stacked with any previous restriction data whose endpoint associators are even.

In a parity eigenbasis of \(K=\mathbb C[G_f]\), label states by \(|b,\epsilon\rangle\), with \(b\in G\) and \(\epsilon\in\mathbb Z_2\). For a normalized section and extension cocycle \(\omega_2\),

\[
R(s(g))|b,\epsilon\rangle
=(-1)^{\epsilon\omega_2(g,b)}|gb,\epsilon\rangle,
\qquad
R(p)|b,\epsilon\rangle=(-1)^\epsilon|b,\epsilon\rangle.
\]

The even uniform vector in the \(\epsilon=0\) sector is invariant. Let \(\gamma\) be the odd self-adjoint unitary that flips \(\epsilon\) and leaves \(b\) unchanged. Then

\[
R(s(g))\gamma R(s(g))^\dagger
=(-1)^{t_g(b)}\gamma,\qquad
t_g(b)=\omega_2(g,g^{-1}b).
\]

The projective section law on this odd operator gives

\[
\delta_Gt(g,h)=\omega_2(g,h)
\]

as a constant function of \(b\).

For a boundary interval with endpoints \(l,r\) and an interior split point \(m\), put

\[
A=\gamma_l\gamma_r,\qquad B=\gamma_l\gamma_m.
\]

Choose an interval representative of the identity boundary defect

\[
\Omega_I(g,h)=A^{\chi(g,h)}.
\]

This is an allowed restriction of an identity circuit: a product of nearest-neighbor even Majorana-pair gates telescopes to its two endpoints, while the corresponding circuit on the full circle is a scalar that can be normalized to \(1\). The required interval factorization is

\[
\Omega_L(k,l)=B^{\chi(k,l)},\qquad
\Omega_R(k,l)=(\gamma_m\gamma_r)^{\chi(k,l)},
\qquad
\Omega_I=\Omega_L\Omega_R.
\]

All Majoranas can be placed just inside the disk collar, so the disk's onsite parity acts on both endpoints of every even factor.

Because \(\delta\chi=0\), the interval associator factors into even endpoint operators. A choice for its left factor is

\[
\Gamma_l(g,h,k)
=(-1)^{t_g(b_l)\chi(h,k)}\,\rho(g,h,k),
\]

where

\[
\rho(g,h,k)=
(-1)^{[\chi(g,h)+\chi(gh,k)-\chi(h,k)-\chi(g,hk)]/2}.
\]

The numerator is an even integer. It is minus the integer coboundary of the \(0/1\) lift of \(\chi\), so \(\rho\) is a scalar \(3\)-cocycle. Assigning this carry phase differently between the endpoints changes only a coboundary in the final scalar index.

The source's prescribed \(\Delta_l\) is not adjustable. Here \(AB=-BA\), since the two even bilinears share exactly one Majorana. The onsite conjugation factors are diagonal functions of the bosonic labels and commute with all these bilinears. Consequently the prescribed expression gives

\[
\Delta_l(g,h;k,l)
=(-1)^{\chi(g,h)\chi(k,l)}.
\]

In the scalar four-cocycle formula, conjugation by the \(\Omega_I\) factors acts trivially on \(\Gamma_l\), because the latter is even and depends only on bosonic labels. Its group coboundary contributes

\[
\delta_G(t\cup\chi)
=(\delta_Gt)\cup\chi
=\omega_2\cup\chi.
\]

The scalar carry contributes nothing in degree four. The resulting change is therefore

\[
\boxed{\quad
[\nu_4']-[\nu_4]
=\frac12[\chi\cup\chi+\omega_2\cup\chi]
\quad\text{in }H^4(G,\mathbb R/\mathbb Z).
\quad}
\]

This derives the expected \(\tfrac12(\mathrm{Sq}^2+\omega_2\cup)\) operation directly from the interval-factorization prescription. It does not use a continuum equivalence or the forbidden replacement \(n_2\sim n_2+\omega_2\). The same operation appears in the related SPT literature; see [Bulmash–Barkeshli, Section IV.B.4, equation (60)](https://link.aps.org/accepted/10.1103/PhysRevB.105.155126), but that literature is not needed for the calculation above.

### Allowed circuit realization

Given an invariant density \(z_0=d_1\zeta_0\), introduce the graded-regular ancillas above and take a fixed ordering of controlled even edge gates

\[
C_{\zeta_0}
=\prod_{e=(v,w)}(\gamma_v\gamma_w)^{\zeta_{0,e}(\boldsymbol b)}.
\]

A bounded coloring gives a uniformly bounded-depth circuit. Its Majorana monomial toggles local parity \(z_{0,v}(\boldsymbol b)\). Since this density is invariant under simultaneous \(G\)-translation of the labels, the Majorana monomials in

\[
C_{\zeta_0}^\dagger
R(g)C_{\zeta_0}R(g)^\dagger
\]

cancel pairwise. The result is a diagonal phase function of the bosonic labels: commutations of overlapping edge gates supply scalar signs, and the nonsplit reference action supplies the factors \((-1)^{t_g(b_v)z_{0,v}}\). Thus conjugating the onsite reference by this allowed even circuit produces another nearly-onsite action.

The triangular Stokes construction from the local sewing route identifies the circuit's endpoint redefinition with the prescribed \(\chi\), rather than merely with an abstract isomorphic \(H^2\) group. Combined with the calculation above, it realizes the same quadratic scalar shift by permitted finite-depth conjugation. Therefore a canonical scalar class in the image of this quadratic operation can be removed after adding allowed onsite fermionic ancillas, even when it cannot be removed by a diagonal circuit alone.

### Comparison lemma

Consider two compatible restriction systems for the same action, each with full multiplication-defect index \(1\) and even endpoint associators. Pass to a common finite onsite stabilization if their QCA calculus uses different auxiliary spaces. Use a common padded disk supporting both restrictions, with \(P_D\) its full local grading operator. Uniform collar padding changes no interior action and permits every even collar operator below to commute with \(P_D\).

Write

\[
U_D'(g)=B_gU_D(g).
\]

Then \(B_g\) is an even boundary QCA. If \(r_g\) denotes its full fermionic index, the two multiplication defects obey

\[
\Omega'(g,h)=B_g\,{}^gB_h\,\Omega(g,h)\,B_{gh}^{-1},
\qquad
1=\frac{r_gr_h}{r_{gh}}.
\]

Internal unitary conjugation preserves the boundary orientation and index. Thus \(r:G\to\mathbb Q_+\cup\sqrt2\,\mathbb Q_+\) is a homomorphism. The index group is torsion-free and \(G\) is finite, so \(r_g=1\) for every \(g\). Ordinary one-dimensional index calculus therefore makes every \(B_g\) an even collar FDQC after bounded onsite stabilization.

Choose interval truncations \(\bar B_g\), with their cutoffs shifted a bounded distance from the old interval endpoints, and transport the interval multiplication defect by

\[
\Omega_I^B(g,h)
=\bar B_g\,{}^g\bar B_h\,\Omega_I(g,h)\,\bar B_{gh}^{-1}.
\]

This agrees with \(\Omega'\) away from the interval endpoints. The bosonic invariance calculation in [Kawagoe–Shirley, Appendix D.2, equations (112)–(129)](https://arxiv.org/html/2507.07430v2#A4.SS2) gives transported endpoint operators and uses the interval-factorized \(\Delta_l\) throughout. Its cancellation identities apply to the present even fermionic operators unchanged: disjoint even factors commute, conjugations preserve parity, and the original \(\Gamma_l\) is even. In particular the transported \(\Gamma_l^B\) is even and

\[
[\nu_4^B]=[\nu_4].
\]

Compare the transported interval defect with the interval defect chosen in the second system:

\[
\Omega_I'(g,h)
=\Lambda_l(g,h)\Lambda_r(g,h)\Omega_I^B(g,h).
\]

The quotient is supported at the two endpoints. Since it is even, its two endpoint factors can be chosen homogeneous with the same parity \(\chi(g,h)\). Taking parity in the associator relation gives

\[
n_3'=n_3^B+\delta\chi.
\]

Both sides vanish, so \(\chi\) is a \(2\)-cocycle.

To determine the scalar change, tensor an independent allowed graded-regular ancillary system, and give its identity boundary defect the interval representative \(A^{\chi(g,h)}\) calculated above. The product endpoint redefinitions now have parity \(\chi+\chi=0\). For even endpoint redefinitions, the exact cancellation in [Kawagoe–Shirley, Appendix D.1, equations (98)–(111)](https://arxiv.org/html/2507.07430v2#A4.SS1) applies; its use of the prescribed \(\Delta_l\) leaves only the coboundary caused by endpoint scalar rephasing.

All original and ancillary endpoint associators are even, so the scalar classes add under this tensor product without a graded interchange term. The ancillary change was computed explicitly as \(T_{\omega_2}\chi=\tfrac12(\chi\cup\chi+\omega_2\cup\chi)\). The even comparison therefore implies

\[
[\nu_4']-[\nu_4]=T_{\omega_2}[\chi].
\]

The sign of the ancillary contribution is immaterial because \(T_{\omega_2}[\chi]\) is \(2\)-torsion. This proves that, after full-index trivialization, the residual scalar indeterminacy between two even-associator systems is exactly accounted for by a closed endpoint parity cochain and an ordinary scalar coboundary. It is a comparison of lattice restrictions, not an identification with unrestricted continuum anomaly data.

### Consequence for the nearly-onsite subclass

Return to an action \(U=DR\) satisfying the hypotheses of the local scalar theorem, and assume an existential witness to \(\mathsf Z\). Its canonical diagonal restrictions have full index \(1\), even associators, and a scalar class \(\nu_{\rm can}\). Compare them with the witness, whose scalar class is zero. The lemma gives

\[
\nu_{\rm can}=T_{\omega_2}\chi
\]

for some closed endpoint parity cochain \(\chi\).

Add the allowed graded-regular ancillary action used in the Majorana texture construction. Conjugating that onsite ancillary action by \(C_{\zeta_0}\) produces a nearly-onsite ancillary action with canonical scalar class \(T_{\omega_2}\chi\). The equality of this class with the endpoint calculation follows from the explicit triangular Stokes descent in the local sewing route. Stacking the two nearly-onsite actions therefore gives canonical scalar class zero, since the quadratic class is \(2\)-torsion.

Apply the local scalar theorem to the stacked action. Its weak classes vanish after a finite blocking, and a diagonal even circuit removes its remaining local phase. Composing that circuit with the ancillary Majorana texture circuit gives a permitted parity-even onsiteability circuit for the original action with honest onsite ancillas. Every step preserves exact finite-volume group laws.

Thus the nearly-onsite subclass satisfies the desired sufficiency implication for the full compatible predicate \(\mathsf Z\), not merely for its stronger canonical-scalar-zero condition. The distinction remains essential in the proof: the intermediate scalar theorem uses canonical zero, while the comparison lemma and fermionic texture circuit supply the additional passage from an arbitrary compatible witness.
