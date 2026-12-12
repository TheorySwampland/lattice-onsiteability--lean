# Local sewing reduction

Status: exploratory construction, 2026-11-15. The face and edge reduction below gives explicit local controlled gates. The parity step is expressed through the local cochain theorem developed in [the constructive route](constructive-route.md), and its relation to the restriction index is derived by parity descent. The residual endpoint choice is realized by an explicit Majorana circuit. This is a proposed proof of reduction to a nearly onsite scalar action retaining the compatible witness, not an independently reviewed theorem.

The authoritative formulation is [Physics Atlas 96](../input/96-fermionic-lattice-onsiteability.md). Throughout, all physical operators are on the full graded algebra. A fixed homogeneous product basis for bosonic control registers is used only to describe controlled circuits; no diagonal form of the original symmetry is assumed.

## Reference action and covariance

After the allowed regular stabilization, choose an honest onsite action \(R\) on the same graded physical space as the stabilized original action \(A\), with

\[
A(p)=R(p)=P.
\]

This step and its allowed invariant ancillary vector are constructed in [the relative absorption lemma](constructive-route.md#relative-absorption-lemma). Add bosonic regular \(G_b\) registers on the faces of a mesoscopic square cellulation. Let \(\boldsymbol b\) be their configuration and let \(X_{\bar h}\) shift every label by \(\bar h\).

For a controlled even circuit

\[
C=\sum_{\boldsymbol b}C(\boldsymbol b)\otimes|\boldsymbol b\rangle\langle\boldsymbol b|,
\]

define the physical covariance defect

\[
S_h(\boldsymbol b)=C(\bar h\boldsymbol b)^\dagger
A(h)C(\boldsymbol b)R(h)^\dagger.
\]

It obeys the exact crossed groupoid identity

\[
S_g(\bar h\boldsymbol b)\,
{}^{R(g)}S_h(\boldsymbol b)=S_{gh}(\boldsymbol b).
\]

Moreover \(S_p=1\), and \(S_{ph}=S_h\). Although \(R\) is a representation of \(G_f\), its conjugation action on even operators factors through \(G_b\). This is why the argument can use free \(G_b\) label tuples for a nonsplit extension.

## Face gate

Choose a mesoscopic scale \(M\), eventually larger than every physical propagation bound introduced below. Use translated prototypes of the compatible disk restrictions in the vanishing condition on the square faces. For a face \(f\), a section \(s:G_b\to G_f\), and label \(b_f\), set

\[
C_f(b_f)=A_f(s(b_f))R_f(s(b_f))^\dagger.
\]

Take \(C_0(\boldsymbol b)\) to be a fixed finite-color ordered product of these face gates. Their physical circuit depth and range are uniformly bounded before controls are included: each disk restriction has the stipulated uniform bound, and a bounded-valence cellulation has a finite coloring. Deep inside a face, \(C_f\) agrees with \(A(s(b_f))R(s(b_f))^\dagger\). Consequently \(S_h^{(0)}(\boldsymbol b)\) acts trivially on the physical algebra away from the collar network of edges and vertices.

Control registers can be located at face centers. Their inclusion enlarges a controlled gate's diameter to at most a fixed multiple of \(M\), and gates sharing a register can be serialized within one face. Since \(M\) is fixed independently of the torus size, this still gives uniformly bounded depth and range. For proving separation of physical vertex residues, the relevant bound is the propagation on the physical algebra for each fixed label configuration; this remains independent of \(M\).

## Edge index lemma

Consider a long open edge, far from its endpoints. Denote the adjacent face labels by \((a,b)\). Only these labels enter the physical germ of \(S_h^{(0)}\) there. Disk truncations on the two sides provide germs \(A_+(g)\), \(A_-(g)\), which act by the original symmetry inside their respective faces and trivially on the opposite side. All statements in this paragraph are local statements away from the endpoints; they can be read on a sufficiently large finite patch.

Work modulo strip-supported finite-depth circuits. The full one-dimensional fermionic QCA index of a strip germ is valued in

\[
F=\mathbb Q_+\cup\sqrt2\,\mathbb Q_+.
\]

Three facts determine the needed index.

* The multiplication defects of \(A_+\) and \(A_-\) have index one, by the first clause of \(\mathsf Z\). Section-dependent local parity factors have index one as well.
* Opposite-side support-adapted circuit truncations commute modulo a strip circuit. To see this, separate each finite-depth circuit into its gates far from the common boundary and a collar circuit. The far parts commute with the entire opposite-side circuit, leaving the commutator of the collar parts. The same argument handles the fixed finite coloring of face restrictions.
* Conjugation by any of these bounded-range germs preserves the strip index, after a bounded collar enlargement.

Put \(B(g)=A_+(g)A_-(g)\). The difference between \(A(g)\) and \(B(g)\) is supported in the edge strip. Write its index as \(e(g)\). The preceding facts imply

\[
e(gh)=e(g)e(h),\qquad e(p)=1.
\]

Thus \(e\) factors through a homomorphism \(G_b\to F\). The group \(G_b\) is finite and \(F\) is torsion-free, so \(e(g)=1\) for every \(g\). An exact equality of complementary restrictions is unnecessary.

The same index calculation applied to

\[
C_0(\bar h a,\bar h b)^\dagger A(h)C_0(a,b)R(h)^\dagger
\]

now cancels the two disk germs using their index-one multiplication defects. Hence every open-edge germ \(S_h^{(0)}(a,b)\) has full index one.

This argument can be formulated on a finite collar graph without extending any edge to an infinite line. Put \(B(g)=\prod_f A_f(g)\), in the same finite coloring, with the same label \(g\) on every face. Then \(E(g)=A(g)B(g)^{-1}\) is an actual bounded-propagation automorphism supported on the collar graph. The one-dimensional support-algebra index at a cut in the middle of a long edge depends only on a fixed neighborhood of that cut. For \(M\) sufficiently large, the branch vertices are outside that neighborhood, so the usual local index formula, multiplicativity and index-one circuit normal form apply. The defect \(B(g)B(h)B(gh)^{-1}\), modulo the prescribed local parity factor, has index one at this cut by the face-defect and commutator calculation. Hence the cut index of \(E(g)\) is the homomorphism \(e\) above. The bounds in this use of the one-dimensional calculus depend on strip width, propagation and local dimension, not on edge length. Endpoint discrepancies are left for the vertex step.

The support-adapted circuit property used here is the ordinary gate-truncation property of the input calculus. If collar modifications are first described as boundary QCAs, they must be realized by the permitted stabilized circuit truncations before applying the commutator argument. The claim is not that every unitary which merely acts trivially outside a half-plane automatically has such a support-adapted decomposition.

## Explicit edge primitive

The diagonal \(G_b\) action on pairs \((a,b)\) is free. Its orbit representative is \((1,a^{-1}b)\). Define, as an open-edge germ,

\[
F_e(a,b)=S_{s(a)}^{(0)}(1,a^{-1}b).
\]

The groupoid identity, together with \(S_p=1\) and evenness, gives

\[
F_e(\bar h a,\bar h b)
=S_h^{(0)}(a,b)\,{}^{R(h)}F_e(a,b)
\]

away from the edge endpoints. By the edge index lemma, all the finitely many \(F_e(a,b)\) have full index one. The ordinary one-dimensional index theorem therefore supplies parity-even finite-depth representatives on the open edge after bounded onsite stabilization. Their physical depth, range and local dimensions can be bounded independently of the edge length. Choose such a representative for every pair of labels and every edge orientation, then translate these prototypes across the cellulation.

Let \(C_1(\boldsymbol b)\) be their controlled product in a finite coloring. The transformed defect

\[
S_h^{(1)}(\boldsymbol b)=C_1(\bar h\boldsymbol b)^\dagger
S_h^{(0)}(\boldsymbol b)\,{}^{R(h)}C_1(\boldsymbol b)
\]

is the identity on the physical interiors of faces and edges. Choose \(M\) larger than the physical propagation bounds of these representatives. The remaining physical support consists of separated vertex neighborhoods.

It is essential to use the index-one representatives before choosing \(M\). Replacing an arbitrary edge QCA by one gate of diameter \(M\) would generally couple the two endpoints and would not justify the separated vertex reduction.

## Vertex factorization

For fixed labels, \(S_h^{(1)}\) has bounded propagation and is supported on separated vertex neighborhoods. Therefore it preserves each local full matrix algebra and factors, up to a scalar, into homogeneous vertex unitaries:

\[
S_h^{(1)}(\boldsymbol b)
=\phi_h(\boldsymbol b)\prod_v V_v(h;\boldsymbol b_{N_v}).
\]

The finite set \(N_v\) of controlling face labels is uniformly bounded. A fixed choice of local implementer for each finite label tuple makes the factors local functions of those labels. The groupoid identity holds at each vertex modulo a scalar.

Let

\[
\epsilon_v(h;\boldsymbol b)=\deg V_v(h;\boldsymbol b)\in\mathbb Z_2.
\]

Taking degree removes the projective scalar, giving a crossed \(G_b\) one-cocycle. Since the full physical defect is even,

\[
\sum_v\epsilon_v(h;\boldsymbol b)=0
\]

on every sufficiently large compatible torus and every label configuration. Thus the parity density belongs to the spatial divergence module \(D\) of local \(\mathbb Z_2\)-valued functions, and

\[
\epsilon\in Z^1(G_b,D).
\]

The statement that a density with zero sum on all such tori is a divergence follows by anchored finite-support decomposition: for each nonempty support shape, all coefficients in its translation orbit must sum to zero; the constant coefficient is zero as well. This is the same local density detection used in the scalar cochain analysis.

## Parity descent and the complex fermion layer

The local cochain computation gives

\[
H^1(G_b,D)
\cong H^2(G_b,\mathbb Z_2)^{\oplus2}
\oplus H^3(G_b,\mathbb Z_2).
\]

The first two terms are weak terms. Bounded blocking by a multiple of \(|G_b|\) removes them. The strong degree-three term has a direct restriction-calculus interpretation.

Choose a local edge cochain \(a\) with

\[
\epsilon=\operatorname{div}a.
\]

Introduce a local odd unitary \(\gamma_v\) at each vertex, using an allowed graded regular ancilla if needed. The parity pattern of the vertex factors is represented by even edge gates

\[
\bigl(\gamma_{s(e)}\gamma_{t(e)}\bigr)^{a_e(h;\boldsymbol b)}.
\]

After factoring these out, every remaining physical vertex gate is even. Taking the group coboundary gives \(\operatorname{div}(\delta a)=0\). After removing the weak term, write

\[
\delta a=\operatorname{curl}b.
\]

Then \(\operatorname{curl}(\delta b)=0\), so \(\delta b\) is a spatially constant \(\mathbb Z_2\)-valued three-cocycle. It is the strong component above.

To relate it to \(n_3\), perform the circuit restriction on the displayed edge-gate representation. Odd endpoint factors cancel at every interior vertex. On a disk cutoff, the uncancelled parity transport lies on its boundary. The multiplication defect is described by \(\delta a\); replacing this closed edge flow by elementary plaquette curls expresses its boundary parity transport through \(b\). On a subsequent interval cutoff, the associator has uncancelled endpoint degree \(\delta b\). This is precisely the parity of \(\Gamma_l\) in the source's interval-associator definition. Changing the local edge-flow representatives changes it by a group coboundary, as allowed in that definition.

Here is a fixed-cutoff formulation of that cancellation. Use the physical vertex graph as the one-skeleton of a square cellular complex, and work over \(\mathbb Z_2\), so orientation signs can be omitted. Write \(\partial_1\) for edge-to-vertex incidence and \(\partial_2\) for face-to-edge incidence. The cochains \(a_h\) are edge coefficient fields, the cochains \(b_{g,h}\) are face coefficient fields, and

\[
\epsilon=\partial_1a,\qquad
\delta_G a=\partial_2b,\qquad
\delta_G b=\kappa\in C^3(G_b,\mathbb Z_2).
\]

The last coefficient field is spatially constant. For a finite rectangular disk subcomplex \(D\), let \(R_E\) retain its edges and \(R_F\) retain its faces. Define the boundary-collar chain

\[
t_D(b)=R_E\partial_2b-\partial_2R_Fb.
\]

Interior faces cancel in this expression. The degree pattern of the disk multiplication defect is

\[
\partial_1R_E\delta_Ga
=\partial_1R_E\partial_2b
=\partial_1t_D(b),
\]

using \(\partial_1\partial_2=0\). A product of homogeneous vertex unitaries with this degree pattern differs from the Majorana pair-gate product \(C(t_D(b))\) only by even vertex factors and a scalar. Therefore choose this as the parity-carrying part of the boundary circuit representative.

Choose an interval \(I\) on the rectangular boundary and retain its boundary edges with \(R_I\). In the source's associator product, conjugations preserve degree and all non-parity factors are even at each physical vertex. Thus the endpoint degree pattern is

\[
\partial_1R_I t_D(\delta_G b)
=\partial_1R_I t_D(\kappa).
\]

Since \(\kappa\) is constant, \(\partial_2\kappa=0\) on the full plane and \(t_D(\kappa)=\partial_2R_F\kappa\) is \(\kappa\) times the disk boundary cycle. Its restriction to \(I\) is a path with boundary

\[
\kappa\,(\delta_l+\delta_r).
\]

Equivalently, the actual Majorana factors telescope to \(\gamma_l^\kappa\gamma_r^\kappa\), up to a scalar and even endpoint factors. Hence \(\deg\Gamma_l=\kappa\), as claimed.

All coefficient functions here have finite label support. In constructing the disk restriction, cut the physical pair and vertex gates at \(D\), but cut the onsite \(R\) action and control-label shift at a fixed enlarged disk containing every label support appearing in \(a,b\) and the physical representatives. This makes their group conjugation the ordinary \(\delta_G\) throughout the retained gates. The extra onsite annulus obeys the group law exactly and contributes no multiplication defect. This is an allowed uniformly bounded collar change and avoids silently replacing a partially shifted label by a globally shifted one.

Even vertex gates cannot change this degree calculation: every one of their physical factors is even at its vertex, including after onsite \(R\)-conjugation. Nonsplit section factors can produce scalar signs, but cannot change a fermion degree. Thus the strong component is the source \([n_3]\), independently of the remaining scalar layer.

When \([n_3]=0\), the local cochain theorem gives a finite-support solution

\[
\epsilon=\delta z,\qquad z=\operatorname{div}\zeta.
\]

Use the controlled even edge gates \((\gamma_{s(e)}\gamma_{t(e)})^{\zeta_e(\boldsymbol b)}\). Their physical product has vertex degree \(z_v\). Conjugating the covariance defect by their product changes its vertex degree by \(\delta z\), so all the resulting vertex factors are even. These are allowed local gates; a finite coloring schedules them with a size-independent depth. Their controls may use a larger finite neighborhood, which merely enlarges the final fixed locality bound.

## Explicit vertex primitive

Once all \(V_v\) are even, choose one distinguished adjacent label \(a\) in each vertex tuple \(t\), and let \(t_0=a^{-1}t\). Set

\[
F_v(t)=V_v(s(a);t_0).
\]

The projective groupoid identity gives

\[
F_v(\bar h t)
\doteq V_v(h;t)\,{}^{R(h)}F_v(t),
\]

where \(\doteq\) denotes equality up to a scalar. Controlled conjugation by the even local gates \(F_v\) therefore removes every nonscalar physical vertex factor. The remaining action has the form

\[
R(h)\otimes N_{\bar h}X_{\bar h},
\]

where \(N_g\) is a scalar diagonal unitary on the bosonic label registers.

The phase of \(N_g\) is a finite-range local functional. One way to establish this without choosing phases of vertex implementers globally is to observe that the entire residual controlled operator is a finite-depth circuit and acts trivially on all physical operators. It is consequently a locality-preserving diagonal operator on the controls. Anchored multiplicative decomposition expresses any such diagonal operator as a product of bounded-support phase functions.

This reaches the nearly onsite scalar form handled by the separate local cochain calculation. Throughout the construction, the physical action \(R\) remains onsite and honest, including for a nonsplit extension.

## Transport of the restriction data

The reduction uses only allowed onsite additions and parity-even circuits. Compatible zero restriction data transport through these operations directly. For circuit conjugation by \(W\), choose a support-adapted even truncation \(W_D\) and define the new disk restriction by conjugating the old restriction with \(W_D\). The disk multiplication defect, interval representatives and endpoint factors are conjugated by the same operator, with bounded collar enlargements. The QCA index is unchanged, endpoint degree is unchanged, and the final scalar is unchanged. Tensoring an onsite representation contributes identity multiplication defects.

Thus the final scalar action inherits the **existence** of one compatible zero restriction sequence. This does not yet imply that its canonical all-diagonal scalar extraction has zero \(H^4\) class. A different lower-layer trivialization can change that scalar class. The parity correction must retain the prescribed compatible witness, or its residual freedom must be shown to realize the change to that witness. Circuit naturality alone does not resolve this issue.

## Residual parity choice

If \(\epsilon=\delta z\) is one parity correction, every other correction has the form \(z+z_0\) with \(z_0\in D^{G_b}\). The local cochain calculation predicts, and supplies a route to prove,

\[
\widehat H^0(G_b,D)
\cong\widehat H^{-1}(G_b,Q)
\cong H^1(G_b,\mathbb Z_2)^{\oplus2}
\oplus H^2(G_b,\mathbb Z_2).
\]

Here \(Q\) is the local scalar-density module with \(\mathbb Z_2\) coefficients. The strong degree-two term has exactly the degree of the residual endpoint parity cochain in the restriction calculus. Every representative \(z_0\in D^{G_b}\) is a divergence \(z_0=\operatorname{div}\zeta_0\), so it is realized by controlled even edge-pair Majorana gates of the same kind as the original parity correction. Since \(\delta z_0=0\), these gates keep all transformed vertex factors even. They can nevertheless change the canonical scalar four-cocycle.

There is an explicit representative for every strong \(\chi\in Z^2(G_b,\mathbb Z_2)\). Let

\[
n(a,b,c)=\chi(a^{-1}b,b^{-1}c)
\]

be the associated homogeneous cocycle. Triangulate the regular-label lattice. On each triangle \(\sigma=(i,j,k)\), set

\[
z_{0,\sigma}(\boldsymbol b)=n(b_i,b_j,b_k),
\qquad
\zeta_{0,ij}(\boldsymbol b)=n(1,b_i,b_j).
\]

The homogeneous cocycle equation gives \(z_0=d_{\mathrm{sp}}\zeta_0\), and \(z_0\) is invariant under the diagonal group action. On the dual lattice, triangles carry Majoranas and \(\zeta_0\) controls even pair gates across their shared edges. This is precisely a local representative \(z_0=\operatorname{div}\zeta_0\).

Its restriction descent is explicit. Define

\[
t_h(a)=n(1,h,ha).
\]

The cocycle equations on \((1,h,ha,hb)\) and \((1,g,gh,gha)\), respectively, give

\[
\begin{aligned}
(\delta_G\zeta_0)(h;a,b)&=t_h(a)+t_h(b),\\
(\delta_Gt)(g,h;a)&=t_g(ha)+t_h(a)+t_{gh}(a)\\
&=n(1,g,gh)=\chi(g,h).
\end{aligned}
\]

In a disk restriction of the pair-gate circuit, the first identity is the cancellation of Majorana factors along the interior of the boundary interval, leaving its two endpoint factors. The second identity computes their multiplication-defect degree. Thus the circuit changes the endpoint parity two-cochain by exactly \(\chi\), with the normalized convention, rather than merely by an unspecified class in the same degree.

For a nonsplit extension, an allowed graded regular ancilla supplies an odd unitary \(\gamma\) whose conjugate by \(R(s(g))\) is a bosonic diagonal sign times \(\gamma\); the explicit construction is recorded in the constructive route. Therefore the paired-Majorana circuit is even and, because \(z_0\) is invariant, its covariance residue has no remaining odd physical factor. Its possible scalar contribution is retained, rather than discarded.

Two endpoint redefinitions with the same degree \(\chi\) differ by even endpoint operators. With even associators, the algebraic change-of-choice proof in [Kawagoe–Shirley, Appendix D.1](https://arxiv.org/html/2507.07430v2#A4.SS1) applies to these even operators and changes the scalar four-cocycle only by a coboundary. That proof uses the interval-factorization definition of \(\Delta_l\); the same prescription is retained here. Consequently the scalar cohomological change depends only on the degree \(\chi\), and the explicit circuit realizes the same change as the source endpoint redefinition.

Choose \(\chi\) to be the difference between the transported compatible endpoint choice and the one produced by an arbitrary even-vertex reduction. Apply its Majorana circuit and then repeat the even vertex primitive. The final canonical scalar extraction now has the same \(\nu_4\) class as the original compatible witness, hence zero. This is the extra step needed before applying the scalar cochain theorem.

There is no additional full-index torsor at the disk stage: the ratio of two full-index-one disk choices has index cochain \(\lambda:G_b\to F\) with \(\delta\lambda=1\). Finite \(G_b\) and torsion-free \(F\) imply \(\lambda=1\). Their remaining difference is handled by the even circuit restriction calculus, followed by the endpoint freedom just described.

## Scope of the reduction

The reduction uses the local support-algebra form of the one-dimensional index theorem, the finite-support cochain computation in the constructive route, and the parity cancellation of actual Majorana pair gates. Its delicate points are the support-adapted nature of the chosen disk truncations, the independence of the physical edge-circuit bound from \(M\), and preservation of the prescribed endpoint choice. The finite-graph index argument and the explicit \(\chi\) circuit address these points within the stipulated restriction calculus.

The result is a proposed constructive reduction: compatible zero full index and complex-fermion layer permit a finite-depth transformation to an onsite physical action times a nearly onsite bosonic scalar action, with canonical scalar four-class chosen to agree with the compatible witness. The scalar cochain theorem and finite-volume lift lemma then provide the remaining steps. All constructions and this synthesis remain pending separate review.
