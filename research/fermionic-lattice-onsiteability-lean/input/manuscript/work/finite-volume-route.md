# Finite-volume reduction

This note studies the exact finite-volume and ancillary conventions in [Physics Atlas #96](../input/96-fermionic-lattice-onsiteability.md). The statements below are direct finite-dimensional arguments. They do not prove a bound on circuit depth, and therefore do not settle the conjecture.

## Scalar correction

Suppose a parity-even circuit \(W_L\), admissible onsite ancillas \(v_x\), and honest parity-even onsite representations \(u_x\) have already been constructed such that

\[
\operatorname{Ad}\left[W_L\left(U_L(g)\widehat\otimes\bigotimes_xv_x(g)\right)W_L^\dagger\right]
=\operatorname{Ad}\left[\bigotimes_xu_x(g)\right]
\]

on the **full** finite-volume graded algebra. Assume also \(u_x(p)=P_x\). The full algebra is a matrix algebra, so equality of its inner automorphisms gives a scalar \(\chi_L(g)\) with

\[
W_L\left(U_L(g)\widehat\otimes\bigotimes_xv_x(g)\right)W_L^\dagger
=\chi_L(g)\bigotimes_xu_x(g).
\]

Both sides without \(\chi_L\) are honest representations. Consequently \(\chi_L:G_f\to U(1)\) is a character. Evaluation at \(p\), using parity-evenness of \(W_L\), gives \(\chi_L(p)=1\). Multiplying one chosen site's representation by \(\chi_L\) establishes literal unitary equality. This changes neither local dimension nor circuit bounds. The candidate allows the target representations to depend on \(L\) and need not preserve translations, so the chosen site and character introduce no forbidden convention.

Thus an exact scalar lift cannot be an additional obstruction **once an honest onsite automorphism conjugacy with the required parity has been obtained**. The qualifier is essential: the lemma does not supply the conjugacy.

## Admissible regular representation

Let \(m=|G_b|\). The left regular representation \(R_f\) of \(G_f\) acts on \(K=\mathbb C[G_f]\). Give this space grading

\[
P_K=R_f(p).
\]

Centrality of \(p\) makes every \(R_f(g)\) even. For a section \(s:G_b\to G_f\), the vectors

\[
|b,\pm\rangle=\frac{|s(b)\rangle\pm|p\,s(b)\rangle}{\sqrt2}
\]

give even and odd sectors of equal dimension \(m\). Therefore \(K\) is a permissible physical graded space: one complex fermion mode tensored with an \(m\)-dimensional bosonic space. The normalized uniform vector on \(G_f\) is both invariant and even. This proves that a nonsplit extension does not prevent the existence of an ancillary regular representation satisfying all the stated requirements.

## Representation obstruction disappears with bosonic ancillas

In fact, purely bosonic ancillas suffice to remove every obstruction visible in the global finite-dimensional representation alone. At every site append

\[
K_x=\mathbb C[G_b],\qquad v_x(g)=R_b(\bar g),
\]

where \(R_b\) is the ordinary regular representation. These are honest even ancillas with an invariant uniform vector and \(v_x(p)=1=P_{K_x}\).

Write \(d_x=\dim H_x\). Construct a target representation on \(H_x\otimes K_x\) as follows.

* If site \(x\) has no fermion mode, take \(d_x\) copies of the inflated regular representation \(R_b\). Its parity is the identity, as required.
* If site \(x\) has at least one fermion mode, its even and odd dimensions both equal \(d_x/2\). Take \(d_x/2\) copies of \(R_f\). This has total dimension \(d_xm\) and even and odd dimensions \(d_xm/2\), matching \(H_x\otimes K_x\). A parity-preserving identification therefore realizes it as an honest even representation \(u_x\) with \(u_x(p)=P_x\).

For the stabilized source representation, the regular-ancilla character vanishes unless \(g\in\{1,p\}\). If any physical fermion exists, its total parity has zero trace, so the stabilized source character also vanishes at \(p\). It is then zero at every \(g\ne1\). The target character has exactly the same property because at least one target factor is a multiple of \(R_f\). Dimensions agree at \(g=1\). If the lattice has no fermions, both source and target factor through \(G_b\), and both have character zero off \(\{1,p\}\) and full dimension at \(1,p\).

Equality of characters of finite-group complex representations proves the existence of a unitary intertwiner for every finite volume. Because source and target both send \(p\) to the same total parity, every such intertwiner commutes with parity. This construction uses a uniform ancillary dimension \(|G_b|\).

**Conclusion:** arbitrary global even unitary onsiteability is automatic after an allowed stabilization. The unresolved requirement is an intertwiner of uniformly bounded circuit depth and range. A character or multiplicity argument alone cannot refute the candidate.

## Periodic automorphism conjugacy is sufficient

The following conditional reduction also removes possible projective local lifts and the sign of the parity lift.

Assume that, after any required allowed ancillas and blocking, a fixed periodic parity-even plane circuit \(W\) conjugates \(\alpha\) to an action preserving each blocked local full matrix algebra. Choose a common square period \(r\) for \(W\), the original rule, and the blocking. Treat an entire \(r\times r\) cell as one site. The local action on a cell is inner. A local implementer \(B(g)\) may initially be homogeneous of degree \(\epsilon(g)\in\mathbb Z_2\).

Periodize the circuit on sufficiently large \(nr\times nr\) tori. Its light cones agree with the plane action, so the transformed action preserves every cell algebra. On cell parity it acts by

\[
\beta_g(P_{\rm cell})=(-1)^{\epsilon(g)}P_{\rm cell}.
\]

Its global implementation is even, so on total parity this gives \((-1)^{n^2\epsilon(g)}=1\). Arbitrarily large odd \(n\) occur in the admissible family. Hence \(\epsilon(g)=0\), and the cell implementers can all be chosen even.

Choose normalized even implementers \(B(g)\). They form a projective representation with multiplier \(c(g,h)\). Because they are even, their tensor product induces the required action on the full torus algebra. The exact transformed torus representation differs from \(B(g)^{\otimes n^2}\) only by scalars. Therefore

\[
n^2[c]=0\quad\text{in }H^2(G_f,U(1))
\]

for every sufficiently large integer \(n\). Since \(\gcd(n^2,(n+1)^2)=1\), this forces \([c]=0\). Rephase \(B\) to an honest representation \(R\). Since \(\beta_p\) is the cell grading automorphism, \(R(p)=\lambda P_{\rm cell}\); honesty and \(p^2=1\) imply \(\lambda=\pm1\). Grouping cells in \(2\times2\) squares replaces \(\lambda\) by \(\lambda^4=1\), so the resulting honest onsite representation has precisely the required local parity. Apply the scalar-correction argument above to each torus to obtain exact equality.

This proves that a **periodic** finite-depth even automorphism-level onsiteization is already enough for the specified finite-volume conclusion, after bounded further blocking. No additional obstruction comes from scalar lifts, local projective multipliers, or the possible minus sign in a local parity lift.

## Plane-to-torus gap

A periodic witness can be periodized because every equality of local automorphisms is determined by a bounded neighborhood. An arbitrary nonperiodic plane witness cannot be periodized by that argument: cutting and repeating a patch can violate the conjugacy equation at its seams.

The reverse implication is straightforward at the level of existence. A sequence of torus witnesses with one bound on local dimension, depth, and range has a subsequence converging on every fixed finite region, after extracting discrete gate-support choices and using compactness of the finite-dimensional unitary groups. A diagonal subsequence yields a plane witness. This compactness argument runs from arbitrarily large tori to the plane, not from the plane to tori.

The analogy with local constraint systems admitting aperiodic but no periodic solutions warns against reversing compactness. It is **not** a counterexample for this symmetry problem. No admissible action encoding such an obstruction has been constructed here. A constructive proof using uniformly bounded patches and explicit seam corrections could establish the required finite-volume conclusion without assuming a periodic infinite-plane witness. Whether the compatible restriction data in \(\mathsf Z\) supply those corrections remains the relevant open step.

## Local diagonal action without a supplied gate density

This lemma closes the scalar-lift gap between a periodic diagonal automorphism rule and the local scalar theorem in [constructive-route.md](constructive-route.md). It does not assume that a diagonal gate decomposition with known literal phases has already been supplied.

Assume, after a fixed periodic parity-even circuit and permitted stabilization, that the exact torus representations have the form

\[
U'_n(h)=D_n(h)R_n(h),\qquad h\in G_f,
\]

on \(n\times n\) copies of one fixed unit cell, for every sufficiently large integer \(n\). Here \(R_n\) is an honest parity-even onsite representation with \(R_n(p)=P_n\), monomial on the local finite configuration alphabet, and \(D_n\) is diagonal. Assume that conjugation by \(D_n(h)\) has a fixed periodic local rule with a uniform finite range. The original circuit rule and any periodic conjugating circuit ensure this locality assumption. The diagonal algebra is taken in a parity eigenbasis; alternatively it may consist only of bosonic control registers.

First, \(D_n(hp)=D_n(h)\) follows from the two honest representation laws and their common parity lift. Moreover conjugation by \(R_n(p)=P_n\) acts trivially on the diagonal algebra. Therefore \(D_n\) is an exact crossed cocycle of \(G=G_b\), including for nonsplit extensions:

\[
D_n(g)\,(g\cdot D_n(h))=D_n(gh).
\]

The section's parity factors cancel between \(U'_n\) and \(R_n\).

### Extraction of a bounded-support density

Write phases additively in \(A=\mathbb R/\mathbb Z\), and choose one local anchor configuration \(x_0\). For each finite torus, the diagonal phase function \(f_{n,g}\) has its anchored Möbius decomposition

\[
f_{n,g}(\boldsymbol x)=c_n(g)+
\sum_{\varnothing\ne S\subset\Lambda_n}
f_{n,g;S}(\boldsymbol x|_S),
\]

where each summand vanishes if any of its arguments equals \(x_0\). No branch of a logarithm is needed: all additions take place in \(A\).

Conjugating a local matrix unit at \(x\) measures the phase difference when that coordinate changes. Uniform locality says this difference depends only on a fixed neighborhood of \(x\). Thus a mixed anchored difference involving \(x\) and \(y\) vanishes whenever their separation exceeds that range. It follows that \(f_{n,g;S}=0\) whenever \(S\) has diameter exceeding the range. Periodicity and the fixed local automorphism rule make all remaining coefficients translates of one finite list, independent of \(n\) once the torus is large enough to avoid local wraparound. Grouping those coefficients by translation orbit gives a bounded-support periodic density \(d_g\) and

\[
f_{n,g}=c_n(g)+S_n d_g,
\qquad
S_n d_g=\sum_{x\in\Lambda_n}t_xd_g.
\]

If the diagonal function involves only bosonic controls, ordinary control matrix units suffice. For a full parity-diagonal physical basis, the same argument uses homogeneous local matrix units in the full graded algebra. The locality hypothesis is on that full algebra, so odd matrix units are available as well.

Let \(\mathcal F\) denote the group of finite-support local phase functions and define

\[
\mathcal Q=\mathcal F/
\bigl((t_x-1)\mathcal F+(t_y-1)\mathcal F\bigr).
\]

Spatial divergences sum to zero on a torus. Constants inject into \(\mathcal Q\): evaluating a divergence on any spatially uniform configuration gives zero. The anchored decomposition also proves the following kernel statement: if the torus sum of a density is configuration independent on every sufficiently large torus, its class in \(\mathcal Q\) is constant. Indeed, each nonempty support orbit has zero anchored coefficient in the torus sum and hence is a finite sum of translation differences. This part uses only nonconstant coefficients, so no assumption about the torus's remaining scalar is required.

### Removal of the projective density class

The exact crossed cocycle law for \(D_n\) gives

\[
\delta_Gc_n+S_n(\delta_Gd)=0.
\]

The kernel statement therefore implies

\[
\delta_G[d]=k\quad\text{in }C^2(G,\mathcal Q),
\qquad k\in C^2(G,A).
\]

Since constants inject into \(\mathcal Q\), applying another coboundary gives \(\delta_Gk=0\). This \(k\) is precisely the possible projective local-density lift. Evaluation on an \(n\times n\) torus yields

\[
\delta_Gc_n+n^2k=0,
\]

and hence

\[
n^2[k]=0\quad\text{in }H^2(G,A)
\]

for every sufficiently large integer \(n\). Two consecutive integers suffice: their squares are coprime, so Bézout's identity forces \([k]=0\). This uses the candidate's exact representation requirement on **all** sufficiently large compatible tori; an arbitrary sparse subsequence would not imply it.

Choose a constant-valued group \(1\)-cochain \(b\) with \(\delta_Gb=k\), and set

\[
d'_g=d_g-b(g),\qquad
c'_n(g)=c_n(g)+n^2b(g).
\]

Then \([d']\in Z^1(G,\mathcal Q)\), while \(\delta_Gc'_n=0\). Thus

\[
D_n(g)=\chi_n(g)\exp\bigl(2\pi iS_nd'_g\bigr),
\qquad
\chi_n(g)=\exp\bigl(2\pi ic'_n(g)\bigr),
\]

where \(\chi_n\) is an ordinary character of \(G_b\). In particular it is trivial on fermion parity when inflated to \(G_f\).

The density now satisfies exactly the hypothesis of the local scalar theorem. If its strong \(H^4(G_b,A)\) class vanishes, blocking removes the weak classes and a bounded-depth diagonal circuit eliminates the density. The residual representation is \(\chi_nR_n\). Multiplying one target site's honest representation by \(\chi_n\) removes the scalar discrepancy with no change to the allowed ancillary dimension or circuit bounds.

**Conclusion:** the local scalar theorem extends from supplied periodic diagonal gate densities to diagonal actions whose conjugation merely has a fixed periodic finite-range rule. Exact finite-volume representation laws eliminate the additional \(H^2(G_b,U(1))\) lift obstruction, and all remaining configuration-independent phases are permissible onsite characters. This lemma addresses the scalar stage only; the existence of the preceding operator sewing circuit remains a separate requirement.

## Rational index under fermionic stabilization

The rational and Majorana parts of the first index layer are not independent absolute cohomology classes. Put

\[
F=\mathbb Q_+\cup\sqrt2\mathbb Q_+.
\]

There is a nonsplit short exact sequence of abelian groups

\[
1\longrightarrow\mathbb Q_+\longrightarrow F\longrightarrow\mathbb Z_2\longrightarrow1.
\]

Here the final map records the parity of the power of \(\sqrt2\). With trivial group action on coefficients, its connecting homomorphism is

\[
\beta:H^1(G_b,\mathbb Z_2)\longrightarrow H^2(G_b,\mathbb Q_+).
\]

If \(\chi:G_b\to\mathbb Z_2\) is a homomorphism and \(\widetilde\chi(g)\in\{0,1\}\) its integer lift, choose \(r(g)=2^{\widetilde\chi(g)/2}\). Then

\[
\beta\chi(g,h)
=\frac{r(g)r(h)}{r(gh)}
=2^{[\widetilde\chi(g)+\widetilde\chi(h)-\widetilde\chi(gh)]/2}
\]

is rational. Since a finite group has no nontrivial homomorphism to the torsion-free group \(F\), exactness gives

\[
\ker\!\left[H^2(G_b,\mathbb Q_+)\longrightarrow H^2(G_b,F)\right]
=\beta H^1(G_b,\mathbb Z_2),
\]

and \(\beta\) is injective. Physically, a residual Majorana collar 1-cocycle preserves \(n_2=0\) but shifts the rational class by \(\beta\chi\). In the cyclic order-two case, \(I(g,g)=2\) becomes a coboundary in \(F\): the collar cochain \(r(g)=2^{-1/2}\) changes it to \(1\).

This behavior is consistent with the fermionic discussion in the supplied [Shirley–Zhang–Ji–Levin supplement](../input/arxiv-2507.21267v1/source/supplement.tex), which uses \(\mathbb Q_+[\sqrt2]\) coefficients for its fermionic examples. Its commented-out paragraph around line 1140 explicitly mentions the order-two class, but this comment is supplementary evidence rather than a published claim; the calculation above does not depend on it.

The candidate's operative condition requires one compatible sequence that makes the **full** index exactly one. Under the interpretation that ordinary fermionic QCA stabilization is available for this collar calculation, it already incorporates this Bockstein freedom. Treating \(\nu_2\) after \(n_2=0\) as an immutable class in \(H^2(G_b,\mathbb Q_+)\) would instead overcount an obstruction. If the original system is purely bosonic, the availability of a Majorana collar before adjoining actual fermionic spectators needs careful distinction from stabilization of the full action.

No counterexample follows from the coefficient calculation alone. In particular, no local conjugacy between the bosonic order-two qubit-domain-wall example and a fermionic onsite action has been constructed here. Trivializing the first layer can change the later endpoint data, which must be computed using the same choices. The related fermionic domain-wall example in the supplement is not by itself an equivalence theorem for the bosonic example.

## Status

The scalar, regular-representation, and periodic-conjugacy reductions above are complete algebraic derivations, pending the separately commissioned review envisaged in `ENTRY.md`. They eliminate several tempting finite-volume counterexample mechanisms. They neither establish \(\mathsf Z\Rightarrow\) onsiteability nor exhibit a counterexample. The most useful next input is a periodic circuit construction or a local patch-gluing theorem with uniform bounds.
