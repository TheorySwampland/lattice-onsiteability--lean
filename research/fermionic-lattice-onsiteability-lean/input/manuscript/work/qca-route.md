# QCA route

## Status

Exploratory result, 2026-11-15. This route has not proved or disproved the candidate. It isolates the blend-to-conjugacy gap, proves a useful conversion lemma for split symmetry, and identifies the precise obstruction to realizing an irrational QCA index on an ancillary system with nonsplit onsite symmetry. These deductions have not undergone a separate independent review.

The authoritative target is [Physics Atlas #96](../input/96-fermionic-lattice-onsiteability.md). Its finite-volume, uniform-bound, parity-even, and ancillary-invariant-vector requirements are retained below.

## Split conversion lemma

Suppose that, on every sufficiently large compatible torus, an exact representation with split group $G_f=G_b\times\mathbb Z_2^F$ has an exact onsite conjugate

\[
V_L(g)=B_L U_L(g)B_L^\dagger,
\]

where $B_L$ is a parity-even unitary whose conjugation action and inverse have uniformly bounded range. The $B_L$ need not be circuits. Suppose the onsite factors of $V_L$ are honest representations with the prescribed local parity action.

Then $U$ is stably onsiteable by parity-even finite-depth circuits in the candidate's convention.

**Construction.** Adjoin an identical copy $A'$ of the original local space. Give the copy the onsite representation

\[
r_x(b,p^\epsilon)=P_{A'_x}^{\epsilon}.
\]

This is an honest representation precisely because the extension is split. An even vacuum vector, with any fixed bosonic reference vector, is invariant. Let $S_x$ be the parity-even graded swap of $A_x$ and $A'_x$, and put $S=\prod_xS_x$. The unitary

\[
C_L=(B_{L,A} S B_{L,A}^\dagger)S
     =B_{L,A}B_{L,A'}^\dagger
\]

is a uniformly bounded-depth parity-even circuit. Indeed, $B_{L,A}S_xB_{L,A}^\dagger$ is a parity-even gate of uniformly bounded support. These gates commute because the $S_x$ commute. Coloring their bounded-degree overlap graph gives finitely many disjoint gate layers, independently of $L$.

The ancillary symmetry commutes with $B_{L,A'}$, so

\[
C_L(U_L(g)\widehat\otimes r_L(g))C_L^\dagger
=V_L(g)\widehat\otimes r_L(g).
\]

This is exact as a unitary identity, with no phase left to choose. The added symmetry is onsite throughout; an inverse QCA symmetry is not being used as a stabilization. The inverse QCA occurs only inside the circuit identity defining $C_L$.

**Scope.** This lemma begins with actual uniformly local, parity-even finite-volume conjugators $B_L$. An infinite-plane QCA conjugacy alone does not supply those hypotheses. It also does not establish existence of the QCA conjugacy from the four vanishing layers.

## Equivariant index lemma

Let $G_f$ be any finite central extension by fermion parity. Every positive rational index can be realized by a one-dimensional QCA commuting with a permissible onsite $G_f$ representation.

To realize index $2$, choose a representation $\rho_-$ of dimension $d$ such that $\rho_-(p)=-1$. Such a representation exists, for example as an irreducible constituent of the $p=-1$ part of the regular representation. Define a graded local representation

\[
H=(\mathbb C^d)_{\rm even}\oplus(\mathbb C^d)_{\rm odd},
\qquad
v(g)=1_d\oplus\rho_-(g).
\]

The even summand is trivial. Thus $v(p)=P_H$, an even invariant vector exists, and $H$ is a physical one-fermion space tensored with a bosonic $d$-level space. Translate the complete $H$ factor right and a separate trivial bosonic $d$-level factor left. The QCA commutes with the onsite symmetry and has index $(2d)/d=2$. Purely bosonic prime-dimensional shifts, with trivial symmetry, give all remaining positive rational factors and their inverses. All local dimensions are finite and depend only on the fixed group and desired index.

Conversely, an irrational-index QCA commuting with an onsite $G_f$ representation requires the extension to split. The one-dimensional support-algebra construction assigns an odd-type graded central-simple algebra to the cut when the index is in $\sqrt 2\mathbb Q_+$. Equivariance preserves this support algebra. Its odd central line has a self-adjoint normalized generator $\gamma$. Therefore the group acts on this line by

\[
v(g)\gamma v(g)^\dagger=\chi(g)\gamma,
\qquad \chi:G_f\longrightarrow\{\pm1\}.
\]

The character is multiplicative, and $\chi(p)=-1$. Since $p$ is central, $G_f=\ker\chi\times\langle p\rangle$, a split extension. Hence a nonsplit extension allows only rational equivariant indices.

The support-algebra step uses the usual one-dimensional graded QCA classification; see [Kwan–Long–Haah, Section 5.5](https://arxiv.org/html/2609.09317v1#S5.SS5). The group-representation construction and the splitting argument above are direct deductions.

## Conditional periodic conversion

The preceding construction proves a further conversion result under an explicit decomposition hypothesis. Suppose the finite-volume QCA conjugators $B_L$ admit one periodic, uniform decomposition into parity-even local circuits and elementary shifts of bosonic tensor factors and individual Majorana streams, valid on every sufficiently large compatible torus. Then bounded further blocking and allowed onsite ancillas convert the QCA conjugacy into the circuit conjugacy required by the candidate, including for nonsplit $G_f$.

For a Majorana stream shifted in the $x$ direction, group two identical neighboring rows. Pair corresponding moving Majoranas into complex fermions; pair the complementary stationary Majoranas as well. The local pairing convention can be chosen to preserve the full block parity. For example, from original pairs $(a_1,b_1)$ and $(a_2,b_2)$, the new oriented pairs $(a_1,a_2)$ and $(b_1,-b_2)$ have the same total parity. This is implemented by an even local fermionic rotation. The moving pair is now an ordinary complex-fermion shift. Pair columns for $y$-directed streams. A fixed further cell enlargement accommodates both directions and the finite number of streams. A shift by a general fixed lattice vector factors into coordinate shifts.

For each complex-fermion shift $T$, introduce the equivariant ancillary shift

\[
R=T_{F\otimes\mathbb C^d}\,T_{\mathbb C^d}^{-1}
\]

from the preceding lemma. Then $T\widehat\otimes R^{-1}$ is explicitly a bounded-depth even circuit: cancel the opposing physical and ancillary complex-fermion shifts by the two-layer graded-swap construction, and cancel the opposing bosonic $d$-level shifts by the ordinary two-layer swap construction. For bosonic shift factors, use a trivial bosonic ancillary copy. The product of all the ancillary shifts, denoted $R_L$, commutes with their honest onsite symmetry $r_L$. Thus

\[
W_L=B_L\widehat\otimes R_L^{-1}
\]

is a uniformly bounded-depth parity-even circuit and has the same exact conjugation property as in the split conversion lemma. Phases of the chosen implementer $W_L$ cancel in this identity. This step uses explicit shift cancellation, not an assertion that every zero-flux two-dimensional QCA is already an even circuit.

**Unproved decomposition hypothesis.** [Kwan–Long–Haah, Theorem 5.53](https://arxiv.org/html/2609.09317v1#S5.SS4) gives an infinite-lattice decomposition into local automorphisms and a primitive shift. It does not state the periodic finite-torus decomposition assumed here. Remark 5.9 explicitly distinguishes local-automorphism circuits from parity-even unitary circuits. Its one-Majorana stabilization also needs pairing into physical ancillary spaces. Consequently the conditional result must not be quoted as an unconditional theorem for all QCA conjugators in the target convention.

There are concrete ways to try filling this technical gap. The proof of the one-dimensional algebra structure theorem ends with independent simple factors on disjoint bounded intervals, so periodic input allows repeating finite choices. The matching step in Proposition 5.54 suggests a periodic matching obtained by translation averaging followed by integral matching on a finite quotient. A periodic primitive permutation can then be reduced by bounded swaps to coordinate shifts. Odd local automorphism implementers must be paired inside a doubled cell. These are proposed proof steps; a complete finite-torus construction carrying all symmetry stabilizations and parity conventions has not been written.

## Blend does not yet give conjugacy

[Tu–Long–Else v3](https://arxiv.org/html/2507.21209v3), Section IX.3, does not establish that every internal group action has a conjugacy inverse. Section IX.7 relates conjugacy and blending when the relevant representations, including the blend, have conjugacy inverses. Section IX.9 continues to leave the general higher-dimensional finite-group equivalence conjectural. The source also permits locally finite ancillary dimensions without imposing the candidate's global uniform bound in some constructions, so its geometric arguments require care before transfer.

[Czajka–Geiko–Thorngren](https://arxiv.org/html/2512.02105v1), Theorem 1 and Section 2, prove that a nontrivial blend anomaly obstructs disentangling. They do not supply the converse needed here. Thus identifying the four restriction layers with all homotopy obstructions would still leave a strictification problem: turn compatible null data into one bounded-depth circuit that conjugates the complete symmetry action.

[Kapustin–Xu](https://arxiv.org/abs/2610.19004v1), submitted 2026-10-13, supplies a broader homotopy formulation of localized symmetry and recovers the one- and two-dimensional spin-system indices. Its abstract does not assert the fermionic finite-volume completeness theorem in this task. It is a useful source for a continuation, not a resolution cited here.

## Full index and residual choice

The full fermionic index group is

\[
F=\mathbb Q_+\cup\sqrt 2\mathbb Q_+.
\]

The extension $1\to\mathbb Q_+\to F\to\mathbb Z_2\to1$ is not a direct product. Once a representative has $n_2=0$, a Majorana-valued collar one-cocycle can preserve $n_2=0$ while changing the rational layer. In particular, for $G_b=\mathbb Z_2=\{1,g\}$, a cocycle with $I(g,g)=2$ becomes trivial in $H^2(G_b,F)$ using $r(g)=1/\sqrt2$:

\[
I'(g,g)=r(g)^2 I(g,g)=1.
\]

The resulting rational ambiguity is the Bockstein image of $H^1(G_b,\mathbb Z_2)$. Therefore the rational class computed with one Majorana trivialization must not be treated as an invariant independent of the earlier choices. The candidate's compatible full-index clause is better suited to this issue than four independent vanishing tests.

The supplied [Shirley–Zhang–Ji–Levin supplement](../input/arxiv-2507.21267v1/source/supplement.tex), the paragraph around source line 1179 and the domain-wall example around line 1209, uses the full group $F$ when testing nontriviality. A commented author paragraph around line 1140 explicitly notes cancellation of the index-$2$ $\mathbb Z_2$ representative by a Majorana collar shift; that comment is corroborating context, not a theorem relied upon.

For an originally purely bosonic algebra, a Majorana collar requires fermionic spectators. The phrase permitting ordinary one-dimensional QCA stabilizations should therefore be interpreted carefully: stabilizing an already specified index-one circuit representative is not syntactically the same operation as adding fermions before choosing disk restrictions. No counterexample follows from this observation alone. To make one, one would still have to construct an allowed onsiteability circuit for the chosen originally bosonic action and establish that the target definition forbids the relevant collar stabilization.

## Attempt that did not close

The supplement's domain-wall Majorana entangler $V$ conjugates the onsite spin flip $X$ to an action whose effect on domain-wall Majoranas includes a double shift. This gives a useful split-symmetry QCA-conjugate-to-onsite family; under exact finite-volume hypotheses, the split conversion lemma applies. It illustrates why a rational index-$2$ representative can coexist with onsiteability after changing fermionic collar data.

It has not been shown that this family is equivalent, by an allowed circuit, to the purely bosonic domain-wall qubit-translation model. Equality of one-dimensional indices for complex-fermion and bosonic-qubit translations is insufficient: a conversion around spin-dependent loops must also respect the fusion and endpoint data. Such a conversion could generate a nontrivial subsequent layer. This is the concrete unresolved step in that proposed counterexample route.

## Next step

The highest-value continuation is to construct a uniformly bounded spatially varying group action from the compatible restriction data, or equivalently to build an explicit conjugacy-invertible blend. The QCA-to-circuit issue can then be treated separately using the split conversion lemma or the rational equivariant-index construction. A classification statement for individual two-dimensional QCAs alone does not establish this group-action coherence.
