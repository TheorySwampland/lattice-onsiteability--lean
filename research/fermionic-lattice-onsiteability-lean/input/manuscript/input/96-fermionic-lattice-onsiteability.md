# 96. Completeness of fermionic lattice onsiteability obstructions

[Main comparison table](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-96) · [Admission and audits](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/broad-expansion-admission-audit-2026-10-22.md) · [Initial screening](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/hep-th-broad-expansion-screening-2026-10-22.md) · [Evaluation criteria](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md)

Stable problem ID: 96. Formulated, audited and admitted 2026-10-22. **Well-posedness: Pass for the specified candidate formulation. Precision: A. Open status: Status uncertain.**

Current significance assessed 2026-10-22. Scope: a periodic-lattice candidate formulation of the completeness direction of the fermionic lattice onsiteability conjecture, with exact finite-volume unitary lifts and a fixed stabilization convention. It concerns exact microscopic unitary symmetries in two spatial dimensions. It does not assert equivalence to the unrestricted source conjecture or that vanishing continuum anomalies suffices for an onsite realization.

## Exact lattice action

Fix any finite group \(G_f\) with a distinguished central element \(p\) of order two, and write

\[
1\longrightarrow\langle p\rangle\longrightarrow G_f
\longrightarrow G_b\longrightarrow1.
\]

Choose a finite square unit cell of side \(q\), with finitely many complex fermion modes and a finite-dimensional bosonic space at each site. Fix one periodic local gate rule for each \(g\in G_f\): a finite-depth circuit of parity-even gates with finite gate diameter. Evaluate exactly the same rules on the square tori \(\Lambda_L=(\mathbb Z/L\mathbb Z)^2\), for every sufficiently large multiple \(L\) of \(q\). Use periodic identification of the CAR generators in both directions, with no boundary twist. The resulting literal unitary operators, including their scalar phases, must satisfy

\[
U_L(g)U_L(h)=U_L(gh),\qquad U_L(1)=1,\qquad U_L(p)=P_L.
\]

These requirements concern exact representations, not only their conjugation actions. They prevent an unspecified projective unitary lift from entering the input. Depth and range bounds are fixed once for the family and are independent of \(L\).

The rule also induces an infinite-plane action \(\alpha\) on the graded quasi-local CAR/bosonic algebra \(\mathcal A\), with \(\alpha_p\) its grading automorphism. **This is the full graded algebra, including odd operators.** Equality restricted to even observables would lose the stipulated action of \(p\). General locality-preserving automorphisms and exponentially decaying tails are outside the input class unless the required exact periodic circuits are separately supplied.

Disk restrictions and subsequent interval restrictions of this plane rule use the circuit truncation calculus of [Chavda–Kobayashi, 2608.12455v3, Section 5](https://arxiv.org/html/2608.12455v3#S5). A disk restriction agrees with the same original action sufficiently far inside the disk and is the identity sufficiently far outside. Its cutoff ambiguity lies in a collar of uniformly bounded width. Require a compatible family of choices on all sufficiently large disks and intervals, with uniform locality bounds. All these data can be read on a large enough torus without a wraparound effect. No physical boundary Hamiltonian, thermodynamic state or continuum QFT limit is assumed.

## Allowed stabilization and conclusion

The following convention is part of this candidate, rather than an inferred equivalence between different meanings of stabilization.

Allow a blocking of uniformly bounded diameter and finitely many additional fermion modes and bosonic qudits per block, with a uniform dimension bound. Their graded local spaces \(K_x\) carry **honest parity-even onsite representations** \(v_x:G_f\to U(K_x)\) satisfying

\[
v_x(p)=P_{K_x}.
\]

The ancillary space must admit a product reference state of even \(G_f\)-invariant vectors. Purely bosonic ancillas are included: their representations factor through \(G_b\). This convention also permits fermionic ancillas, but never gives new fermions a trivial action of \(p\). For a nonsplit extension, an arbitrary action \(U(g)\otimes1\) on extra fermions generally fails this requirement.

Call the family \(U\) **stably onsiteable in this convention** if there are such ancillas, one fixed further blocking period \(q'\) divisible by \(q\), and parity-even circuits \(W_L\) for all sufficiently large multiples \(L\) of \(q'\), such that

\[
W_L\left(U_L(g)\widehat\otimes\bigotimes_xv_{x,L}(g)\right)W_L^\dagger
=\bigotimes_xu_{x,L}(g)
\quad\text{for all }g\in G_f.
\]

Here \(\widehat\otimes\) is the graded tensor product; the \(u_{x,L}\) are honest parity-even representations on the enlarged blocked sites, with \(u_{x,L}(p)\) their full local fermion parity. Equality is exact as unitaries, including scalar phases, and consequently on all even and odd operators. A single finite bound controls the blocking diameter, ancillary local dimensions, circuit depth and gate range for every compatible \(L\). The circuits need not commute with the original symmetry or preserve translation symmetry: they conjugate the symmetry action.

No non-onsite ancillary symmetry, inverse quantum cellular automaton (QCA) action, chiral invertible layer, or topologically ordered ancillary state is an allowed stabilization.

## One compatible vanishing condition

Choose a normalized section \(G_b\to G_f\), with extension cocycle \(\omega_2\). For a disk \(D\), truncated symmetry operators have multiplication defects supported near its boundary:

\[
U_D(g)U_D(h)=\Omega_{\partial D}(g,h)
P_D^{\omega_2(g,h)}U_D(gh),\qquad g,h\in G_b.
\]

Use the index construction, changes of truncation and endpoint conventions in Sections 5.1–5.3 of the same source, together with the rational QCA index of [Shirley–Zhang–Ji–Levin, 2507.21267v1](https://arxiv.org/html/2507.21267v1). Define \(\mathsf Z(\alpha)\) to mean that **one compatible sequence of choices** has all the following properties:

1. Disk/collar choices trivialize the full fermionic QCA index of every \(\Omega_{\partial D}(g,h)\) to \(1\), not merely to a positive rational value. Thus both the Majorana layer \(n_2\) and the rational layer \(\nu_2\) are trivialized. Boundary circuit representatives use only the ordinary finite-dimensional onsite stabilizations of one-dimensional QCA index calculus.
2. Using those representatives, interval restrictions and endpoint redefinitions can be chosen so that the endpoint associators \(\Gamma_l(g,h,k)\) in the source's equation (45) are parity even. This trivializes the subsequent \(n_3\) layer.
3. With the previous choices retained, fix \(\Delta_l\) by the interval-factorization prescription in the source's equation (60). The scalar four-cocycle is then the expression in equation (57), not an independently adjustable endpoint phase. Require it to be a coboundary, so a three-cochain rephasing of \(\Gamma_l\) makes it trivial. This is the \(\nu_4\) condition.

All these choices retain uniform locality bounds. Equivalently, the four layers are successively trivializable in the lattice restriction calculus:

\[
n_2\in H^2(BG_b,\mathbb Z_2),\qquad
\nu_2\in H^2(BG_b,\mathbb Q_+),\qquad
n_3\in H^3(BG_b,\mathbb Z_2),\qquad
\nu_4\in H^4(BG_b,\mathbb R/\mathbb Z).
\]

This display does not treat four representatives obtained from incompatible earlier choices as independent tests. The predicate is invariant under changing the section and the allowed local restriction data. It is evaluated for the original action, not after adjoining a non-onsite symmetry with an inverse index. In particular, the inverse-index stacking used as a calculational device in the source's Section 5.2 is not an allowed way to satisfy the first clause here. Nor may the continuum identification \(n_2\sim n_2+\omega_2\) replace lattice triviality.

## Specified conjecture

For every admissible periodic family \((G_f,U)\), with induced plane action \(\alpha\),

\[
\mathsf Z(\alpha)
\quad\Longleftrightarrow\quad
U\text{ is stably onsiteable in the convention above}.
\]

The completeness implication from left to right is the main open content. The converse asserts necessity under precisely the permitted onsite ancillas and circuit conjugations. Neither the existence of a symmetric short-range-entangled state nor matching continuum anomaly polynomials is the definition of either side.

## Audit conclusions

**Precision A.** The finite group and parity extension, periodic exact-unitary family, full graded lattice algebra, hierarchy of compatible trivializations, permitted ancillas, uniform locality conditions and notion of equivalence are fixed. Explicitly assuming circuit realizability avoids relying on a theorem that every two-dimensional fermionic QCA has such a realization. The claim contains no large-volume approximation whose error tolerance remains unspecified. The final audit replaced automorphism-only input by exact periodic unitary families to remove an untracked projective-lift convention; this is a formulation correction, not a recorded counterexample to the source conjecture.

**Open-status verdict: Status uncertain.** [2608.12455v3, Section 8, Conjecture 1](https://arxiv.org/html/2608.12455v3#S8) explicitly leaves the four-index onsiteability criterion conjectural. Its Section 3 establishes a lower-dimensional split-extension result using bosonic regular-representation ancillas. Its two-dimensional conjecture does not separately specify the complete bosonic-versus-fermionic ancillary convention fixed here. Nor does its wording establish equivalence with this periodic finite-volume candidate. A proof, counterexample, or theorem resolving that exact candidate was not located in the October 22 search. Consequently, the source supports an open parent problem, while this specified version retains the more cautious status.

The known bosonic rational-index counterexamples in 2507.21267 exclude a weaker criterion that omits \(\nu_2\); they do not settle this four-layer candidate. [Kobayashi–Inamura–Shiozaki, 2609.12042](https://arxiv.org/abs/2609.12042) concerns a non-onsite symmetry of a chiral invertible phase with an exponentially quasi-local implementation; it does not prove this exact-circuit equivalence. The audit uses the September 26 revision of the fermionic source and does not retain the earlier, overly broad conclusion that its nonsplit example forbids all symmetric invertible phases.

## Current significance

**Pure theoretical physics: Tier 2, lower.** An affirmative resolution would provide a complete microscopic obstruction test for converting this class of fermionic symmetry actions into onsite ones, supplying a controlled starting point for lattice gauging. The remaining advance is the sufficiency of the full hierarchy under a fixed stabilization, beyond existing obstruction tests and lower-dimensional constructions. It neither constructs a general continuum chiral gauge theory nor classifies all generalized symmetries or all gapped phases.

**Mathematics: Tier 2, lower.** The statement connects cohomological and QCA boundary data to an exact circuit-conjugacy existence theorem for graded local algebras. Its contribution is completeness in the declared class; it is not a classification of arbitrary higher-dimensional QCAs.

**Ranges and confidence:** physics Tier 2 lower–Tier 2 upper, medium; mathematics Tier 2 lower–Tier 2 upper, medium. Ratings assess the affirmative candidate. A counterexample to sufficiency would expose an additional obstruction or a failure of the stated stabilization convention; those possibilities must be distinguished before attributing broader consequences. A counterexample to necessity would instead challenge the stability or extraction of an asserted obstruction under the allowed operations.

This is distinct from [#65](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/65-unitary-haagerup-c8.md), which concerns a specified CFT realization, and [#66](https://github.com/yuriever/theoretical-physics-research-atlas/blob/c239c9dc470205da00724fa3d3b5600855714993/research/problems/66-adjoint-qcd2-sine-law.md), which concerns a dynamical string-tension law. No logical implication between these problems is claimed.
