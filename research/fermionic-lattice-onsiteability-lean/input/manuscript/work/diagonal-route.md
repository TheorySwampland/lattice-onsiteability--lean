# Product basis diagonal symmetry

Status: a complete constructive argument for the subclass below, derived in this exploration on 2026-11-15; not independently reviewed. It does not settle the general conjecture in [the problem](../input/96-fermionic-lattice-onsiteability.md).

## Proposition

Suppose an admissible periodic family is diagonal in a fixed parity-homogeneous product basis, after a uniformly bounded initial blocking. Then it is stably onsiteable under the stated convention. Only bosonic regular-representation ancillas are needed. The construction works in any fixed spatial dimension and uses locality and the literal group law; it does not assume the four obstruction layers vanish.

Here diagonality means that every full finite-volume unitary has the form

\[
U_L(g)|z\rangle=\chi_{L,z}(g)|z\rangle.
\]

The exact group law makes each \(\chi_{L,z}:G_f\to U(1)\) a one-dimensional character. The basis can be the occupation basis for the fermions tensored with a bosonic basis. Choose an even reference basis vector \(0_x\) at every site.

## Local character factorization

Fix a sufficiently large torus and temporarily suppress \(L\). For a configuration \(z\), write \(z_T\) for the configuration agreeing with \(z\) on \(T\) and with the reference configuration elsewhere. For every nonempty set of sites \(S\), define

\[
d_S(g;z_S)=\prod_{T\subseteq S}\chi_{z_T}(g)^{(-1)^{|S|-|T|}}.
\]

Multiplicative Möbius inversion gives the exact identity

\[
\chi_z(g)=\chi_0(g)\prod_{\varnothing\ne S\subseteq\Lambda_L}d_S(g;z_S).
\]

Each \(d_S(\cdot;z_S)\) is a character, so the diagonal operator \(D_S(g)\) with these eigenvalues is an honest representation supported on \(S\). It is parity even.

Let \(r\) bound the propagation of every \(\operatorname{Ad}U_L(g)\), uniformly in \(L,g\). The ratio

\[
\chi_z(g)/\chi_{z_{\Lambda_L\setminus\{x\}}}(g)
\]

depends only on the configuration in the \(r\)-neighborhood of \(x\). Indeed, this is the coefficient by which conjugation changes a local matrix unit that changes \(0_x\) to \(z_x\). For a fermionic odd matrix unit, the occupation-ordering sign is the same before and after diagonal conjugation and cancels; locality is on the full graded algebra, exactly as required by the input.

If \(S\) contains \(x,y\) with \(d(x,y)>r\), group the factors in the definition of \(d_S\) first by whether they contain \(x\). These are ratios of the displayed type. Their values do not depend on whether \(y\) belongs to \(T\), so the remaining factors cancel in pairs. Consequently

\[
d_S=1\quad\text{if}\quad\operatorname{diam}(S)>r.
\]

Thus the Möbius factorization has uniformly bounded support. The number of possible nontrivial sets meeting a site is bounded by a constant depending only on the size of an \(r\)-ball, not on \(L\).

Since \(U_L(p)=P_L\) and the reference configuration is even at every site,

\[
\chi_0(p)=1,\qquad D_{\{x\}}(p)=P_x,\qquad D_S(p)=1\quad (|S|\ge2).
\]

The last equality follows by taking higher multiplicative differences of the product of local parity eigenvalues. Hence each multibody \(D_S\), \(|S|\ge2\), factors through \(G_b\).

## Local absorption circuit

For every nontrivial multibody factor, place a bosonic register \(K_S=\mathbb C[G_b]\) at an anchor site of \(S\). Let \(\lambda_S\) be its left regular representation, inflated to \(G_f\). Its uniform vector is an invariant even reference state. There are uniformly finitely many registers per site.

Define a controlled gate

\[
C_S=\sum_{b\in G_b}D_S(b)\otimes|b\rangle\langle b|_{K_S}.
\]

It is well defined because \(D_S(p)=1\). The gate is parity even, has bounded diameter, and obeys

\[
C_S^\dagger\bigl(D_S(g)\otimes\lambda_S(g)\bigr)C_S
=1\otimes\lambda_S(g).
\]

For example, on a register state \(|b\rangle\), the physical factor on the left is \(D_S(\bar g b)^\dagger D_S(g)D_S(b)=1\). All the \(D_S\) commute, and different controlled gates use different registers, so the \(C_S\) also commute. Their supports have a uniformly bounded intersection degree; coloring this intersection graph schedules their product in uniformly bounded depth.

With \(C=\prod_{|S|\ge2}C_S\), the exact transformed symmetry is

\[
C^\dagger\left(U_L(g)\otimes\bigotimes_S\lambda_S(g)\right)C
=\chi_{L,0}(g)\left(\bigotimes_x D_{\{x\}}(g)\right)\otimes\bigotimes_S\lambda_S(g).
\]

Group each register with its anchor site. Absorb the character \(\chi_{L,0}\), which is trivial on \(p\), into one target site. This produces honest onsite representations with the full local parity at \(p\), including exact scalar equality. The depth, gate range and ancillary dimension are independent of \(L\); the conclusion allows the target representations and the circuit scheduling to depend on \(L\).

## Consequence for exploration

A counterexample must involve more than a product-basis diagonal phase action, even if its diagonal phases initially appear to couple many nearby sites. The noncommuting or configuration-permuting part of the symmetry is essential to the remaining search. The argument also supplies an explicit class in which the controlled-local-register construction succeeds without a two-dimensional defect-sewing theorem.
