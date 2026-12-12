# Necessity through exact restriction

Status: necessity argument, 2026-11-15, pending independent review. The construction below proves triviality for circuit conjugates of an onsite action. The collar comparison explains its extension to the ordinary onsite matrix stabilization permitted in the predicate. The combined proposed resolution is in [the proof draft](../output/proof.md).

## Restriction of a circuit conjugate

Suppose on the plane that

\[
\alpha_g=\operatorname{Ad}(W^\dagger)\circ\operatorname{Ad}\!\left(\bigotimes_xu_x(g)\right)\circ\operatorname{Ad}(W),
\]

where \(W\) is a parity-even circuit with bounded depth and range and every \(u_x\) is an honest even representation with \(u_x(p)=P_x\). Infinite products here denote their actions on local operators.

For a disk \(D\) made from whole blocked sites, let \(W_D\) be obtained by retaining only gates of \(W\) supported entirely in \(D\). Define the finite-support operator

\[
V_D(g)=W_D^\dagger\left(\bigotimes_{x\in D}u_x(g)\right)W_D.
\]

It agrees with \(\alpha_g\) sufficiently far inside \(D\), is the identity outside \(D\), and has a collar width controlled by the same circuit light-cone bound for all disks. Moreover

\[
V_D(g)V_D(h)=V_D(gh),\qquad V_D(p)=P_D.
\]

The parity equality follows because \(W_D\) is even and supported in \(D\). For any section \(s:G_b\to G_f\), put \(U_D(b)=V_D(s(b))\). Then

\[
U_D(b)U_D(c)=P_D^{\omega_2(b,c)}U_D(bc).
\]

Thus one compatible choice has \(\Omega_{\partial D}=1\), interval representatives \(1\), endpoint associators \(\Gamma_l=1\), and the prescribed \(\Delta_l=1\). All four layers vanish as literal representatives, with uniform bounds. This construction works for nonsplit extensions as well as split ones.

## Stabilization issue

For the standard product restriction of an original action tensored with an honest onsite ancillary action, the defect operators are precisely

\[
\Omega_{\partial D}^{\rm enlarged}=\Omega_{\partial D}^{\rm original}\widehat\otimes1,
\]

and the same is true of the subsequent interval and endpoint expressions. Their indices and parities therefore agree for these choices. This proves that adding an onsite action does not change the value obtained from any already chosen compatible restriction data.

To pass from arbitrary vanishing choices for the enlarged system back to the original predicate, compare them with these standard product restrictions. The quotient is supported in a uniformly bounded collar, since both restrictions have the same original action tensored with the onsite ancillary action in the interior. Every ancillary factor relevant to the difference is therefore a finite-dimensional collar matrix factor. The ancillary bulk onsite representation cancels in the multiplication defect and subsequent expressions. Retaining the collar factors realizes the same choices within the ordinary stabilized fermionic restriction calculus specified by the predicate. The product reference vector remains even and invariant, and no inverse-index ancillary symmetry has been introduced.

This argument uses the stated stable calculus also when the original system has zero fermion modes. If one instead forbade all fermionic matrix amplification in the predicate while permitting it in the onsiteability conclusion, that would be a different convention and the argument would not establish necessity for it. The coefficient-group calculation in [the finite-volume note](finite-volume-route.md#rational-index-under-fermionic-stabilization), and the endpoint operation in [the constructive note](constructive-route.md#comparison-lemma), show why that distinction matters. The proposed resolution uses the full fermionic stabilized calculus in the question.

## Volume dependence

The conclusion in the problem permits a different circuit for each torus. Uniform bounds still suffice to extract a plane circuit along a subsequence: stabilize the finitely many local dimension and gate-support choices on every fixed finite patch, use compactness of the finite-dimensional unitary groups, and take a diagonal subsequence. The local conjugacy equations and group laws are closed matrix identities, so they survive the limit. This supplies the plane setting for the restriction construction above. It does not provide the reverse plane-to-torus implication needed for sufficiency.
