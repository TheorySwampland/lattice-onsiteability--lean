import Onsiteability.Readout
import Onsiteability.ScalarLift

/-!
# Stable onsiteability for a fixed periodic scalar density

Finite-volume-route.md and constructive-route.md, scalar reduction.
The input has one fixed density on input labels, one label action and
one periodic scale. Its preselected onsite reference may have arbitrary
monomial phases and the volume discrepancy may include an arbitrary
configuration-independent scalar. We construct the even conjugator and
recover a literal equality. There is no circuit hypothesis on this conjugator.
-/

noncomputable section
namespace Onsiteability

namespace Resolution
variable {I : Type} [Fintype I] {R : Region} (p : Resolution R I)

/-- An exact identity on each input sector implies one equality of operators.
Only the final constant z is permitted to survive conjugation. -/
theorem conjugate_diagonal {A V C : U} {f : I → Angle} {z : Angle}
    (hc : ∀ i, Eigen C (p.P i) (f i))
    (ha : ∀ i, ∃ j, p.P j * (V.val * p.P i) = V.val * p.P i ∧
      A.val * p.P i = scalar (z + (f j - f i)) * (V.val * p.P i)) :
    C⁻¹ * A * (C⁻¹)⁻¹ = phase z.toMul * V := by
  have he : A * C = phase z.toMul * (C * V) := by
    apply Subtype.ext
    change A.val * C.val = scalar z * (C.val * V.val)
    apply p.ext_right
    intro i
    obtain ⟨j,hj,hi⟩ := ha i
    have hv : C.val * (V.val * p.P i) = scalar (f j) * (V.val * p.P i) := by
      have h := congrArg (fun X ↦ X * (V.val * p.P i))
        (show C.val * p.P j = scalar (f j) * p.P j from hc j)
      simpa only [mul_assoc, hj] using h
    have hsum : f i + (z + (f j - f i)) = z + f j := by abel
    rw [mul_assoc, show C.val * p.P i = _ from hc i, ← mul_assoc, (scalar_comm _ A.val).symm.eq,
      mul_assoc, hi, ← mul_assoc, ← scalar_add, hsum, scalar_add,
      mul_assoc (scalar z), mul_assoc (scalar z) (C.val * V.val), mul_assoc C.val, hv]
  rw [inv_inv, mul_assoc, he, ← mul_assoc, (phase_central _ _).symm.eq, mul_assoc,
    inv_mul_cancel_left]

end Resolution

variable {G B X : Type} [Group G] [Group B] [MulAction B X]
  {e : Extension G B} {F : Family G}
  {d : B → Density.Rule X Angle}

/-- Scalar form on one already labelled, onsite-stabilized torus. The target
transports the label by the quotient, and the input differs by the specified
periodic phase density plus a possible scalar. No unknown conjugator occurs. -/
def ScalarAt (e : Extension G B) (F : Family G) (d : B → Density.Rule X Angle)
    (L q m r : ℕ) : Prop :=
  ∃ (b : Blocking L) (v u : Site → G →* U),
    b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ∃ (n : ℕ) (p : Readout X (Fin n) (b.net F.cell) L q m r),
      ∀ g, ∃ z : Angle, ∀ i, ∃ j,
        p.label j = e.rightHom g • p.label i ∧
        p.P j * ((b.product u g).val * p.P i) = (b.product u g).val * p.P i ∧
        (F.op L g * b.product v g).val * p.P i =
          scalar (z + Density.total m (p.label i) (d (e.rightHom g))) *
            ((b.product u g).val * p.P i)

/-- The cell size q, label action, density and bounds are common to the tail. -/
def FixedScalar (e : Extension G B) (F : Family G) (d : B → Density.Rule X Angle) : Prop :=
  ∃ q M r : ℕ, 0 < q ∧ F.cell.q ∣ q ∧ ∀ m, M ≤ m → ScalarAt e F d (q*m) q m r

theorem Blocking.Bounded.mono {L r t : ℕ} {b : Blocking L} (h : b.Bounded r) (ht : r ≤ t) :
    b.Bounded t := by
  intro x hx
  refine ⟨?_,(h x hx).2.trans ht⟩
  intro i hi j hj
  obtain ⟨s,hs,hs'⟩ := (h x hx).1 i hi j hj
  exact ⟨s, hs.trans ht, hs'.trans ht⟩

theorem conjugate_scalar (z : Angle) (X : Op) : conjugate (phase z.toMul) X = X := by
  rw [conjugate_apply, (show Commute (phase z.toMul).val X from scalar_comm z X).eq,
    mul_assoc, (phase z.toMul).property.2, mul_one]

/-- One operator equality up to the remaining sector-independent constant,
derived from the explicitly scheduled primitive. -/
theorem ScalarAt.onsite_ad {L q N n r k t : ℕ} (h : ScalarAt e F d L q (N*n) r)
    {f : Density.Rule X Angle}
    (hf : ∀ x y : Density.Config X, (∀ z ∈ box k, x z = y z) → Density.evaluate x f = Density.evaluate y f)
    (hp : ∀ x, Density.Periodic (N*n) x → ∀ g,
      Density.total (N*n) x (d g) = Density.blocked N n (g • x) f - Density.blocked N n x f)
    (hL : 0 < L) (hsize : L = q*N*n) (hd : 0 < q*N)
    (hperiod : 2*(r+q*k)+1 ∣ L) (hrt : r ≤ t) (ht : coloringBound (r+q*k) ≤ t) :
    OnsiteAdAt e F t L := by
  obtain ⟨b,v,u,hb,hu,m,p,hA⟩ := h
  obtain ⟨C,hC,hc⟩ := p.circuit f hf hL hsize hd hperiod ht
  refine ⟨b,v,u,adjCircuit C,hb.mono hrt,hu,hC.adj,fun g X hX ↦ ?_⟩
  obtain ⟨z,hz⟩ := hA g
  have he : (value C)⁻¹ * (F.op L g * b.product v g) * ((value C)⁻¹)⁻¹ =
      phase z.toMul * b.product u g := by
    refine p.toResolution.conjugate_diagonal hc (fun i ↦ ?_)
    obtain ⟨j,hj,hv,h⟩ := hz i
    refine ⟨j,hv,?_⟩
    rw [h, hp _ (p.periodic i), hj]
  rw [adjCircuit_value, he, conjugate_mul, conjugate_scalar]

/-- Periodic scalar sufficiency under explicitly specified descent hypotheses.
It applies to nonsplit extensions and retains all global phases. -/
theorem fixed_scalar_sufficient [Fintype B]
    (h : Admissible e F) (hs : FixedScalar e F d)
    (base : X → B) (hbase : ∀ g x, base (g • x) = g * base x)
    {a b : B → B → Density.Rule X Angle} {c : B → B → B → Density.Rule X Angle}
    (hd : Density.Lifts d a b c) (hz : Density.StrongZero c) :
    StablyOnsite e F := by
  obtain ⟨q,M,r,hq,hqd,hF⟩ := hs
  obtain ⟨f,hf⟩ := Density.periodic_primitive base hbase hd hz
  obtain ⟨k,hk⟩ := Density.bounded_support f
  let N := Fintype.card B
  let P := 2*(r+q*k)+1
  have hn : 0 < N := Fintype.card_pos
  have hp : 0 < P := Nat.succ_pos _
  have hqn := Nat.mul_pos hq hn
  apply (scalar_lift h).mp
  refine ⟨q*N*P,q*M,max r (coloringBound (r+q*k)),Nat.mul_pos hqn hp,
    dvd_trans hqd (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)),fun L hL ↦ ?_⟩
  have hc : P ∣ L := dvd_trans (dvd_mul_left _ _) hL.2.2
  obtain ⟨n,hn'⟩ := (dvd_trans (dvd_mul_right _ _) hL.2.2 : q*N ∣ L)
  have he : q*(N*n) = L := by rw [← Nat.mul_assoc, ← hn']
  have hm : M ≤ N*n := Nat.le_of_mul_le_mul_left (he.symm ▸ hL.2.1) hq
  have ha := hF (N*n) hm
  rw [he] at ha
  exact ha.onsite_ad hk (hf n) hL.1 hn' hqn hc (le_max_left _ _) (le_max_right _ _)

end Onsiteability
