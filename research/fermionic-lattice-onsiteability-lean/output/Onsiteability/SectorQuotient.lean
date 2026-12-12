import Onsiteability.CalculatedDisk

/-!
# Comparing a sector product with the actual cutoff of a boundary circuit

Write the omitted arc on the left. Inverting the full circuit then acts
on a middle input first by the omitted factor, which fixes that input.
-/

noncomputable section
namespace Onsiteability
variable {s : CircleNet} {a b e w : ℝ} {L m : ℕ} {C : Circuit} {p q : U}

theorem CircleNet.Step.sector_quotient (v : s.Step L m e) (he : 0 ≤ e)
    (hw : (m:ℝ)*e ≤ w) (length : a+w ≤ b-w)
    (hc : ValidCircuit s.n s.active L m C) (t : value C = q*p)
    (u : LocalEven (s.arc (a-w) (b+w)) p) (z : LocalEven (s.arc (b-w) (a+s.period+w)) q) :
    LocalEven (s.arc (a-w) (a+w) ⊔ s.arc (b-w) (b+w))
      (p * (value (cutoff (s.slice a b) C))⁻¹) := by
  have hw' := (mul_nonneg (Nat.cast_nonneg m) he).trans hw
  have h := (cutoff_valid hc (s.slice a b)).local_value.mono
    (s.mono (by linarith : a-w ≤ a) (by linarith : b ≤ b+w))
  apply (u.mul h.inv).trim (S := s.arc (a+w) (b-w))
  · rw [sup_right_comm,s.split (by linarith) length,s.split (by linarith) (by linarith)]
  intro X hx
  have y := (v.localize (a+w) (b-w) he hw hc.adj hx).2
  rw [add_sub_cancel_right,sub_add_cancel,cutoff_adj,adjCircuit_value,adjCircuit_value,t,
    mul_inv_rev,conjugate_mul,z.inv.fixes (Prod.disjoint_iff.mp
      (s.disjoint (a := a+w) (b := b-w) (c := b-w) (d := a+s.period+w)
        le_rfl (by linarith)).symm) hx] at y
  rw [conjugate_mul,← y,← conjugate_mul,mul_inv_cancel,conjugate_one]

end Onsiteability
