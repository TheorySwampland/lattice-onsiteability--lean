import Onsiteability.ArcAssociator

/-! # The measured lower endpoint yields the negative strong four-class -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U}
variable {C H : B → B → U} {G : B → B → B → U}
  {u : B → Density.Rule L Angle} {a b : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {M : Finset Point} {l : ℤ} {n d : ℕ}

theorem four_score (t : Density.Lifts u a b c) (o : L) (d : ℕ) (i : Point)
    (g h k r : B) (y : Config L) :
    (-endpoint d i c g h k y) + (-endpoint d i c g (h*k) r y) +
      (-endpoint d i c h k r (g⁻¹ • y)) +
        -((-endpoint d i c (g*h) k r y)+(-endpoint d i c g h (k*r) y)) =
      -strong o c g h k r := by
  let z := (g*h*k*r)⁻¹ • y
  have m := congrFun (congrArg (sample d z) (t.constant o g h k r)) i
  simp only [d₃,map_add,map_sub,sample_pull,sample_const,Pi.add_apply,Pi.sub_apply] at m
  have e : r • z = (g*h*k)⁻¹ • y := by unfold z; rw [mul_inv_rev,mul_smul,smul_inv_smul]
  rw [e] at m
  simp only [endpoint,← mul_smul,← mul_inv_rev,← mul_assoc]
  rw [← m]
  unfold z
  abel

theorem four_operator (t : Density.Lifts u a b c) (o : L) {i : Point}
    (m : Shifts p x D) (v : ∀ g h, Diagonal p x (C g h)) (w : ∀ g h, Diagonal p x (H g h))
    (y : ∀ g h k, Values p x (G g h k) (fun z ↦ -endpoint d i c g h k z)) (g h k r : B) :
    nu D C H G g h k r = phase (-strong o c g h k r).toMul :=
  (four_formula (b := fun g h k z ↦ -endpoint d i c g h k z) m v w y g h k r).constant
    (four_score t o d i g h k r)

end Onsiteability.Plaquette
