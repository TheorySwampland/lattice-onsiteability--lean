import Onsiteability.DiagonalDelta

/-! # The two endpoint values from the scalar arc of the actual defect -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U}
variable {C H : B → B → U} {G : B → B → B → U}
  {u : B → Density.Rule L Angle} {a b : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {M : Finset Point} {l : ℤ} {n d : ℕ}

def arcAngle (M : Finset Point) (d : ℕ) (a b : B → B → Density.Rule L Angle)
    (g h : B) (y : Config L) :=
  arcSum M rightHalf d ((g*h)⁻¹ • y) (a g h) (b g h)

def endpoint (d : ℕ) (i : Point) (c : B → B → B → Density.Rule L Angle)
    (g h k : B) (y : Config L) :=
  sample d ((g*h*k)⁻¹ • y) (c g h k) i

theorem label_associator (t : Density.BlockLift d u a b c) (q : Spans M l n)
    (g h k : B) (y : Config L) :
    arcAngle M d a b g h y + arcAngle M d a b (g*h) k y +
        -(arcAngle M d a b h k (g⁻¹ • y) + arcAngle M d a b g (h*k) y) =
      -endpoint d (pole l) c g h k y + endpoint d (pole (l+n)) c g h k y := by
  have r := arc_phase t q ((g*h*k)⁻¹ • y) g h k
  have e : k • (g*h*k)⁻¹ • y = (g*h)⁻¹ • y := by rw [mul_inv_rev,mul_smul,smul_inv_smul]
  rw [e] at r
  simp only [arcAngle,endpoint,← mul_smul,← mul_inv_rev,← mul_assoc]
  rw [show ∀ a b : Angle, -a+b = -(a-b) from fun a b ↦ by abel,← r]
  abel

theorem arc_gamma (t : Density.BlockLift d u a b c) (q : Spans M l n)
    (m : Shifts p x D)
    (v : ∀ g h, Values p x (C g h) (arcAngle M d a b g h)) (g h k : B) :
    Values p x (gamma D C g h k) (fun y ↦
      -endpoint d (pole l) c g h k y + endpoint d (pole (l+n)) c g h k y) := by
  have e := ((v g h).mul (v (g*h) k)).mul (((v h k).moved m g).mul (v g (h*k))).inv
  intro i
  dsimp only
  rw [← label_associator t q]
  exact e i

theorem gamma_factors (t : Density.BlockLift d u a b c) (q : Spans M l n)
    (m : Shifts p x D)
    (v : ∀ g h, Values p x (C g h) (arcAngle M d a b g h))
    (g h k : B) {U V : Onsiteability.U}
    (left : Values p x U (fun y ↦ -endpoint d (pole l) c g h k y))
    (right : Values p x V (endpoint d (pole (l+n)) c g h k)) :
    gamma D C g h k = U*V :=
  (arc_gamma t q m v g h k).unique (left.mul right)

end Onsiteability.Plaquette
