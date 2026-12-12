import Onsiteability.Transport

/-! # Residues in the output-label convention, equations (2), (8) and (10) -/

noncomputable section
namespace Onsiteability.Face
variable {G B A X : Type} [Group G] [Group B] [Group A] [MulAction B X]
  {e : Extension G B} (s : Section e) {V R : G →* A} {C : X → A}

def output (s : Section e) (V R : G →* A) (C : X → A) (g : B) (z : X) :=
  residue e V R C (lift s g) (g⁻¹ • z)

theorem residue_right (hp : V (parity e) = R (parity e))
    (c : ∀ x, Commute (R (parity e)) (C x)) (g : G) (i : Bit) (x : X) :
    residue e V R C (g*e.inl i) x = residue e V R C g x := by
  rcases bit_cases i with rfl|rfl
  · rw [map_one,mul_one]
  change residue e V R C (g*parity e) x = _
  rw [← residue_mul,residue_parity V R C hp x (c x),act_one,mul_one,
    show e.rightHom (parity e) = 1 from e.rightHom_inl _,one_smul]

theorem quotient_residue (hp : V (parity e) = R (parity e))
    (c : ∀ x, Commute (R (parity e)) (C x)) {g k : G}
    (h : e.rightHom g = e.rightHom k) (x : X) :
    residue e V R C g x = residue e V R C k x := by
  have m : k⁻¹*g ∈ e.inl.range := by
    rw [e.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  obtain ⟨i,hi⟩ := m
  have t := residue_right hp c k i x
  rwa [hi,mul_inv_cancel_left] at t

variable (hp : V (parity e) = R (parity e)) (c : ∀ x, Commute (R (parity e)) (C x))
include hp c

theorem output_eval (g : G) (z : X) :
    output s V R C (e.rightHom g) z = (C z)⁻¹ * V g * C ((e.rightHom g)⁻¹ • z) * (R g)⁻¹ := by
  rw [output,quotient_residue hp c (proj_lift s (e.rightHom g) : _ = e.rightHom g),
    residue,smul_inv_smul]

theorem output_mul (g k : B) (z : X) :
    output s V R C (g*k) z =
      output s V R C g z * act (R (lift s g)) (output s V R C k (g⁻¹ • z)) := by
  have h : e.rightHom (lift s (g*k)) = e.rightHom (lift s g * lift s k) := by simp
  rw [output,quotient_residue hp c h,← residue_mul,proj_lift,mul_inv_rev,mul_smul,smul_inv_smul]
  rfl

theorem output_primitive (b : X → B) (hb : ∀ g x, b (g • x) = g * b x) (g : B) (z : X) :
    output s V R C g z * act (R (lift s g)) (output s V R C (b (g⁻¹ • z)) (g⁻¹ • z)) =
      output s V R C (b z) z := by
  rw [← output_mul s hp c,hb,mul_inv_cancel_left]

end Onsiteability.Face
