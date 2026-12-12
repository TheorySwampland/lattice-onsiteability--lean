import Onsiteability.LabelDiagonal

/-! # The canonical half-interval discrepancy vanishes on the same labels -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {u v : U} {f g : Config L → Angle}
variable {C H : B → B → U} {G : B → B → B → U}

def Diagonal (p : Resolution R I) (x : I → Config L) (u : U) :=
  ∃ f, Values p x u f

theorem Values.diagonal (h : Values p x u f) : Diagonal p x u := ⟨f,h⟩

theorem Diagonal.trivial (h : Diagonal p x u) (k : Diagonal p x v) : act u v = v := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact a.conjugated b

theorem Diagonal.moved (h : Diagonal p x u) (m : Shifts p x D) (g : B) :
    Diagonal p x (act (D g) u) := by
  obtain ⟨_,a⟩ := h
  exact (a.moved m g).diagonal

theorem Diagonal.twice (h : Diagonal p x u) (m : Shifts p x D) (g k : B) :
    act (D g * D k) u = act (D (g*k)) u := by
  obtain ⟨f,a⟩ := h
  have y := (a.moved m k).moved m g
  simp only [← mul_smul,← mul_inv_rev] at y
  rw [← act_act]
  exact y.unique (a.moved m _)

theorem discrepancy (m : Shifts p x D) (v : ∀ g h, Diagonal p x (C g h))
    (u : ∀ g h, Diagonal p x (H g h)) (g h k l : B) :
    delta D C H g h k l = 1 := by
  rw [delta,← act_act,(u k l).twice m,(v g h).trivial ((u k l).moved m _),mul_inv_cancel]

theorem four_formula (m : Shifts p x D) (v : ∀ g h, Diagonal p x (C g h))
    (u : ∀ g h, Diagonal p x (H g h)) {b : B → B → B → Config L → Angle}
    (a : ∀ g h k, Values p x (G g h k) (b g h k)) (g h k l : B) :
    Values p x (nu D C H G g h k l) (fun y ↦
      b g h k y + b g (h*k) l y + b h k l (g⁻¹ • y) +
        -(b (g*h) k l y + b g h (k*l) y)) := by
  rw [nu,numerator,denominator,discrepancy m v u,mul_one,
    (v g h).trivial (a _ _ _).diagonal,
    ((v h k).moved m g).trivial (a _ _ _).diagonal,
    (v k l).twice m,((v k l).moved m (g*h)).trivial (a _ _ _).diagonal]
  exact (((a g h k).mul (a g (h*k) l)).mul ((a h k l).moved m g)).mul
    (((a (g*h) k l).mul (a g h (k*l))).inv)

end Onsiteability.Plaquette
