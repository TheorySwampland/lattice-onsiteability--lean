import Onsiteability.ColumnGrade

/-! # Degree of the actual four-factor associator on a joint resolution -/

noncomputable section
namespace Onsiteability
open Density.Texture

theorem hold_mul {P : Op} {u v : U} (m : conjugate u P = P) (h : conjugate v P = P) :
    conjugate (u*v) P = P := by rw [conjugate_mul,h,m]

theorem hold_conjugate {P Q : Op} {u v : U} (m : conjugate u P = Q) (h : conjugate v P = P) :
    conjugate (act u v) Q = Q := by
  rw [conjugate_act,← m,← conjugate_mul u⁻¹,inv_mul_cancel,conjugate_one,h]

theorem hold_inv {P : Op} {u : U} (m : conjugate u P = P) : conjugate u⁻¹ P = P := by
  have h := congrArg (conjugate u⁻¹) m
  rwa [← conjugate_mul,inv_mul_cancel,conjugate_one,eq_comm] at h

namespace ColumnGrade
variable {B : Type} [Group B] {R : Region} {P Q : Op} {D : B → U} {C : B → B → U}

theorem associator {g h k : B} {a b c d z : F₂}
    (t : conjugate (D g) P = Q) (u : ColumnGrade R P (D g) z)
    (v : conjugate (C (g*h) k) Q = Q) (w : conjugate (C h k) P = P)
    (y : conjugate (C g (h*k)) Q = Q)
    (a₀ : ColumnGrade R Q (C g h) a) (b₀ : ColumnGrade R Q (C (g*h) k) b)
    (c₀ : ColumnGrade R P (C h k) c) (d₀ : ColumnGrade R Q (C g (h*k)) d) :
    ColumnGrade R Q (gamma D C g h k) (a+b-(c+d)) := by
  have l := a₀.mul b₀ v
  have r := (u.conjugated c₀ t w).mul d₀ y
  have s := hold_mul (hold_conjugate t w) y
  rw [gamma,sub_eq_add_neg]
  exact l.mul (r.inv s) (hold_inv s)

theorem measure {I : Type} [Fintype I] {T : Region} (p : Resolution T I)
    (u : ∀ g i, ∃ j a, conjugate (D g) (p.P j) = p.P i ∧ ColumnGrade R (p.P j) (D g) a)
    (t : B → B → I → F₂) (l : ∀ g h i, conjugate (C g h) (p.P i) = p.P i ∧
      ColumnGrade R (p.P i) (C g h) (t g h i))
    (g h k : B) (z : F₂)
    (e : ∀ i j, conjugate (D g) (p.P j) = p.P i →
      t g h i + t (g*h) k i - (t h k j + t g (h*k) i) = z) :
    EndDegree R (gamma D C g h k) (Multiplicative.ofAdd z) := by
  apply full p
  intro i
  obtain ⟨j,a,m,v⟩ := u g i
  rw [← e i j m]
  exact associator m v (l _ _ i).1 (l _ _ j).1 (l _ _ i).1
    (l _ _ i).2 (l _ _ i).2 (l _ _ j).2 (l _ _ i).2

end ColumnGrade
end Onsiteability
