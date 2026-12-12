import Onsiteability.SignProduct

/-!
# Moving an actual symmetry through a controlled word

An input column may be degenerate. The reference operator may move that
column to a different label. Only the individual Majorana gates and
their products need to preserve the input label.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture

def OnColumn (P : Op) (u v : U) : Prop := u.val * P = v.val * P

namespace OnColumn
variable {P : Op} {u v w : U}

theorem trans (h : OnColumn P u v) (k : OnColumn P v w) : OnColumn P u w := Eq.trans h k

theorem left (h : OnColumn P u v) (a : U) : OnColumn P (a*u) (a*v) := by
  change a.val*u.val*P = a.val*v.val*P
  rw [mul_assoc,mul_assoc,h]

theorem right (h : OnColumn P u v) (a : U) (ha : Commute a.val P) :
    OnColumn P (u*a) (v*a) := by
  change u.val*a.val*P = v.val*a.val*P
  rw [mul_assoc,mul_assoc,ha.eq,← mul_assoc,← mul_assoc,h]

end OnColumn

/-- A signed commutation relation which only has to hold on P. -/
def Rotates (P : Op) (V u : U) (t : F₂) : Prop :=
  Commute u.val P ∧ OnColumn P (V*u) (sg t * (u*V))

namespace Rotates
variable {P : Op} {V u v : U} {t w : F₂}

theorem one (P : Op) (V : U) : Rotates P V 1 0 := by
  refine ⟨Commute.one_left _,?_⟩
  rw [sg_zero,mul_one,one_mul,one_mul]
  rfl

theorem scalar (P : Op) (V : U) (a : F₂) : Rotates P V (sg a) 0 := by
  refine ⟨scalar_comm (sign a) P,?_⟩
  rw [sg_zero,one_mul,(sg_comm a _).eq]
  rfl

theorem mul (h : Rotates P V u t) (k : Rotates P V v w) :
    Rotates P V (u*v) (t+w) := by
  refine ⟨h.1.mul_left k.1,?_⟩
  rw [← mul_assoc]
  have he := h.2.right v k.1
  rw [mul_assoc (sg t),mul_assoc u] at he
  have hf := (k.2.left u).left (sg t)
  rw [sg_move w u,← mul_assoc (sg t) (sg w),← sg_add,← mul_assoc u] at hf
  exact he.trans hf

theorem power (h : Rotates P V u t) (b : F₂) :
    Rotates P V (parityPower u (Multiplicative.ofAdd b)) (b*t) := by
  rcases cases_bit b with rfl | rfl
  · rw [zero_mul]
    exact one _ _
  · rw [one_mul]
    exact h

end Rotates

variable {ι : Type} [DecidableEq ι] (K : Form ι) {u : ι → U} {t : ι → F₂} {P : Op} {V : U}

theorem ordered_rotation (h : ∀ i, Rotates P V (u i) (t i)) (l : List ι) (a : ι → F₂) :
    Rotates P V (ordered K u l a).op (l.map fun i ↦ a i * t i).sum := by
  induction l with
  | nil => exact Rotates.one _ _
  | cons i l ih =>
    rw [step_op,List.map_cons,List.sum_cons,← zero_add (a i * t i + _)]
    exact (Rotates.scalar _ _ _).mul (((h i).power _).mul ih)

theorem product_rotation [Fintype ι] (h : ∀ i, Rotates P V (u i) (t i)) (a : ι → F₂) :
    Rotates P V (product K u a) (∑ i, a i * t i) := by
  have hh := ordered_rotation K h Finset.univ.toList a
  rw [Finset.sum_map_toList] at hh
  exact hh

end Onsiteability.SignWord
