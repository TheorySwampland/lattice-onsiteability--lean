import Onsiteability.SignWord

/-!
# Crossing two bilinears on any injectively labelled set of modes

The sign counts the four possible collisions, with multiplicity. In
particular two coincident unoriented edges commute. There is no need to
enumerate all relative positions or to ignore small periodic systems.
-/

noncomputable section
namespace Onsiteability.SignWord
open Density.Texture

def Swap (a b : U) (t : F₂) : Prop := a*b = sg t * (b*a)

namespace Swap

variable {a b c : U} {t w : F₂}

theorem symm (h : Swap a b t) : Swap b a t := by
  unfold Swap at *
  rw [h,← mul_assoc,sg_sq,one_mul]

theorem mul_right (h : Swap a b t) (k : Swap a c w) : Swap a (b*c) (t+w) := by
  unfold Swap at *
  rw [← mul_assoc,h,mul_assoc,mul_assoc b,k,sg_move w b,← mul_assoc,← sg_add,mul_assoc b c a]

theorem mul_left (h : Swap a c t) (k : Swap b c w) : Swap (a*b) c (t+w) :=
  (h.symm.mul_right k.symm).symm

end Swap

variable {T : Type} [DecidableEq T] {f : T → Address}

def hit (i j : T) : F₂ := if i = j then 1 else 0

theorem hit_comm (i j : T) : hit i j = hit j i := by simp [hit,eq_comm]

theorem cross (hf : Function.Injective f) (a b : T) :
    Swap (majorana (f a)) (majorana (f b)) (1 + hit a b) := by
  by_cases h : a = b
  · subst b
    simp [Swap,hit,bit_plus]
  · simp only [Swap,hit,ite_eq_right h,add_zero,sg_one,neg_mul,one_mul]
    exact majorana_anticomm (hf.ne h)

theorem pair_cross (hf : Function.Injective f) (a b c d : T) :
    Swap (pairGate (f a) (f b)) (pairGate (f c) (f d))
      (hit a c + hit a d + (hit b c + hit b d)) := by
  have h := ((cross hf a c).mul_right (cross hf a d)).mul_left
    ((cross hf b c).mul_right (cross hf b d))
  have he (i j : F₂) : 1+i+(1+j) = i+j := by rw [add_add_add_comm,bit_plus,zero_add]
  rw [he,he] at h
  exact h

end Onsiteability.SignWord
