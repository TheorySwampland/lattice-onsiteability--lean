import Onsiteability.Strong
import Onsiteability.OddCocycle
import Onsiteability.Diagonal
import Mathlib.Tactic.Ring

/-!
# Binary densities and their sign character

All rules are evaluated on the *input* field. A pointwise product uses the
union of the two finite supports. The underlying additive groups are exactly
those used in the spatial exactness and scalar descent theorems.
-/

noncomputable section
namespace Onsiteability.Density.Texture

abbrev F₂ := ZMod 2
abbrev Bits (L : Type) := Rule L F₂

variable {L B : Type} [Group B] [MulAction B L]

theorem neg_bit (a : F₂) : -a = a := (show ∀ i : ZMod 2, -i = i by decide) a

theorem bit_plus (a : F₂) : a + a = 0 := by
  exact (show ∀ i : ZMod 2, i+i = 0 by decide) a

theorem field_minus (a : Bits L) : -a = a := rule_ext fun _ ↦ neg_bit _

theorem field_plus (a : Bits L) : a + a = 0 := rule_ext fun _ ↦ bit_plus _

def prod (a b : Bits L) : Bits L :=
  ⟨fun x ↦ evaluate x a * evaluate x b,by
    obtain ⟨A,hA⟩ := a.property
    obtain ⟨C,hC⟩ := b.property
    exact ⟨A ∪ C,fun x y h ↦ congrArg₂ (· * ·)
      (hA x y fun i hi ↦ h i (Finset.mem_union_left _ hi))
      (hC x y fun i hi ↦ h i (Finset.mem_union_right _ hi))⟩⟩

scoped infixl:70 " ⊙ " => Onsiteability.Density.Texture.prod

@[simp] theorem eval_prod (x : Config L) (a b : Bits L) :
    evaluate x (a ⊙ b) = evaluate x a * evaluate x b := rfl

theorem pull_prod (g : B) (a b : Bits L) : pull g (a ⊙ b) = pull g a ⊙ pull g b := rfl

def diff (p : Point) : End (Bits L) := move p - 1

@[simp] theorem diff_const (p : Point) (a : F₂) : diff p (const L a) = 0 := by
  rw [diff,end_sub,move_const,end_id,sub_self]

theorem diff_eval (p : Point) (x : Config L) (a : Bits L) :
    evaluate x (diff p a) = evaluate (translate p x) a - evaluate x a := rfl

theorem pull_diff (g : B) (p : Point) (f : Bits L) :
    pull g (diff p f) = diff p (pull g f) :=
  commute_at ((pull_comm g p).sub_right (Commute.one_right _)) _

theorem diff_comm (p q : Point) (f : Bits L) : diff p (diff q f) = diff q (diff p f) :=
  commute_at (((move_comm p q).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)) _

theorem diff_const_prod (p : Point) (u : F₂) (a : Bits L) :
    diff p (const L u ⊙ a) = const L u ⊙ diff p a := by
  apply rule_ext
  intro x
  simp only [eval_prod,diff_eval,evaluate_const,mul_sub]

theorem leibniz (p : Point) (a b : Bits L) :
    diff p (a ⊙ b) = diff p a ⊙ b + a ⊙ diff p b + diff p a ⊙ diff p b := by
  apply rule_ext
  intro x
  simp only [map_add,diff_eval,eval_prod]
  ring

/-- Local polarization identity (4) of the square-lattice construction. -/
theorem polarization (u w : Bits L) :
    (diff ex u + diff ey u) ⊙ diff ex (diff ey w) +
      (diff ex u ⊙ diff ey w + diff ey u ⊙ diff ex w) =
    diff ex (u ⊙ diff ey w) + diff ey (u ⊙ diff ex w) := by
  rw [leibniz,leibniz,diff_comm ey ex w]
  have h : u ⊙ diff ex (diff ey w) + u ⊙ diff ex (diff ey w) = 0 := field_plus _
  have he : (diff ex u + diff ey u) ⊙ diff ex (diff ey w) =
      diff ex u ⊙ diff ex (diff ey w) + diff ey u ⊙ diff ex (diff ey w) := by
    apply rule_ext
    intro x
    simp only [map_add,eval_prod,add_mul]
  rw [he]
  conv_lhs => rw [← add_zero (_ + _),← h]
  abel

/-- iota from the binary additive group to exact phases. -/
def sign : F₂ →+ Angle where
  toFun a := Additive.ofMul (bitSign (Multiplicative.ofAdd a))
  map_zero' := congrArg Additive.ofMul bitSign_one
  map_add' a b := by
    have h (i j : Bit) : bitSign (i*j) = bitSign i * bitSign j := by
      rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;> simp
    exact congrArg Additive.ofMul (h (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))

theorem sign_pair (i j : Bit) :
    sign (i.toAdd * j.toAdd) = Additive.ofMul (crossingSign i j) := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
    simp [show odd.toAdd = (1 : ZMod 2) from rfl]
  rfl

def liftSign : Bits L →+ Rule L Angle where
  toFun a := ⟨fun x ↦ sign (evaluate x a),by
    obtain ⟨S,hS⟩ := a.property
    exact ⟨S,fun x y h ↦ congrArg sign (hS x y h)⟩⟩
  map_zero' := rule_ext fun _ ↦ sign.map_zero
  map_add' _ _ := rule_ext fun _ ↦ sign.map_add _ _

@[simp] theorem liftSign_eval (x : Config L) (a : Bits L) :
    evaluate x (liftSign a) = sign (evaluate x a) := rfl

theorem liftSign_pull (g : B) (a : Bits L) :
    pull g (liftSign a) = liftSign (pull g a) := rfl

theorem liftSign_diff (p : Point) (a : Bits L) :
    (move (L := L) (A := Angle) p - 1) (liftSign a) = liftSign (diff p a) := by
  rw [diff,end_sub,end_sub,end_id,end_id,map_sub]
  rfl

end Onsiteability.Density.Texture
