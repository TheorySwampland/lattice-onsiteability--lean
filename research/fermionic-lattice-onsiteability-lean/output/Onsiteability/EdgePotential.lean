import Onsiteability.EdgeGate

/-!
# The value of the order form on exact binary fields

This calculation is on the finite periodic group itself. No choice of
representatives is used for shifting the finite sums.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

variable {T : Type} [AddCommGroup T] (x y : T)

def step (x : T) (u : T → F₂) (v : T) : F₂ := u (v+x) - u v

def gradient (u : T → F₂) (i : Edge T) : F₂ := step (if i.1 then y else x) u i.2

@[simp] theorem step_add (x : T) (u w : T → F₂) (v : T) :
    step x (u+w) v = step x u v + step x w v := by simp [step,add_sub_add_comm]

theorem step_swap (u : T → F₂) : step x (step y u) = step y (step x u) := by
  funext v
  unfold step
  rw [add_right_comm v x y]
  abel

theorem gradient_add (u w : T → F₂) :
    gradient x y (u+w) = gradient x y u + gradient x y w :=
  funext fun _ ↦ step_add _ _ _ _

theorem row_gradient_E (u : T → F₂) (v : T) :
    row x y (E v) (gradient x y u) = step x (step y u) v := by
  change step x u v + step x u (v+y) = _
  rw [step_swap]
  change _ = step x u (v+y) - step x u v
  rw [sub_eq_add_neg,neg_bit,add_comm]

theorem row_gradient_N (u : T → F₂) (v : T) :
    row x y (N v) (gradient x y u) = step x (step y u) v := by
  change step y u v + step y u (v-x) + row x y (E v) (gradient x y u) +
    row x y (E (v-x)) (gradient x y u) = _
  rw [row_gradient_E,row_gradient_E,show step x (step y u) (v-x) =
    step y u v - step y u (v-x) by rw [step,sub_add_cancel],
    add_right_comm,← add_sub_assoc,add_right_comm (step y u v),bit_plus,zero_add,sub_self,zero_add]

variable [Fintype T]

theorem form_gradient (a : Edges T) (u : T → F₂) :
    form x y a (gradient x y u) =
      ∑ v, (a (E v) + a (N v)) * step x (step y u) v := by
  simp only [form_sum,row_gradient_E,row_gradient_N,add_mul]

def squarePhase (u : T → F₂) : F₂ := ∑ v, step x u v * step y u v

theorem sum_step (u : T → F₂) : ∑ v, step x u v = 0 := by
  unfold step
  rw [Finset.sum_sub_distrib,
    show (∑ v, u (v+x)) = ∑ v, u v from Equiv.sum_comp (Equiv.addRight x) u,sub_self]

omit [Fintype T] in
theorem step_product (u w : T → F₂) (v : T) :
    step x (fun i ↦ u i * w i) v =
      step x u v * w v + u v * step x w v + step x u v * step x w v := by
  unfold step
  ring

omit [Fintype T] in
theorem step_polarization (u w : T → F₂) (v : T) :
    (step x u v + step y u v) * step x (step y w) v +
      (step x u v * step y w v + step y u v * step x w v) =
    step x (fun i ↦ u i * step y w i) v + step y (fun i ↦ u i * step x w i) v := by
  rw [step_product,step_product,step_swap y x w,add_mul]
  conv_lhs => rw [← add_zero (_ + _),← bit_plus (u v * step x (step y w) v)]
  abel

theorem square_polarization (u w : T → F₂) :
    form x y (gradient x y u) (gradient x y w) =
      squarePhase x y (u+w) - squarePhase x y u - squarePhase x y w := by
  have hz := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ step_polarization x y u w v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f := fun v ↦
    step x (fun i ↦ u i * step y w i) v),sum_step,sum_step,zero_add] at hz
  rw [form_gradient]
  change (∑ v, (step x u v + step y u v) * step x (step y w) v) = _
  rw [eq_neg_of_add_eq_zero_left hz,neg_bit,squarePhase,squarePhase,squarePhase,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [step_add,step_add]
  ring

end Onsiteability.Texture
