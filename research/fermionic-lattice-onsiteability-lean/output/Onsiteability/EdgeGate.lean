import Onsiteability.EdgeForm

/-!
# The order form is realized by the actual CAR gates

The horizontal and vertical offsets can be any nonzero elements of a
finite abelian group. The mixed sign is calculated without requiring
the four collision positions to be distinct.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

variable {T : Type} [AddCommGroup T] [DecidableEq T] (x y : T)

theorem hit_shift (v w a : T) : hit (v+a) w = hit v (w-a) := by simp [hit,eq_sub_iff_add_eq]

theorem hit_translate (v w a : T) : hit (v-a) (w-a) = hit v w := by simp [hit]

theorem parallel (v w a : T) :
    hit v w + hit v (w-a) + (hit (v-a) w + hit (v-a) (w-a)) =
    hit v (w-a) + hit (v-a) w := by
  rw [hit_translate,add_comm (hit (v-a) w),add_add_add_comm,bit_plus,zero_add]

def gate (f : T → Address) (i : Edge T) : U :=
  pairGate (f i.2) (f (i.2 - if i.1 then x else y))

variable {x y} {f : T → Address} (hf : Function.Injective f)
  (hx : x ≠ 0) (hy : y ≠ 0)

include hf in
theorem parallel_swap (a v w : T) :
    Swap (pairGate (f v) (f (v-a))) (pairGate (f w) (f (w-a)))
      (hit v (w-a) + hit (v-a) w) := by
  have h := pair_cross hf v (v-a) w (w-a)
  rw [parallel] at h
  exact h

variable [Fintype T]

include hf in
theorem horizontal_swap (x y v w : T) :
    Swap (gate x y f (E v)) (gate x y f (E w))
      (form x y (atom (E v)) (atom (E w)) + form x y (atom (E w)) (atom (E v))) := by
  rw [form_EE,form_EE,hit_comm w v,add_add_add_comm,bit_plus,zero_add,
    hit_shift,hit_shift,hit_comm w (v-y)]
  exact parallel_swap hf y v w

include hf in
theorem vertical_swap (x y v w : T) :
    Swap (gate x y f (N v)) (gate x y f (N w))
      (form x y (atom (N v)) (atom (N w)) + form x y (atom (N w)) (atom (N v))) := by
  rw [form_NN,form_NN,hit_comm w v,add_add_add_comm,bit_plus,zero_add,
    hit_comm (w-x) v,add_comm]
  exact parallel_swap hf x v w

include hf in
theorem mixed_swap (x y v w : T) :
    Swap (gate x y f (N v)) (gate x y f (E w))
      (form x y (atom (N v)) (atom (E w)) + form x y (atom (E w)) (atom (N v))) := by
  rw [form_NE,form_EN,add_zero,hit_shift,hit_shift]
  exact pair_cross hf v (v-x) w (w-y)

include hf hx hy in
theorem gate_relations : Relations (form x y) (gate x y f) := by
  constructor
  · rintro ⟨b,v⟩
    cases b
    · change pairGate (f v) (f (v-y)) * pairGate (f v) (f (v-y)) =
        sg (form x y (atom (E v)) (atom (E v)))
      have hv : v ≠ v-y := by simpa [eq_sub_iff_add_eq] using hy
      rw [OddEndpoint.pair_square (hf.ne hv),form_EE]
      simp [hit,hy]
    · change pairGate (f v) (f (v-x)) * pairGate (f v) (f (v-x)) =
        sg (form x y (atom (N v)) (atom (N v)))
      have hv : v ≠ v-x := by simpa [eq_sub_iff_add_eq] using hx
      rw [OddEndpoint.pair_square (hf.ne hv),form_NN]
      simp [hit,Ne.symm hv]
  · rintro ⟨i,v⟩ ⟨j,w⟩
    cases i <;> cases j
    · exact horizontal_swap hf x y v w
    · rw [add_comm]
      exact (mixed_swap hf x y w v).symm
    · exact mixed_swap hf x y v w
    · exact vertical_swap hf x y v w

/-- The corrected unitary for one fixed classical field. -/
def unit (x y : T) (f : T → Address) : Edges T → U :=
  product (form x y) (gate x y f)

include hf hx hy in
theorem unit_mul (a b : Edges T) :
    unit x y f a * unit x y f b = sg (form x y a b) * unit x y f (a+b) :=
  (gate_relations hf hx hy).product_mul a b

end Onsiteability.Texture
