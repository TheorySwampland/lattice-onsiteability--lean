import Onsiteability.SignProduct
import Onsiteability.EdgeSign
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The local order table on a periodic square lattice

An E gate based at v touches v and v-y, an N gate touches v and v-x.
The form contains both diagonal terms, one orientation of the two
parallel collisions, and all four mixed collisions on the N row.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

abbrev Edge (T : Type) := Bool × T
abbrev Edges (T : Type) := Edge T → F₂

variable {T : Type} [AddCommGroup T] (x y : T)

def E (v : T) : Edge T := (false,v)
def N (v : T) : Edge T := (true,v)

def row (i : Edge T) (b : Edges T) : F₂ :=
  let v := i.2
  if i.1 then
    b (N v) + b (N (v-x)) + (b (E v) + b (E (v+y))) +
      (b (E (v-x)) + b (E (v-x+y)))
  else b (E v) + b (E (v+y))

theorem row_add (i : Edge T) (a b : Edges T) :
    row x y i (a+b) = row x y i a + row x y i b := by
  obtain ⟨d,v⟩ := i
  cases d <;> simp [row] <;> abel

variable [Fintype T]

def form : Form (Edge T) where
  toFun a :=
    { toFun b := ∑ i, a i * row x y i b
      map_zero' := by simp [row]
      map_add' b c := by simp only [row_add,mul_add,Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro b
    simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro c
    simp [add_mul,Finset.sum_add_distrib]

theorem form_apply (a b : Edges T) : form x y a b = ∑ i, a i * row x y i b := rfl

theorem form_sum (a b : Edges T) :
    form x y a b = ∑ v, (a (E v) * row x y (E v) b + a (N v) * row x y (N v) b) := by
  rw [form_apply,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,add_comm]
  rfl

variable [DecidableEq T]

theorem form_atom (i : Edge T) (b : Edges T) : form x y (atom i) b = row x y i b := by
  rw [form_apply,Finset.sum_eq_single i]
  · simp [atom]
  · intro j _ h
    simp [atom,h]
  · simp

omit [AddCommGroup T] [Fintype T] in
theorem atom_read (i j : Edge T) : atom j i = hit i j := by
  by_cases h : i = j <;> simp [h,atom,hit]

theorem form_EE (v w : T) :
    form x y (atom (E v)) (atom (E w)) = hit v w + hit (v+y) w := by
  simp [form_atom,row,atom_read,E,hit]

theorem form_EN (v w : T) : form x y (atom (E v)) (atom (N w)) = 0 := by
  simp [form_atom,row,atom_read,E,N,hit]

theorem form_NN (v w : T) :
    form x y (atom (N v)) (atom (N w)) = hit v w + hit (v-x) w := by
  simp [form_atom,row,atom_read,E,N,hit]

theorem form_NE (v w : T) :
    form x y (atom (N v)) (atom (E w)) =
      hit v w + hit (v+y) w + (hit (v-x) w + hit (v-x+y) w) := by
  simp [form_atom,row,atom_read,E,N,hit]

end Onsiteability.Texture
