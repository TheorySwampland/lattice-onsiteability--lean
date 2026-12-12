import Onsiteability.EdgePotential

/-!
# The elementary plaquette and its exact sign

A unit field on one vertex gives four nonzero edges. In the selected
order all pair corrections between these edges vanish. The CAR word,
however, is exactly minus one. This removes a possible linear character
from the evaluation on gradients.
-/

noncomputable section
namespace Onsiteability.Texture
open SignWord Density.Texture

theorem return_pair {a b c : Address} (hab : a ≠ b) (hac : a ≠ c) :
    pairGate a b * pairGate c a = pairGate b c := by
  rw [pairGate,pairGate,pairGate,majorana_anticomm hab,majorana_anticomm hac.symm,
    neg_mul_neg,mul_assoc,← mul_assoc (majorana a),majorana_self,one_mul]

theorem plaquette_sign {a b c d : Address} (hab : a ≠ b) (hcd : c ≠ d)
    (hca : c ≠ a) (hda : d ≠ a) (hdb : d ≠ b) :
    pairGate a b * pairGate c d * (pairGate a c * pairGate b d) = -1 := by
  rw [mul_assoc,← mul_assoc (pairGate c d),return_pair hcd hca,
    return_pair hda hdb,OddEndpoint.pair_square hab]

variable {T : Type} [AddCommGroup T] [DecidableEq T] (x y : T)

theorem step_atom (v w : T) : step x (atom v) w = hit w v + hit w (v-x) := by
  rw [step,sub_eq_add_neg,neg_bit,add_comm]
  simp [atom,hit,Pi.single_apply,eq_sub_iff_add_eq]

theorem gradient_atom (v : T) :
    gradient x y (atom v) = atom (E v) + atom (E (v-x)) + (atom (N v) + atom (N (v-y))) := by
  funext i
  obtain ⟨b,w⟩ := i
  cases b <;> simp [gradient,step_atom,atom_read,E,N,hit]

variable [Fintype T] {x y} (hx : x ≠ 0) (hy : y ≠ 0)
  (hxy : x ≠ y) (hopp : y ≠ -x)

include hx hy hxy in
theorem square_atom (v : T) : squarePhase x y (atom v) = 1 := by
  rw [squarePhase,Finset.sum_eq_single v]
  · have a : v ≠ v-x := by simpa [eq_sub_iff_add_eq] using hx
    have b : v ≠ v-y := by simpa [eq_sub_iff_add_eq] using hy
    simp [step_atom,hit,a,b]
  · intro w _ h
    have hne : v-x ≠ v-y := by simpa using hxy
    by_cases he : w = v-x
    · have h' : w ≠ v-y := he.symm ▸ hne
      simp [step_atom,hit,h,h']
    · simp [step_atom,hit,h,he]
  · simp

variable {f : T → Address} (hf : Function.Injective f)

include hf hx hy in
theorem two_atoms (i j : Edge T) (h : form x y (atom i) (atom j) = 0) :
    unit x y f (atom i + atom j) = gate x y f i * gate x y f j := by
  have hu (z : Edge T) : unit x y f (atom z) = gate x y f z :=
    (gate_relations hf hx hy).single z
  simpa only [h,sg_zero,one_mul,hu] using (unit_mul hf hx hy (atom i) (atom j)).symm

include hf hx hy hxy hopp in
theorem unit_gradient_atom (v : T) : unit x y f (gradient x y (atom v)) = -1 := by
  have hxv (w : T) : w ≠ w-x := by simpa [eq_sub_iff_add_eq] using hx
  have hyv (w : T) : w ≠ w-y := by simpa [eq_sub_iff_add_eq] using hy
  have ho : v+y ≠ v-x := by rw [sub_eq_add_neg]; exact fun h ↦ hopp (add_left_cancel h)
  have he : form x y (atom (E v)) (atom (E (v-x))) = 0 := by
    rw [form_EE]
    simp [hit,hxv,ho]
  have hn : form x y (atom (N v)) (atom (N (v-y))) = 0 := by
    rw [form_NN]
    simp [hit,hyv,hxy]
  have hm : form x y (atom (E v) + atom (E (v-x))) (atom (N v) + atom (N (v-y))) = 0 := by
    simp only [map_add,AddMonoidHom.add_apply,form_EN,add_zero]
  rw [gradient_atom,← one_mul (unit _ _ _ _),← sg_zero,← hm,← unit_mul hf hx hy,
    two_atoms hx hy hf _ _ he,two_atoms hx hy hf _ _ hn]
  change pairGate (f v) (f (v-y)) * pairGate (f (v-x)) (f (v-x-y)) *
    (pairGate (f v) (f (v-x)) * pairGate (f (v-y)) (f (v-y-x))) = _
  rw [sub_right_comm v y x,hm,sg_zero]
  exact plaquette_sign (hf.ne (hyv _)) (hf.ne (hyv _)) (hf.ne (hxv _).symm)
    (hf.ne (by intro h; exact ho (eq_sub_iff_add_eq.mp h.symm)))
    (hf.ne (by rw [sub_right_comm v x y]; exact (hxv _).symm))

end Onsiteability.Texture
