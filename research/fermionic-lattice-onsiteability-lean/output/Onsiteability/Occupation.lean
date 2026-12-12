import Onsiteability.Minimal

/-!
# The vacuum embedding used by the finite trace

Read the action of creation from PaperLib in its occupation coordinates.
The normalized vector in the statement belongs to the range of the
corresponding local minimal projection. No cyclicity of patchTrace or
ambient irreducibility is used for this step.
-/

noncomputable section
namespace Onsiteability

open CStarAlgebra
open scoped InnerProductSpace Classical

theorem op_mul_apply (X Y : Op) (v : Hilbert) : (X*Y) v = X (Y v) := rfl

theorem creator_kills {x : Address} {s : Finset (Address × Fin 1)} (hx : (x,0) ∈ s) :
    fermionicCreation Address 1 x 0 (fockHilbertBasis Address 1 s) = 0 := by
  let b := fockHilbertBasis Address 1
  apply b.repr.injective
  rw [map_zero]
  apply lp.ext
  funext t
  have he := fermionicCreation_conj_repr_apply Address 1 x 0 (b.repr (b s)) t
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show (fockHilbertBasis Address 1).repr.symm (b.repr (b s)) = b s from
      b.repr.symm_apply_apply _,HilbertBasis.repr_self] at he
  have hn : t.erase (x,0) ≠ s := fun h ↦ (Finset.notMem_erase _ _) (h.symm ▸ hx)
  rw [lp.single_apply_ne _ _ _ hn, mul_zero, ite_self] at he
  exact he

theorem annihilator_kills {x : Address} {s : Finset (Address × Fin 1)} (hx : (x,0) ∉ s) :
    star (fermionicCreation Address 1 x 0) (fockHilbertBasis Address 1 s) = 0 := by
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  have he := fermionicCreation_conj_repr_apply Address 1 x 0
    ((fockHilbertBasis Address 1).repr v) s
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_apply_apply,
    ite_eq_right hx] at he
  exact he

theorem occupations_mem (R : Region) (a : Label R) (x : R.1) :
    (x.val,0) ∈ occupations R a ↔ a.1 x = true := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have hxy : y = x := Subtype.ext (congrArg Prod.fst he)
    exact hxy ▸ (Finset.mem_filter.mp hy).2
  · intro h
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,h⟩,rfl⟩

theorem amplify_kills {T : Fock →L[ℂ] Fock} {v : Fock} (h : T v = 0) (i : Configuration) :
    amplify T (lp.single (E := fun _ : Configuration ↦ Fock) 2 i v) = 0 := by
  apply lp.ext
  funext j
  rw [amplify,registerAmplify_apply]
  by_cases he : j = i
  · subst j
    rw [lp.single_apply_self,h]
    rfl
  · rw [lp.single_apply_ne _ _ _ he,map_zero]
    rfl

theorem mode_selects_vector (R : Region) (a : Label R) (x : R.1) :
    modeUnit x.val (a.1 x) (a.1 x) (basisVector R a) = basisVector R a := by
  have hm := occupations_mem R a x
  cases hb : a.1 x with
  | false =>
    have h : (x.val,0) ∉ occupations R a := fun he ↦ by simp [hb] at hm; exact hm he
    have hz : star (create x.val) (basisVector R a) = 0 := by
      rw [create,← map_star]
      exact amplify_kills (annihilator_kills h) _
    change (1 - create x.val * star (create x.val)) (basisVector R a) = _
    rw [sub_apply,one_apply_eq_self,op_mul_apply,hz,
      map_zero,sub_zero]
  | true =>
    have hz : create x.val (basisVector R a) = 0 :=
      amplify_kills (creator_kills (hm.mpr hb)) _
    have hc : create x.val * star (create x.val) =
        1 - star (create x.val) * create x.val :=
      eq_sub_of_add_eq (by simpa using create_star_anticomm x.val x.val)
    change (create x.val * star (create x.val)) (basisVector R a) = _
    rw [hc,sub_apply,one_apply_eq_self,op_mul_apply,
      hz,map_zero,sub_zero]

theorem spin_selects_vector (R : Region) (a : Label R) (x : R.2) :
    spin x.val (a.2 x) (a.2 x) (basisVector R a) = basisVector R a := by
  have he : extendLabel R a x.val = a.2 x := dite_eq_left x.property
  apply lp.ext
  funext y
  rw [spin,Boson.matrixUnit_apply]
  split
  next h =>
    rw [show Function.update y x.val (a.2 x) = y from h ▸ Function.update_eq_self x.val y]
  next h =>
    have hn : y ≠ extendLabel R a := fun h' ↦ h (h' ▸ he)
    exact (lp.single_apply_ne (E := fun _ : Configuration ↦ Fock) 2 (extendLabel R a)
      (fockHilbertBasis Address 1 (occupations R a)) hn).symm

theorem prod_fixes_vector {l : List Op} {v : Hilbert} (h : ∀ T ∈ l, T v = v) :
    l.prod v = v := by
  induction l with
  | nil => rfl
  | cons T l ih =>
    rw [List.prod_cons,op_mul_apply,ih (fun S hS ↦ h S (List.mem_cons_of_mem T hS)),
      h T (List.mem_cons_self ..)]

theorem diagonal_fixes (R : Region) (a : Label R) :
    operatorUnit R a a (basisVector R a) = basisVector R a := by
  rw [← Port.word,Frame.word]
  apply prod_fixes_vector
  intro T hT
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hT
  cases i with
  | inl x => exact mode_selects_vector R a x
  | inr x => exact spin_selects_vector R a x

theorem diagonal_acts (R : Region) (a b : Label R) :
    operatorUnit R a a (basisVector R b) = if a = b then basisVector R b else 0 := by
  by_cases h : a = b
  · subst b
    rw [diagonal_fixes,ite_eq_left rfl]
  · rw [ite_eq_right h]
    calc
      _ = (operatorUnit R a a * operatorUnit R b b) (basisVector R b) := by
        rw [op_mul_apply,diagonal_fixes]
      _ = 0 := by rw [operatorUnit_orth h]; rfl

theorem norm_basisVector (R : Region) (a : Label R) : ‖basisVector R a‖ = 1 := by
  rw [basisVector,lp.norm_single (by norm_num)]
  exact (fockHilbertBasis Address 1).orthonormal.1 _

theorem patchTrace_diagonal (R : Region) (a : Label R) :
    patchTrace R (operatorUnit R a a) = 1 := by
  rw [patchTrace,Finset.sum_eq_single a]
  · rw [diagonal_fixes,inner_self_eq_norm_sq_to_K,norm_basisVector]
    norm_num
  · intro b _ h
    rw [diagonal_acts,ite_eq_right h.symm,inner_zero_right]
  · simp

end Onsiteability
