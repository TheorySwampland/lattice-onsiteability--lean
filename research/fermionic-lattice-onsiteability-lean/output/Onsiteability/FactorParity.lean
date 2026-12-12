import Onsiteability.InnerOrder

/-! # Parity as an internal symmetry of a full matrix factor -/

noncomputable section
namespace Onsiteability.Cut

variable {R V : Region} {C : Algebra}

def transferred (c : C ≤ localAlg R) (hc : Graded C) (f : localAlg V ≃⋆ₐ[ℂ] C) :=
  (f.trans (grading c hc)).trans f.symm

theorem transferred_square (c : C ≤ localAlg R) (hc : Graded C) (f : localAlg V ≃⋆ₐ[ℂ] C) :
    Function.Involutive (transferred c hc f) := by
  intro x
  change f.symm (grading c hc (f (f.symm (grading c hc (f x))))) = x
  rw [f.apply_symm_apply,grading_involutive c hc,f.symm_apply_apply]

theorem inner_element (c : C ≤ localAlg R) (hc : Graded C) (f : localAlg V ≃⋆ₐ[ℂ] C) :
    ∃ y : C, star y = y ∧ y*y = 1 ∧ ∀ x : C, y*x*y = grading c hc x := by
  obtain ⟨u,hu,hu₂,h⟩ := inner_involution _ (transferred_square c hc f)
  let t : localAlg V := ⟨u.val,hu⟩
  have e : star u.val = u.val := congrArg Subtype.val
    (show u⁻¹ = u from inv_eq_of_mul_eq_one_right hu₂)
  have et : star t = t := Subtype.ext e
  have sq : t*t = 1 := Subtype.ext (congrArg (fun w : U ↦ w.val) hu₂)
  have eq (x : localAlg V) : t*x*t = transferred c hc f x := by
    apply Subtype.ext
    have ht := h x
    rw [conjugate_apply,e] at ht
    exact ht
  refine ⟨f t,by rw [← map_star,et],by rw [← map_mul,sq,map_one],fun x ↦ ?_⟩
  have ht := congrArg f (eq (f.symm x))
  rw [map_mul,map_mul,f.apply_symm_apply] at ht
  rw [ht]
  change f (f.symm (grading c hc (f (f.symm x)))) = _
  rw [f.apply_symm_apply,f.apply_symm_apply]

theorem factor_parity (c : C ≤ localAlg R) (hc : Graded C) (f : localAlg V ≃⋆ₐ[ℂ] C) :
    ∃ p : U, p.val ∈ C ∧ IsEven p.val ∧ p*p = 1 ∧
      ∀ X ∈ C, p.val * X = grade X * p.val := by
  obtain ⟨y,hy,hy₂,h⟩ := inner_element c hc f
  have e : star y.val = y.val := congrArg Subtype.val hy
  have sq : y.val * y.val = 1 := congrArg Subtype.val hy₂
  have hu : y.val ∈ unitary Op := by rw [Unitary.mem_iff,e,sq]; exact ⟨rfl,rfl⟩
  let p : U := ⟨y.val,hu⟩
  refine ⟨p,y.property,?_,Subtype.ext sq,fun X hx ↦ ?_⟩
  · have ht := h y
    rw [hy₂,one_mul] at ht
    exact congrArg Subtype.val ht.symm
  · have ht : y.val * X * y.val = grade X := congrArg Subtype.val (h ⟨X,hx⟩)
    change y.val * X = grade X * y.val
    rw [← ht,mul_assoc (y.val * X),sq,mul_one]

end Onsiteability.Cut
