import Onsiteability.CutAlign

/-!
# The sign of block parity

A grading-preserving action that stabilizes the full block sends its
parity to itself or its negative. Once the sign is positive, the block
implementer obtained from the complete matrix table is even.
-/

noncomputable section
namespace Onsiteability.Cut

variable {u v : U} {R S : Region}

def Normalizes (u : U) (R : Region) := image u (localAlg R) = localAlg R

def ParitySign (u : U) (R : Region) :=
  conjugate u (regionParity R).val = (regionParity R).val ∨
    conjugate u (regionParity R).val = -(regionParity R).val

theorem Preserves.mul (h : Preserves u) (k : Preserves v) : Preserves (u*v) := by
  intro X
  rw [conjugate_mul,h,k,conjugate_mul]

namespace Normalizes

theorem one (R : Region) : Normalizes 1 R := image_inner (one_mem _)

theorem mul (h : Normalizes u R) (k : Normalizes v R) : Normalizes (u*v) R := by
  rw [Normalizes,image_mul,show image v (localAlg R) = _ from k]
  exact h

theorem inv (h : Normalizes u R) : Normalizes u⁻¹ R := by
  have e := image_inverse u (localAlg R)
  rw [show image u (localAlg R) = localAlg R from h] at e
  exact e

theorem disjoint (hu : LocalEven S u) (hd : Disjoint S R) : Normalizes u R :=
  image_fixed (fun _ hx ↦ hu.fixes (Prod.disjoint_iff.mp hd) hx)

theorem carries (h : Normalizes u R) : Carries u R R :=
  fun X hx ↦ (show image u (localAlg R) = localAlg R from h).le
    (mem_image.mpr ⟨X,hx,rfl⟩)

def restrict (h : Normalizes u R) : localAlg R ≃⋆ₐ[ℂ] localAlg R where
  toFun x := ⟨conjugate u x.val,h.carries _ x.property⟩
  invFun y := ⟨conjugate u⁻¹ y.val,h.inv.carries _ y.property⟩
  left_inv x := Subtype.ext (show conjugate u⁻¹ (conjugate u x.val) = x.val from by
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one])
  right_inv x := Subtype.ext (show conjugate u (conjugate u⁻¹ x.val) = x.val from by
    rw [← conjugate_mul,mul_inv_cancel,conjugate_one])
  map_mul' x y := Subtype.ext (map_mul (conjugate u) x.val y.val)
  map_add' x y := Subtype.ext (map_add (conjugate u) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (conjugate u) a x.val)
  map_star' x := Subtype.ext (map_star (conjugate u) x.val)

theorem inner_even (h : Normalizes u R)
    (he : conjugate u (regionParity R).val = (regionParity R).val) :
    ∃ t, LocalEven R t ∧ ∀ X ∈ localAlg R, conjugate t X = conjugate u X := by
  obtain ⟨t,ht,ha⟩ := inner h.restrict
  have a : ∀ X ∈ localAlg R, conjugate t X = conjugate u X := fun X hx ↦ ha ⟨X,hx⟩
  exact ⟨t,even_of_fixed ht ((a _ (regionParity_local R).1).trans he),a⟩

theorem sign (h : Normalizes u R) (g : Preserves u) : ParitySign u R := by
  let P := (regionParity R).val
  let Y := conjugate u P
  have hp : P ∈ localAlg R := (regionParity_local R).1
  have my : Y ∈ localAlg R := h.carries _ hp
  have hy : IsEven Y := by
    rw [IsEven,show Y = conjugate u P from rfl,g,show grade P = P from (regionParity_local R).2]
  have c : Commute P Y := parity_comm my hy
  have commute (X : Op) (hx : X ∈ localAlg R) : Commute (P*Y) X := by
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp ((show image u (localAlg R) = localAlg R from h).ge hx)
    have pass : Y * conjugate u Z = grade (conjugate u Z) * Y := by
      rw [show Y = conjugate u (regionParity R).val from rfl,← map_mul,parity_pass hz,map_mul,g]
    rw [Commute,SemiconjBy,mul_assoc,pass,← mul_assoc]
    exact congrArg (· * Y) (pass_parity (h.carries _ hz)).symm |>.trans (mul_assoc _ _ _)
  obtain ⟨z,hz⟩ := local_center (mul_mem hp my) commute
  have a : P * P = 1 := parity_sq R
  have b : Y * Y = 1 := by unfold Y; rw [← map_mul,a,map_one]
  have e : (P*Y) * (P*Y) = 1 := by rw [mul_assoc,← mul_assoc Y,c.symm.eq,mul_assoc P Y,b,mul_one,a]
  rw [hz,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at e
  have t := congrArg (normalizedTrace R) e
  rw [normalizedTrace_smul,normalizedTrace_one,mul_one,← pow_two] at t
  have s := congrArg (P * ·) hz
  rw [← mul_assoc,a,one_mul,mul_smul_comm,mul_one] at s
  rcases sq_eq_one_iff.mp t with t | t
  · rw [t,one_smul] at s
    exact Or.inl s
  · rw [t,neg_one_smul] at s
    exact Or.inr s

end Normalizes
end Onsiteability.Cut
