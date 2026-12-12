import Onsiteability.RegularReadout

/-!
# From a single regular column to a whole tensor of labels

Multiplying by the same physical representation on many cells must
move one joint sector to one joint sector. Only the local column equations
are used to extract the moved input and the sign on each individual mode.
-/

noncomputable section
namespace Onsiteability.Pack
open Density.Texture SignWord

theorem push_label {P Q X : Op} {V : U} (hp : P*X = X)
    (hq : conjugate V P = Q) : Q * (V.val * X) = V.val * X := by
  rw [← hq,conjugate_apply,← mul_assoc _ V.val,mul_assoc _ (star V.val),V.property.1,
    mul_one,mul_assoc,hp]

theorem push_mode {P Q : Op} {V c : U} {t : F₂} (hc : Commute c.val P)
    (hp : Q * P = P)
    (ht : conjugate V⁻¹ c.val * Q = scalar (sign t) * (c.val * Q)) :
    Rotates P V c t := by
  have he := congrArg (fun Z ↦ V.val * (Z * P)) ht
  change V.val * (conjugate V⁻¹ c.val * Q * P) = V.val * (scalar (sign t) * (c.val * Q) * P) at he
  rw [mul_assoc _ Q P,hp,mul_assoc (scalar _) _ P,mul_assoc c.val Q P,hp] at he
  have ha : conjugate V⁻¹ c.val = star V.val * c.val * V.val := by
    rw [conjugate_apply]
    change star V.val * c.val * star (star V.val) = _
    rw [star_star]
  rw [ha,← mul_assoc V.val _ P,← mul_assoc V.val _ V.val,← mul_assoc V.val _ c.val,
    V.property.2,one_mul,← mul_assoc V.val (scalar _),(scalar_comm _ _).symm.eq,mul_assoc (scalar _)] at he
  refine ⟨hc,?_⟩
  change V.val * c.val * P = scalar (sign t) * (c.val * V.val) * P
  have hs : scalar (sign t) * scalar (sign t) = 1 := congrArg Subtype.val (sg_sq t)
  rw [mul_assoc (scalar _),he,← mul_assoc,hs,one_mul,mul_assoc]

def labelNet (d : ℕ) (i : Site) : Region := (∅,{label d i})

theorem label_geometry (d : ℕ) : Geometric (labelNet d) :=
  fun i ↦ by simp [labelNet,Located,label]

theorem no_label_modes (d : ℕ) (S : Finset Site) : (S.sup (labelNet d)).1 = ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S _ ih =>
    rw [Finset.sup_insert]
    change (∅ : Finset Address) ∪ (S.sup (labelNet d)).1 = _
    rw [ih,Finset.empty_union]

theorem label_le {N : ℕ} (b : Blocking N) (m d : ℕ) (i : Site) :
    labelNet d i ≤ extra b m d i := ⟨Finset.empty_subset _,le_rfl⟩

variable {J : Type} [Fintype J] {A : Finset Site} {d : ℕ}
  (p : Resolution (A.sup (labelNet d)) J)

theorem label_comm (j : J) (a : Address) : Commute (majorana a).val (p.P j) := by
  have hd : Separate (A.sup (labelNet d)) ({a},∅) := by simp [Separate,no_label_modes]
  exact (commute_external hd (p.mem j) (p.even j) (majorana_mem (x := a) (by simp))).symm

variable {B : Type} [Fintype B] (s : ∀ i, Resolution (labelNet d i) B)
  (read : J → Site → B)
  (hr : ∀ j i, i ∈ A → (s i).P (read j i) * p.P j = p.P j)

include hr in
theorem label_test (j k : J) {i : Site} (hi : i ∈ A) (h : read j i ≠ read k i) :
    ∃ Z ∈ localAlg (labelNet d i), IsEven Z ∧ p.P j * Z = p.P j ∧ Z * p.P k = 0 := by
  refine ⟨(s i).P (read j i),(s i).mem _,(s i).even _,?_,?_⟩
  · have he := congrArg star (hr j i hi)
    rw [star_mul,p.adj,(s i).adj] at he
    exact he
  · conv_lhs =>
      rhs
      rw [← hr k i hi]
    rw [← mul_assoc,(s i).orthogonal _ _ h,zero_mul]

end Onsiteability.Pack
