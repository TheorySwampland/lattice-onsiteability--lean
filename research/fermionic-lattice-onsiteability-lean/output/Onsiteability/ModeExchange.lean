import Onsiteability.ModeTurns

/-!
# Exact exchange of two complex fermions

Two signed real rotations move both axes together. Parity at the
negative output corrects the sign on just that mode. Equality on
the creation operators retains the signs of ordered gate formulas.
-/

noncomputable section
namespace Onsiteability.Majorana
variable {x y : Address} {p u : U}

theorem turn_pair (h : x ≠ y) :
    ∃ p, LocalEven (port x ⊔ port y) p ∧ ∀ z, z = x ∨ z = y →
      conjugate p (first z) = second z ∧ conjugate p (second z) = -first z := by
  have d : Separate (port x) (port y) := by simp [port,Separate,h]
  have a := turn_local x
  have b := turn_local y
  refine ⟨turn x * turn y,(a.mono le_sup_left).mul (b.mono le_sup_right),fun z hz ↦ ?_⟩
  rcases hz with rfl|rfl
  · have e := Prod.disjoint_iff.mp (Prod.disjoint_iff.mpr d).symm
    rw [conjugate_mul,conjugate_mul,b.fixes e (first_mem _),b.fixes e (second_mem _)]
    exact ⟨turn_first _,turn_second _⟩
  rw [(a.commute b d).eq,conjugate_mul,conjugate_mul,a.fixes d (first_mem _),a.fixes d (second_mem _)]
  exact ⟨turn_first _,turn_second _⟩

theorem transfer_both (a : conjugate p (first x) = second x)
    (b : conjugate p (second x) = -first x) (c : conjugate p (first y) = second y)
    (d : conjugate u (first x) = first y) (e : ∀ z, conjugate u (second z) = second z) :
    conjugate (u * act p u) (create x) = create y := by
  have i : conjugate p⁻¹ (first x) = -second x :=
    neg_eq_iff_eq_neg.mp (by rw [← map_neg,← b,← conjugate_mul,inv_mul_cancel,conjugate_one])
  have j : conjugate p⁻¹ (second x) = first x := by
    rw [← a,← conjugate_mul,inv_mul_cancel,conjugate_one]
  apply (smul_right_injective (Op) (by norm_num : (2:ℂ) ≠ 0))
  dsimp only
  rw [← map_smul,← generate,← generate]
  simp only [act,conjugate_mul,map_add,map_smul,i,j,e,map_neg,b,neg_neg,d,c]

theorem exchange (h : x ≠ y) : ∃ w, LocalEven (port x ⊔ port y) w ∧
    conjugate w (create x) = create y ∧ conjugate w (create y) = create x := by
  obtain ⟨p,hp,f⟩ := turn_pair h
  have a := f x (Or.inl rfl)
  have b := f y (Or.inr rfl)
  let u := rotation h
  let w := u * act p u
  have l : LocalEven (port x ⊔ port y) w :=
    (rotation_local h).mul ((hp.mul (rotation_local h)).mul hp.inv)
  have right : conjugate w (create y) = create x :=
    transfer_both b.1 b.2 a.1 (rotate_right h) (rotate_second h)
  have left : conjugate w (create x) = -(create y) := by
    have i : conjugate p⁻¹ (first x) = -second x :=
      neg_eq_iff_eq_neg.mp (by rw [← map_neg,← a.2,← conjugate_mul,inv_mul_cancel,conjugate_one])
    have j : conjugate p⁻¹ (second x) = first x := by
      rw [← a.1,← conjugate_mul,inv_mul_cancel,conjugate_one]
    apply (smul_right_injective (Op) (by norm_num : (2:ℂ) ≠ 0))
    dsimp only
    rw [smul_neg,← map_smul,← generate,← generate]
    simp only [w,u,act,conjugate_mul,map_add,map_smul,i,j,rotate_second,map_neg,a.2,
      neg_neg,rotate_left,b.1,smul_neg,neg_add]
  have t := regionParity_local (port y)
  refine ⟨regionParity (port y) * w,(t.mono le_sup_right).mul l,?_,?_⟩
  · rw [conjugate_mul,left,map_neg,regionParity_conjugate (create_mem (by simp [port])),
      grade_create,neg_neg]
  rw [conjugate_mul,right]
  exact t.fixes (S := port x) (by simp [port,Separate,h.symm]) (create_mem (by simp [port]))

end Onsiteability.Majorana
