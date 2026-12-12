import Onsiteability.Locality

/-!
# The finite parity operator implements the full grading

In particular the torus equation at `p` implies the required action on all odd
local operators. This also controls parity under truncation of a conjugating circuit.
-/

namespace Onsiteability

theorem occupied_create (x : Address) : occupied x * create x = create x := by
  have h : star (create x) * create x = 1 - (create x * star (create x)) :=
    eq_sub_of_add_eq' (by simpa using create_star_anticomm x x)
  rw [occupied, mul_assoc, h, mul_sub, mul_one, ← mul_assoc,
    create_sq_zero, zero_mul, sub_zero]

theorem create_occupied (x : Address) : create x * occupied x = 0 := by
  rw [occupied, ← mul_assoc, create_sq_zero, zero_mul]

theorem modeParity_create_self (x : Address) :
    conjugate (modeParity x) (create x) = -create x := by
  have he : (modeParity x).val * create x = -create x * (modeParity x).val := by
    change (1 - occupied x - occupied x) * create x = -create x * (1 - occupied x - occupied x)
    rw [sub_mul, sub_mul, one_mul, occupied_create, sub_self, zero_sub, neg_mul,
      mul_sub, mul_sub, mul_one, create_occupied, sub_zero, sub_zero]
  rw [conjugate_apply, he, mul_assoc, (modeParity x).property.2, mul_one]

theorem modeParity_create {x y : Address} (h : x ≠ y) :
    conjugate (modeParity x) (create y) = create y := by
  have hx : LocalEven ({x}, ∅) (modeParity x) := modeParity_local (by simp)
  have hy : create y ∈ localAlg ({y}, ∅) := create_mem (by simp)
  exact hx.fixes (by simp [Separate, h]) hy

theorem modeParity_spin (x y : Address) (a b : Fin (level y + 1)) :
    conjugate (modeParity x) (spin y a b) = spin y a b := by
  have hx : LocalEven ({x}, ∅) (modeParity x) := modeParity_local (by simp)
  have hy : spin y a b ∈ localAlg (∅, {y}) := spin_mem (by simp) _ _
  exact hx.fixes (by simp [Separate]) hy

theorem parity_product_create (l : List Address) (hl : l.Nodup) (x : Address) :
    conjugate (l.map modeParity).prod (create x) =
      if x ∈ l then -create x else create x := by
  induction l with
  | nil => simp [conjugate]
  | cons y l ih =>
    obtain ⟨hy, hd⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, conjugate,
      Unitary.conjStarAlgAut_mul_apply]
    change conjugate (modeParity y) (conjugate _ (create x)) = _
    rw [ih hd]
    by_cases he : y = x
    · subst y
      simp [hy, modeParity_create_self]
    · by_cases hm : x ∈ l <;> simp [hm, Ne.symm he, modeParity_create he]

theorem parity_product_spin (l : List Address) (x : Address) (a b : Fin (level x + 1)) :
    conjugate (l.map modeParity).prod (spin x a b) = spin x a b := by
  induction l with
  | nil => simp [conjugate]
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, conjugate, Unitary.conjStarAlgAut_mul_apply]
    change conjugate (modeParity y) (conjugate _ (spin x a b)) = _
    rw [ih, modeParity_spin]

/-- Equality on the entire regional algebra, without projecting to even observables. -/
theorem regionParity_conjugate {R : Region} {X : Op} (h : X ∈ localAlg R) :
    conjugate (regionParity R) X = grade X := by
  let E := StarAlgHom.equalizer (conjugate (regionParity R)).toStarAlgHom grade.toStarAlgHom
  have he : localAlg R ≤ E := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, _, a, b, rfl⟩)
    · change conjugate (regionParity R) (create x) = grade (create x)
      rw [regionParity, parity_product_create _ (Finset.nodup_toList _), grade_create,
        ite_eq_left (Finset.mem_toList.mpr hx)]
    · change conjugate (regionParity R) (spin x a b) = grade (spin x a b)
      rw [regionParity, parity_product_spin, grade_spin]
  exact he h

theorem LocalEven.commutes_parity {R : Region} {u : U} (h : LocalEven R u) :
    Commute (regionParity R) u := by
  have he := (regionParity_conjugate h.1).trans h.2
  rw [conjugate_apply] at he
  apply Subtype.ext
  change (regionParity R).val * u.val = u.val * (regionParity R).val
  conv_rhs => lhs; rw [← he]
  rw [mul_assoc _ (star _), (regionParity R).property.1, mul_one]

end Onsiteability
