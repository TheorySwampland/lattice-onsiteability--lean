import Onsiteability.Net
import Mathlib.Tactic.Abel

/-!
# Finite parity and the full grading

A mode contributes the involution 1 − 2a†a. Its ordered product on a finite
set is the actual parity unitary in the periodic and ancillary equalities of Atlas 96.
-/

noncomputable section
namespace Onsiteability

open CStarAlgebra

theorem conjugate_apply (u : U) (X : Op) :
    conjugate u X = u.val * X * star u.val := rfl

@[simp] theorem grade_create (x : Address) : grade (create x) = -create x := by
  let v := fermionicGaugeUnitary Address 1 Real.pi
  let u : unitary (Fock →L[ℂ] Fock) := Unitary.linearIsometryEquiv.symm v
  have h : u.val * fermionicCreation Address 1 x 0 * star u.val =
      -fermionicCreation Address 1 x 0 := by
    change Unitary.conjStarAlgAut ℂ _ u (fermionicCreation Address 1 x 0) = _
    rw [Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv,
      fermionicGaugeUnitary_conj_creation, mul_comm Complex.I, Complex.exp_pi_mul_I, neg_one_smul]
  change amplify u.val * amplify (fermionicCreation Address 1 x 0) * star (amplify u.val) = _
  rw [← map_star, ← map_mul, ← map_mul, h, map_neg]
  rfl

@[simp] theorem grade_spin (x : Address) (a b : Fin (level x + 1)) :
    grade (spin x a b) = spin x a b := by
  have h : Commute (spin x a b) globalParity.val := spin_amplify _ _ _ _
  rw [grade, conjugate_apply, h.symm.eq, mul_assoc, globalParity.property.2, mul_one]

/-- Number projector at a single complex mode. -/
def occupied (x : Address) : Op := create x * star (create x)

theorem create_sq_zero (x : Address) : create x * create x = 0 := by
  have h : (2 : ℂ) • (create x * create x) = 0 := by
    rw [two_smul, create_anticomm]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem occupied_idempotent (x : Address) : occupied x * occupied x = occupied x := by
  have h : star (create x) * create x = 1 - (create x * star (create x)) :=
    eq_sub_of_add_eq' (by simpa using create_star_anticomm x x)
  rw [occupied, mul_assoc, ← mul_assoc (star (create x)), h, ← mul_assoc,
    mul_sub, mul_one, ← mul_assoc, create_sq_zero, zero_mul, sub_zero]

private theorem reflection_unitary {R : Type} [Ring R] [StarRing R] {n : R}
    (hs : star n = n) (hi : n * n = n) : 1 - n - n ∈ unitary R := by
  have h : (1 - n - n) * (1 - n - n) = 1 := by
    simp only [mul_sub, mul_one, sub_mul, one_mul, hi]
    abel
  exact ⟨by rw [star_sub, star_sub, star_one, hs, h],
    by rw [star_sub, star_sub, star_one, hs, h]⟩

private theorem occupied_star (x : Address) : star (occupied x) = occupied x := by
  rw [occupied, star_mul (create x) (star (create x)), star_star]

/-- The sign on occupied basis vectors for one mode. -/
def modeParity (x : Address) : U :=
  ⟨1 - occupied x - occupied x, reflection_unitary (occupied_star x) (occupied_idempotent x)⟩

/-- Finite regional parity. The empty product on boson-only regions is one. -/
def regionParity (R : Region) : U := (R.1.toList.map modeParity).prod

theorem parity_bosonic {R : Region} (h : R.1 = ∅) : regionParity R = 1 := by
  simp [regionParity, h]

theorem modeParity_local {R : Region} {x : Address} (h : x ∈ R.1) :
    LocalEven R (modeParity x) := by
  have hx := create_mem h
  have hn : occupied x ∈ localAlg R := mul_mem hx (star_mem hx)
  refine ⟨sub_mem (sub_mem (one_mem _) hn) hn, ?_⟩
  change grade (1 - occupied x - occupied x) = 1 - occupied x - occupied x
  simp only [occupied, map_sub, map_one, map_mul, map_star grade (create x), grade_create, star_neg, neg_mul_neg]

theorem regionParity_local (R : Region) : LocalEven R (regionParity R) := by
  suffices ∀ l : List Address, (∀ x ∈ l, x ∈ R.1) → LocalEven R (l.map modeParity).prod from
    this R.1.toList (fun _ ↦ Finset.mem_toList.mp)
  intro l
  induction l with
  | nil => exact fun _ ↦ LocalEven.one _
  | cons x l ih =>
    intro h
    exact (modeParity_local (h x (List.mem_cons_self ..))).mul
      (ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)))

end Onsiteability
