import Onsiteability.ThreeLayers

/-!
# Reversing the overlap test at the same windows

Conjugate each summand by the same u before taking the normalized
trace. This lets the normal form use the direct action on input blocks
although the statement tests the inverse action.
-/

noncomputable section
namespace Onsiteability.Cut

variable {S K J : Region} {u : U}

theorem reverse_overlap (hu : u.val ∈ localAlg S) (hk : K ≤ S) (hj : J ≤ S) :
    normalizedOverlapSq S K J u 1 = normalizedOverlapSq S K J 1 u⁻¹ := by
  have e {X Y : Op} (hx : X ∈ localAlg K) (hy : Y ∈ localAlg J) :
      normalizedTrace S (star (conjugate u⁻¹ X) * Y) =
        normalizedTrace S (star X * conjugate u Y) := by
    have hi : (u⁻¹).val ∈ localAlg S := star_mem hu
    rw [← trace_inside hu (mul_mem (star_mem (acts_inside hi hk _ hx)) (localAlg_mono hj hy)),
      map_mul,map_star,← conjugate_mul,mul_inv_cancel,conjugate_one]
  simp only [normalizedOverlapSq,inv_one,inv_inv,conjugate_one,
    e (normalizedEntry_mem K _ _) (normalizedEntry_mem J _ _)]

theorem reverse_test (hu : u.val ∈ localAlg S) (hk : K ≤ S) (hj : J ≤ S) :
    IndexOneAt S K J u ↔ IndexOneAt S K J u⁻¹ := by
  have e := reverse_overlap (u := u⁻¹) (star_mem hu) hk hj
  rw [inv_inv] at e
  have base (v : U) : IndexOneAt S K J v ↔
      normalizedOverlapSq S K J v 1 = normalizedOverlapSq S K J 1 v := by
    rw [indexOneAt_iff,overlapIndex,Real.sqrt_eq_one,
      div_eq_one_iff_eq (normalizedOverlap_pos _ _ _ _ _).ne']
  rw [base,base,reverse_overlap hu hk hj,e,eq_comm]

theorem direct_gate {I V W L R O P A B : Region} (hu : u.val ∈ localAlg S)
    (h : Window u S K J I W L R O P) (k : Window u S J K I V R L P O)
    (i : I = V ⊔ W) (d : Disjoint V W) (one : IndexOneAt S K J u)
    (ia : Disjoint I A) (ib : Disjoint (I ⊔ A) B) (a : A.1.Nonempty) (b : B.1.Nonempty) :
    ∃ z : U, LocalEven (I ⊔ A ⊔ B) z ∧
      image z (edge u L I O ⊔ localAlg A) = localAlg (V ⊔ A) ∧
      image z (edge u R I P ⊔ localAlg B) = localAlg (W ⊔ B) := by
  have o := (reverse_test hu h.1 k.1).mp one
  have h' : Window (u⁻¹)⁻¹ S K J I W L R O P := by rw [inv_inv]; exact h
  have k' : Window (u⁻¹)⁻¹ S J K I V R L P O := by rw [inv_inv]; exact k
  simpa only [inv_inv] using index_one_gate (u := u⁻¹) (star_mem hu) h' k' i d o ia ib a b

end Onsiteability.Cut
