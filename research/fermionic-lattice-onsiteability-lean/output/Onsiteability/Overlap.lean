import Onsiteability.NormalizedTrace

/-!
# Exact comparison with the normalized finite-ring overlap

Use the normalized trace of the whole ring and normalized full matrix
bases at both windows. The two directions have the same positive scale
factor. This lemma concerns the overlap formula, independently of any
support-algebra classification or index-one circuit theorem.
-/

noncomputable section
namespace Onsiteability

open scoped Classical

/-- Normalization for a ring R and windows A and B. -/
def overlapScale (R A B : Region) : ℝ :=
  (states A : ℝ) * states B / (states R : ℝ)^2

theorem overlapScale_pos (R A B : Region) : 0 < overlapScale R A B :=
  div_pos (mul_pos (by exact_mod_cast states_pos A) (by exact_mod_cast states_pos B))
    (pow_pos (by exact_mod_cast states_pos R) _)

/-- Squared overlap computed with norm-one matrix bases and the unit trace. -/
def normalizedOverlapSq (R A B : Region) (u v : U) : ℝ :=
  ∑ a : Label A, ∑ b : Label A, ∑ c : Label B, ∑ d : Label B,
    ‖normalizedTrace R (star (conjugate u⁻¹ (normalizedEntry A a b)) *
      conjugate v⁻¹ (normalizedEntry B c d))‖ ^ 2

theorem norm_unitScale (A : Region) : ‖unitScale A‖ ^ 2 = states A := by
  rw [unitScale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem scale_term (R A B : Region) (u v : U) (a b : Label A) (c d : Label B) :
    ‖normalizedTrace R (star (conjugate u⁻¹ (normalizedEntry A a b)) *
      conjugate v⁻¹ (normalizedEntry B c d))‖ ^ 2 =
      overlapScale R A B *
        ‖patchTrace R (star (conjugate u⁻¹ (operatorUnit A a b)) *
          conjugate v⁻¹ (operatorUnit B c d))‖ ^ 2 := by
  rw [normalizedEntry,normalizedEntry,map_smul,map_smul,star_smul,
    unitScale_star,smul_mul_assoc,mul_smul_comm,normalizedTrace,patchTrace_smul,
    patchTrace_smul,norm_div,norm_mul,norm_mul,Complex.norm_natCast,div_pow,mul_pow,
    mul_pow,norm_unitScale,norm_unitScale,overlapScale]
  ring

/-- The common factor is d_A d_B / d_R². -/
theorem normalizedOverlap_eq (R A B : Region) (u v : U) :
    normalizedOverlapSq R A B u v = overlapScale R A B * overlapSq R A B u v := by
  simp only [normalizedOverlapSq,overlapSq,scale_term,Finset.mul_sum]

theorem overlapSq_pos (R A B : Region) (u v : U) : 0 < overlapSq R A B u v := by
  let X := fun a ↦ conjugate u⁻¹ (operatorUnit A a a)
  let Y := fun c ↦ conjugate v⁻¹ (operatorUnit B c c)
  have hx : ∑ a, X a = 1 := by unfold X; rw [← map_sum,operatorUnit_total,map_one]
  have hy : ∑ c, Y c = 1 := by unfold Y; rw [← map_sum,operatorUnit_total,map_one]
  have h : ∃ a c, patchTrace R (star (X a) * Y c) ≠ 0 := by
    by_contra! he
    apply states_ne R
    calc
      _ = patchTrace R 1 := (patchTrace_one R).symm
      _ = patchTrace R (star (∑ a, X a) * (∑ c, Y c)) := by rw [hx,hy,star_one,one_mul]
      _ = 0 := by simp only [star_sum,Finset.sum_mul,Finset.mul_sum,
        patchTrace_sum,he,Finset.sum_const_zero]
  obtain ⟨a,c,hac⟩ := h
  unfold overlapSq
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨a,Finset.mem_univ _,?_⟩
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨a,Finset.mem_univ _,?_⟩
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨c,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨c,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hac) _⟩

theorem normalizedOverlap_pos (R A B : Region) (u v : U) :
    0 < normalizedOverlapSq R A B u v := by
  rw [normalizedOverlap_eq]
  exact mul_pos (overlapScale_pos _ _ _) (overlapSq_pos _ _ _ _ _)

/-- Non-logarithmic flow measured with the inverse-conjugation convention. -/
def overlapIndex (R A B : Region) (u : U) : ℝ :=
  Real.sqrt (normalizedOverlapSq R A B u 1 / normalizedOverlapSq R A B 1 u)

theorem overlapIndex_pos (R A B : Region) (u : U) : 0 < overlapIndex R A B u :=
  Real.sqrt_pos.mpr (div_pos (normalizedOverlap_pos _ _ _ _ _) (normalizedOverlap_pos _ _ _ _ _))

/-- Equivalence of the exact statement test and value one of the finite
fermionic overlap ratio with the full normalized bases. -/
theorem indexOneAt_iff (R A B : Region) (u : U) :
    IndexOneAt R A B u ↔ overlapIndex R A B u = 1 := by
  rw [IndexOneAt,overlapIndex,Real.sqrt_eq_one,
    div_eq_one_iff_eq (normalizedOverlap_pos _ _ _ _ _).ne',
    normalizedOverlap_eq,normalizedOverlap_eq,mul_right_inj' (overlapScale_pos _ _ _).ne']

end Onsiteability
