import Onsiteability.LocalBasis

/-!
# Normalized traces and normalized entries

The trace on a larger region restricts to the same normalized trace on
a smaller region, including arbitrary spin dimensions and unused modes.
This also computes the exact weight of every elementary projection.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {A R : Region}

theorem states_ne (A : Region) : (states A : ℂ) ≠ 0 := by
  exact_mod_cast (states_pos A).ne'

theorem trace_diagonal_weight (h : A ≤ R) (a : Label A) :
    (states A : ℂ) * patchTrace R (operatorUnit A a a) = states R := by
  have he (b : Label A) :
      patchTrace R (operatorUnit A a a) = patchTrace R (operatorUnit A b b) := by
    have hm := localAlg_mono h (operatorUnit_mem A a b)
    rw [← operatorUnit_target A a b,patchTrace_mul_comm hm (star_mem hm),operatorUnit_source]
  calc
    _ = ∑ _b : Label A, patchTrace R (operatorUnit A a a) := by
      simp [states,nsmul_eq_mul]
    _ = ∑ b : Label A, patchTrace R (operatorUnit A b b) :=
      Finset.sum_congr rfl fun b _ ↦ he b
    _ = _ := by rw [← patchTrace_sum,operatorUnit_total,patchTrace_one]; rfl

theorem trace_off_diagonal (h : A ≤ R) {a b : Label A} (hne : a ≠ b) :
    patchTrace R (operatorUnit A a b) = 0 := by
  have hm := localAlg_mono h (operatorUnit_mem A a b)
  have hp := localAlg_mono h (operatorUnit_mem A a a)
  have hz : operatorUnit A a b * operatorUnit A a a = 0 := by
    rw [← operatorUnit_col A a b,mul_assoc,operatorUnit_orth (Ne.symm hne),mul_zero]
  rw [← operatorUnit_row A a b,patchTrace_mul_comm hp hm,hz,patchTrace_zero]

theorem trace_scaled_entry (h : A ≤ R) (a b : Label A) :
    (states A : ℂ) * patchTrace R (operatorUnit A a b) =
      states R * patchTrace A (operatorUnit A a b) := by
  by_cases he : a = b
  · subst b
    rw [trace_diagonal_weight h,patchTrace_diagonal,mul_one]
  · rw [trace_off_diagonal h he,trace_off_diagonal le_rfl he,mul_zero,mul_zero]

theorem trace_scaled (h : A ≤ R) {X : Op} (hx : X ∈ localAlg A) :
    (states A : ℂ) * patchTrace R X = states R * patchTrace A X := by
  obtain ⟨z,hz⟩ := operatorUnit_span A hx
  rw [hz]
  simp only [patchTrace_sum,patchTrace_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm _ (z i j),trace_scaled_entry h, mul_left_comm (z i j)]

def normalizedTrace (R : Region) (X : Op) : ℂ := patchTrace R X / (states R : ℂ)

@[simp] theorem normalizedTrace_one (R : Region) : normalizedTrace R 1 = 1 := by
  rw [normalizedTrace,patchTrace_one]
  exact div_self (states_ne R)

/-- Consistency of the normalized traces under the actual register inclusions. -/
theorem normalizedTrace_restrict (h : A ≤ R) {X : Op} (hx : X ∈ localAlg A) :
    normalizedTrace R X = normalizedTrace A X := by
  rw [normalizedTrace,normalizedTrace,div_eq_div_iff (states_ne R) (states_ne A),
    mul_comm _ (states A : ℂ), mul_comm _ (states R : ℂ)]
  exact trace_scaled h hx

/-- Conversion from matrix units to norm-one vectors for the normalized trace. -/
def unitScale (R : Region) : ℂ := (Real.sqrt (states R) : ℝ)

@[simp] theorem unitScale_star (R : Region) : star (unitScale R) = unitScale R := by
  simp [unitScale]

theorem unitScale_sq (R : Region) : unitScale R * unitScale R = states R := by
  rw [unitScale,← Complex.ofReal_mul,← pow_two, Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

def normalizedEntry (R : Region) (a b : Label R) : Op := unitScale R • operatorUnit R a b

theorem normalizedEntry_mem (R : Region) (a b : Label R) :
    normalizedEntry R a b ∈ localAlg R :=
  (localAlg R).smul_mem (operatorUnit_mem R a b) _

theorem normalizedEntry_hs (h : A ≤ R) (a b c d : Label A) :
    normalizedTrace R (star (normalizedEntry A a b) * normalizedEntry A c d) =
      if a = c ∧ b = d then 1 else 0 := by
  rw [normalizedTrace_restrict h (mul_mem (star_mem (normalizedEntry_mem _ _ _))
    (normalizedEntry_mem _ _ _)),normalizedTrace,normalizedEntry,normalizedEntry,
    star_smul,unitScale_star,smul_mul_assoc,mul_smul_comm,smul_smul,unitScale_sq,
    patchTrace_smul,operatorUnit_hs,mul_div_cancel_left₀ _ (states_ne A)]

end Onsiteability
