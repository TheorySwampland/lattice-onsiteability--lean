import Onsiteability.CutSegment

/-!
# The squared flow ratio and its constancy along a finite segment

Use exact positive rationals for the square of the index in equation (2).
Its comparison with the trace overlap formula is a separate assertion.
-/

noncomputable section
namespace Onsiteability.Cut

/-- Squared dimension ratio, with V the left half of the output band. -/
def ratio (u : U) (L I O V : Region) : ℚ :=
  (Module.finrank ℂ (edge u L I O) : ℚ) / (states V : ℚ)^2

variable {u : U} {K M L A I O P R B J Q T V W Y : Region}

theorem ratio_pos (u : U) (L I O V : Region) : 0 < ratio u L I O V := by
  have ha : 0 < Module.finrank ℂ (edge u L I O) := positive (edge_le ..)
  have hv := states_pos V
  unfold ratio
  positivity

theorem Band.reverse_ratio (h : Band u L R I O P) (i : I = V ⊔ W) (vw : Disjoint V W) :
    ratio u L I O V * ratio u R I P W = 1 := by
  have e : states I = states V * states W := by rw [i,states_sup vw]
  have s : (states V : ℚ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  have t : (states W : ℚ) ≠ 0 := by exact_mod_cast (states_pos W).ne'
  rw [ratio,ratio,div_mul_div_comm,← Nat.cast_mul,h.dimension,e,Nat.cast_pow,Nat.cast_mul,
    mul_pow,div_self (mul_ne_zero (pow_ne_zero 2 s) (pow_ne_zero 2 t))]

namespace Segment
variable (h : Segment u K M L A I O P R B J Q T)
include h

theorem inward (w : W ≤ I) (y : Y ≤ J) (k : K = W ⊔ Y ⊔ M) :
    Module.finrank ℂ (edge u A I P) * Module.finrank ℂ (edge u B J T) =
      states W ^ 2 * states Y ^ 2 := by
  have a := h.endpoints.mono w y
  have b := h.middle.mono_left (sup_le_sup w y)
  have e := h.dimensions
  rw [k,states_sup b,states_sup a,mul_pow,mul_pow] at e
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (states_pos M) 2) e.symm

/-- The second band is oriented exterior-first. Its left factor in the
geometric order is therefore the one extracted from B. -/
theorem ratio_eq (i : I = V ⊔ W) (vw : Disjoint V W)
    (y : Y ≤ J) (k : K = W ⊔ Y ⊔ M) :
    ratio u L I O V = ratio u B J T Y := by
  have w : W ≤ I := le_sup_right.trans i.ge
  have a := h.first.dimension
  have s : states I = states V * states W := by rw [i,states_sup vw]
  rw [s,mul_pow] at a
  have b := h.inward w y k
  have e : Module.finrank ℂ (edge u L I O) * states Y ^ 2 =
      Module.finrank ℂ (edge u B J T) * states V ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (positive (edge_le u A I P))
    rw [← mul_assoc,Nat.mul_comm (Module.finrank ℂ (edge u A I P)),a,
      ← mul_assoc (Module.finrank ℂ (edge u A I P)),b]
    rw [mul_assoc,mul_comm (states V ^ 2)]
  have h₁ : (states V : ℚ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  have h₂ : (states Y : ℚ) ≠ 0 := by exact_mod_cast (states_pos Y).ne'
  apply (div_eq_div_iff (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂)).mpr
  exact_mod_cast e

end Segment
end Onsiteability.Cut
