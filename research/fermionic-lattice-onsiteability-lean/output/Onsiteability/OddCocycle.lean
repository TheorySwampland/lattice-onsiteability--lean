import Onsiteability.OddPhase

/-!
# Closedness and exponent two of the comparison correction

These statements hold on the cochain level. No classification of group
cohomology classes, normalization, or choice of logarithm is used.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

theorem cross_left (i j k : Bit) :
    crossingSign (i*j) k = crossingSign i k * crossingSign j k := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
    simp [crossing_sq]

theorem cross_right (i j k : Bit) :
    crossingSign i (j*k) = crossingSign i j * crossingSign i k := by
  rcases bit_cases j with rfl | rfl <;> rcases bit_cases k with rfl | rfl <;>
    simp [crossing_sq]

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {φ χ : B → B → Bit}

theorem closed_mul (hφ : Closed φ) (hχ : Closed χ) : Closed (fun g h ↦ φ g h * χ g h) := by
  intro g h k
  rw [interchange (Commute.all _ _),hφ,hχ,interchange (Commute.all _ _)]

def cup (φ χ : B → B → Bit) (g h k l : B) : Phase := crossingSign (φ g h) (χ k l)

theorem cup_closed (hφ : Closed φ) (hχ : Closed χ) (g h k l m : B) :
    d4 (cup φ χ) g h k l m = 1 := by
  unfold d4 cup
  apply mul_inv_eq_one.mpr
  rw [← cross_left,← hφ,cross_left,
    mul_comm (crossingSign (φ g h) (χ l m)),mul_assoc,← cross_right,← hχ,cross_right,
    mul_comm (crossingSign (φ g h) (χ k l)),← mul_assoc]

variable (s : Section e)

theorem correction_closed (he : Central e) (hχ : Closed χ) (g h k l m : B) :
    d4 (correction s χ) g h k l m = 1 := by
  have h := cup_closed (closed_mul hχ (omega_cocycle s he)) hχ g h k l m
  simpa only [d4,correction,cup,cross_left] using h

theorem correction_two (χ : B → B → Bit) (g h k l : B) :
    correction s χ g h k l * correction s χ g h k l = 1 := by
  rw [correction,← cross_left,crossing_sq]

end Onsiteability.OddEndpoint
