import Onsiteability.SpinTwist

/-!
# Parity exponents for a pair of Majoranas

A single Majorana squares to +1. A bilinear on two different modes squares
to -1. We keep the scalar lost on adding two binary exponents.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

variable {A : Type} [Group A] {a b : A}

theorem power_pair (a b : A) (i : Bit) :
    parityPower (a*b) i = parityPower a i * parityPower b i := by
  rcases bit_cases i with rfl | rfl <;> simp

theorem power_act (a b : A) (i : Bit) :
    act a (parityPower b i) = parityPower (act a b) i := by
  rcases bit_cases i with rfl | rfl <;> simp

theorem power_comm (h : Commute a b) (i j : Bit) :
    Commute (parityPower a i) (parityPower b j) := by
  rcases bit_cases i with rfl | rfl
  · rw [parityPower_one]
    exact Commute.one_left _
  · rcases bit_cases j with rfl | rfl
    · rw [parityPower_one]
      exact Commute.one_right _
    · simpa using h

theorem power_fix (h : Commute a b) (i j : Bit) :
    act (parityPower a i) (parityPower b j) = parityPower b j := by
  rw [act,(power_comm h i j).eq,mul_inv_cancel_right]

theorem power_add (h : a*a = 1) (i j : Bit) :
    parityPower a i * parityPower a j = parityPower a (i*j) := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;> simp [h]

theorem power_square (h : a*a = 1) (i : Bit) :
    parityPower a i * parityPower a i = 1 := by
  rcases bit_cases i with rfl | rfl <;> simp [h]

theorem power_local {R : Region} {u : U} (h : LocalEven R u) (i : Bit) :
    LocalEven R (parityPower u i) := by
  rcases bit_cases i with rfl | rfl
  · rw [parityPower_one]
    exact LocalEven.one _
  · simpa using h

@[simp] theorem crossing_one_left (i : Bit) : crossingSign 1 i = 1 := by
  simp [crossingSign,Ne.symm odd_ne_one]

@[simp] theorem crossing_one_right (i : Bit) : crossingSign i 1 = 1 := by
  simp [crossingSign,Ne.symm odd_ne_one]

@[simp] theorem crossing_odd : crossingSign odd odd = -1 := by simp [crossingSign]

theorem crossing_sq (i j : Bit) : crossingSign i j * crossingSign i j = 1 := by
  unfold crossingSign
  split <;> simp

theorem power_sign (i j : Bit) :
    parityPower (phase (bitSign i)) j = phase (crossingSign i j) := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;> simp

theorem pair_square {x y : Address} (h : x ≠ y) :
    pairGate x y * pairGate x y = -1 := by
  rw [pairGate,mul_assoc,← mul_assoc (majorana y),majorana_anticomm h.symm,neg_mul,
    mul_assoc (majorana x),majorana_self,mul_one,mul_neg,majorana_self]

theorem power_negative {u : U} (h : u*u = -1) (i j : Bit) :
    parityPower u i * parityPower u j = phase (crossingSign i j) * parityPower u (i*j) := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
    simp [h,phase_negative]

theorem power_anticomm {u v : U} (h : u*v = -(v*u)) (i j : Bit) :
    act (parityPower u i) (parityPower v j) =
      phase (crossingSign i j) * parityPower v j := by
  rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
    simp [phase_negative]
  rw [act,h,neg_mul,mul_inv_cancel_right]

/-- Closure in binary notation. Normalization is unnecessary. -/
def Closed {B : Type} [Group B] (χ : B → B → Bit) : Prop :=
  ∀ g h k, χ g h * χ (g*h) k = χ h k * χ g (h*k)

/-- One interval, with either of the two half intervals obtained by changing a mode. -/
def cord {B : Type} (χ : B → B → Bit) (x y : Address) (g h : B) : U :=
  parityPower (pairGate x y) (χ g h)

theorem split {B : Type} (χ : B → B → Bit) (x m y : Address) (g h : B) :
    cord χ x y g h = cord χ x m g h * cord χ m y g h := by
  rw [cord,cord,cord,← power_pair,pair_split]

end Onsiteability.OddEndpoint
