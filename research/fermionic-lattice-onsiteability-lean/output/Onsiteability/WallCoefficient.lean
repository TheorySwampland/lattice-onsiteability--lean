import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

/-!
# The C₄ pullback coefficient test from input/patch/wall.md

This verifies only the obstruction in the positive rational coefficient group
and the candidate cancellation after adjoining a square-root channel. It does
not assume or prove that a particular lattice model realizes the coefficient.
-/

namespace Onsiteability.Wall

/-- Pullback of the two-valued function along C₄ → C₂. -/
def off (a : ZMod 4) : Prop := a.val % 2 = 1
instance (a : ZMod 4) : Decidable (off a) := inferInstanceAs (Decidable (a.val % 2 = 1))

/-- The cochain equation for a lifted boundary index on the four labels. -/
def Corrects {K : Type} [Semiring K] (r : ZMod 4 → K) : Prop :=
  ∀ a b, (if off a ∧ off b then 2 else 1) * r a * r b = r (a+b)

theorem rational_impossible : ¬ ∃ r : ZMod 4 → ℚ, (∀ a, 0 < r a) ∧ Corrects r := by
  rintro ⟨r,hp,hr⟩
  have h0 := hr 0 0
  have h2 := hr 2 2
  have h1 := hr 1 1
  rw [ite_eq_right (by decide), zero_add, one_mul] at h0
  rw [ite_eq_right (by decide), show (2:ZMod 4)+2 = 0 by decide, one_mul] at h2
  rw [ite_eq_left (by decide), show (1:ZMod 4)+1 = 2 by decide] at h1
  have e0 : r 0 = 1 := mul_left_cancel₀ (hp 0).ne' (h0.trans (mul_one _).symm)
  have e2 : r 2 = 1 := by rw [e0] at h2; nlinarith [hp 2]
  rw [e2] at h1
  have hq : ((↑(2 * r 1 : ℚ) : ℝ)) ^ 2 = 2 := by
    exact_mod_cast (show (2 * r 1)^2 = 2 by nlinarith)
  have hpos : 0 ≤ (↑(2 * r 1 : ℚ) : ℝ) := by exact_mod_cast (by linarith [hp 1] : 0 ≤ 2 * r 1)
  exact irrational_sqrt_two.ne_rat (2*r 1) (hq ▸ Real.sqrt_sq hpos)

/-- The missing coefficient is the inverse of one Majorana translation. -/
noncomputable def radical (a : ZMod 4) : ℝ := if off a then Real.sqrt 2 / 2 else 1

theorem radical_corrects : (∀ a, 0 < radical a) ∧ Corrects radical := by
  constructor
  · intro a
    unfold radical
    split <;> positivity
  · intro a b
    have hx : ∀ i j : ZMod 4, off (i+j) ↔ (off i ∧ ¬ off j) ∨ (¬off i ∧ off j) := by decide
    by_cases ha : off a <;> by_cases hb : off b <;> simp [radical,hx,ha,hb]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Onsiteability.Wall
