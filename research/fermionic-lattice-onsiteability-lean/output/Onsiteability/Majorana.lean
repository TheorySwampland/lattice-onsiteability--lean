import Onsiteability.Restriction
import Onsiteability.Grading

/-!
# The Majorana endpoint sign in the canonical factorization

Original manuscript, constructive-route.md, "Direct calculation with the
prescribed Δ". We use unit-normalized Majoranas γ = c† + c.
Odd factors at two distinct sites can be multiplied to make an even gate.
Two bilinears sharing just their left endpoint then anticommute.
-/

noncomputable section
namespace Onsiteability

/-- Unit-normalized Majorana operator. -/
def majoranaOp (x : Address) : Op := create x + star (create x)

@[simp] theorem majorana_star (x : Address) : star (majoranaOp x) = majoranaOp x := by
  rw [majoranaOp, star_add, star_star, add_comm]

@[simp] theorem majorana_square (x : Address) : majoranaOp x * majoranaOp x = 1 := by
  have hs : star (create x) * star (create x) = 0 := by
    rw [← star_mul, create_sq_zero, star_zero]
  simp only [majoranaOp, add_mul, mul_add, create_sq_zero, hs, zero_add, add_zero]
  rw [add_comm, create_star_anticomm, ite_eq_left rfl]

/-- This Majorana is an actual unitary, without an extra normalization scalar. -/
def majorana (x : Address) : U :=
  ⟨majoranaOp x, by rw [Unitary.mem_iff, majorana_star, majorana_square]; exact ⟨rfl,rfl⟩⟩

@[simp] theorem majorana_self (x : Address) : majorana x * majorana x = 1 :=
  Subtype.ext (majorana_square x)

theorem majorana_odd (x : Address) : IsOdd (majorana x).val := by
  change grade (majoranaOp x) = -majoranaOp x
  rw [majoranaOp, map_add, map_star grade (create x), grade_create, star_neg]
  abel

theorem majorana_mem {R : Region} {x : Address} (hx : x ∈ R.1) :
    (majorana x).val ∈ localAlg R := add_mem (create_mem hx) (star_mem (create_mem hx))

theorem majorana_anticomm {x y : Address} (h : x ≠ y) :
    majorana x * majorana y = -(majorana y * majorana x) := by
  have hy : (majorana y).val ∈ localAlg ({y}, ∅) := majorana_mem (by simp)
  have hx : x ∉ (show Region from ({y}, ∅)).1 := by simp [h]
  have h₁ := (create_crosses hx hy).1
  have ho := majorana_odd y
  unfold IsOdd at ho
  rw [ho, neg_mul] at h₁
  have h' : star (majorana y).val = (majorana y).val := majorana_star y
  have hm := congrArg star h₁
  rw [star_mul, star_neg, star_mul, h'] at hm
  apply Subtype.ext
  change (create x + star (create x)) * (majorana y).val =
    -((majorana y).val * (create x + star (create x)))
  rw [add_mul, mul_add, h₁, hm]
  abel

/-- A parity-even bilinear. -/
def pairGate (x y : Address) : U := majorana x * majorana y

theorem pair_local {R : Region} {x y : Address} (hx : x ∈ R.1) (hy : y ∈ R.1) :
    LocalEven R (pairGate x y) := by
  refine ⟨mul_mem (majorana_mem hx) (majorana_mem hy), ?_⟩
  change grade ((majorana x).val * (majorana y).val) = _
  have h1 := majorana_odd x
  have h2 := majorana_odd y
  unfold IsOdd at h1 h2
  rw [map_mul, h1, h2, neg_mul_neg]
  rfl

theorem pair_split (x m y : Address) : pairGate x m * pairGate m y = pairGate x y := by
  rw [pairGate, pairGate, pairGate, mul_assoc, ← mul_assoc (majorana m), majorana_self, one_mul]

theorem pair_shared {x m y : Address} (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m) :
    pairGate x y * pairGate x m = -(pairGate x m * pairGate x y) := by
  have hc (a b : Address) (h : x ≠ a) :
      pairGate x a * pairGate x b = -(majorana a * majorana b) := by
    rw [pairGate, pairGate, majorana_anticomm h, neg_mul, mul_assoc,
      ← mul_assoc (majorana x), majorana_self, one_mul]
  rw [hc y m hxy, hc m y hxm, majorana_anticomm hym]

/-- A chain of nearest-neighbor bilinears leaves just its two endpoint Majoranas. -/
theorem pair_path (x y : Address) (mid : List Address) :
    ((x :: mid).zipWith pairGate (mid ++ [y])).prod = pairGate x y := by
  induction mid generalizing x with
  | nil => simp
  | cons a l ih =>
    change pairGate x a * ((a :: l).zipWith pairGate (l ++ [y])).prod = _
    rw [ih, pair_split]

/-- Sign of the canonical left discrepancy for an overlap of odd endpoints. -/
def crossingSign (a b : Bit) : Phase := if a = odd ∧ b = odd then -1 else 1

theorem phase_negative : phase (-1) = -1 := by
  apply Subtype.ext
  change algebraMap ℂ Op (-1) = -1
  rw [map_neg, map_one]

/-- Exact equation (60) for identity disk action on this added system.
The interval and its left factor use the same bit cochain. -/
theorem canonical_delta_pair {B : Type} [Group B] (χ : B → B → Bit)
    {x m y : Address} (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m) (g h k l : B) :
    delta (fun _ ↦ (1 : U)) (fun a b ↦ parityPower (pairGate x y) (χ a b))
      (fun a b ↦ parityPower (pairGate x m) (χ a b)) g h k l =
      phase (crossingSign (χ g h) (χ k l)) := by
  by_cases ha : χ g h = odd <;> by_cases hb : χ k l = odd
  · simp only [delta, parityPower, ha, hb, ↓reduceIte, mul_one, one_act,
      crossingSign, and_self, phase_negative]
    rw [act, pair_shared hxy hxm hym, neg_mul, mul_inv_cancel_right, neg_mul, mul_inv_cancel]
  · simp [delta, parityPower, crossingSign, ha, hb]
  · simp [delta, parityPower, crossingSign, ha, hb]
  · simp [delta, parityPower, crossingSign, ha, hb]

end Onsiteability
