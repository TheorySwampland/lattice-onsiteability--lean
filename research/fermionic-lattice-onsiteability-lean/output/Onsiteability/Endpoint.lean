import Onsiteability.Extension
import Mathlib.Tactic.Group

/-!
# Nonabelian restriction formulae on one interval

Chavda–Kobayashi 2608.12455v3 §5, especially (41), (45), (49), (57) and (60).
Here the operator group is arbitrary. In the lattice statement it is the full unitary
group in one common representation. In particular `leftPart` is the actual left factor
of the interval restriction. There is no parameter for a value of Δ at an endpoint.
-/

noncomputable section
namespace Onsiteability

variable {A B G : Type} [Group A] [Group B] [Group G]

/-- Conjugation, in the order used for the superscripts in §5. -/
def act (u x : A) : A := u * x * u⁻¹

@[simp] theorem act_one (u : A) : act u 1 = 1 := by simp [act]

@[simp] theorem one_act (x : A) : act 1 x = x := by simp [act]

theorem act_mul (u x y : A) : act u (x * y) = act u x * act u y := by
  simp [act, mul_assoc]

theorem act_act (u v x : A) : act u (act v x) = act (u*v) x := by
  simp [act, mul_assoc]

/-- Raise a parity involution to an exponent in the kernel. -/
def parityPower (P : A) (b : Bit) : A := if b = odd then P else 1

@[simp] theorem parityPower_odd (P : A) : parityPower P odd = P := ite_eq_left rfl

@[simp] theorem parityPower_one (P : A) : parityPower P 1 = 1 := ite_eq_right (Ne.symm odd_ne_one)

theorem parityPower_map {e : Extension G B} (V : G →* A) (b : Bit) :
    parityPower (V (parity e)) b = V (e.inl b) := by
  rcases bit_cases b with rfl | rfl <;> simp [parity]

/-- Equation (41). The multiplier comes from the chosen section. -/
def defect {e : Extension G B} (s : Section e) (P : A) (U : B → A) (g h : B) : A :=
  U g * U h * (parityPower P (omega s g h) * U (g*h))⁻¹

theorem defect_spec {e : Extension G B} (s : Section e) (P : A) (U : B → A) (g h : B) :
    U g * U h = defect s P U g h * parityPower P (omega s g h) * U (g*h) := by
  rw [mul_assoc, defect, inv_mul_cancel_right]

/-- Necessity note, restricted genuine representations. Includes nonsplit extensions. -/
theorem defect_lift {e : Extension G B} (s : Section e) (V : G →* A) (g h : B) :
    defect s (V (parity e)) (V ∘ lift s) g h = 1 := by
  rw [defect, parityPower_map, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    ← map_mul, lift_mul, map_mul, mul_inv_cancel]

section Interval

variable (U : B → A) (O leftPart : B → B → A) (γ : B → B → B → A)

/-- Equation (45), the total associator before factorization into two endpoints. -/
def gamma (g h k : B) : A :=
  O g h * O (g*h) k * (act (U g) (O h k) * O g (h*k))⁻¹

/-- Equation (60) with the interval factor supplied as `leftPart`.
Taking `leftPart = O` gives the total interval discrepancy in (50). -/
def delta (g h k l : B) : A :=
  act (O g h * U (g*h)) (leftPart k l) * (act (U g * U h) (leftPart k l))⁻¹

/-- Numerator of (57), where the second conjugating unitary is the transformed
interval two-cochain, as in the nonabelian identity (49). -/
def numerator (g h k l : B) : A :=
  γ g h k * act (act (U g) (O h k)) (γ g (h*k) l) * act (U g) (γ h k l)

/-- Denominator of (57), with the canonical discrepancy and the conjugation by
the image of `O k l` under `U g * U h`. -/
def denominator (g h k l : B) : A :=
  act (O g h) (γ (g*h) k l) * delta U O leftPart g h k l *
    act (act (U g * U h) (O k l)) (γ g h (k*l))

/-- Equation (57) as an operator. Scalarity is tested in the full operator algebra. -/
def nu (g h k l : B) : A :=
  numerator U O γ g h k l * (denominator U O leftPart γ g h k l)⁻¹

/-- Equation (49) on the whole interval. This checks the order of the nested
conjugations without assuming that any pair of unitaries commutes. -/
theorem nonabelian_identity (g h k l : B) :
    numerator U O (gamma U O) g h k l = denominator U O O (gamma U O) g h k l := by
  simp only [numerator, denominator, gamma, delta, act, mul_assoc g, mul_assoc h]
  group

theorem nu_total (g h k l : B) : nu U O O (gamma U O) g h k l = 1 := by
  rw [nu, nonabelian_identity, mul_inv_cancel]

theorem gamma_one (g h k : B) : gamma U (fun _ _ ↦ 1) g h k = 1 := by simp [gamma]

theorem delta_one (g h k l : B) : delta U O (fun _ _ ↦ 1) g h k l = 1 := by simp [delta]

theorem nu_one (g h k l : B) :
    nu U O (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) g h k l = 1 := by
  simp [nu, numerator, denominator, delta_one]

end Interval

/-- Inhomogeneous three-cochain coboundary for the trivial scalar action. -/
def d3 {C : Type} [CommGroup C] (c : B → B → B → C) (g h k l : B) : C :=
  c g h k * c g (h*k) l * c h k l * (c (g*h) k l * c g h (k*l))⁻¹

/-- Inhomogeneous four-cochain coboundary for the trivial scalar action. -/
def d4 {C : Type} [CommGroup C] (f : B → B → B → B → C) (g h k l m : B) : C :=
  f h k l m * f g (h*k) l m * f g h k (l*m) *
    (f (g*h) k l m * f g h (k*l) m * f g h k l)⁻¹

end Onsiteability
