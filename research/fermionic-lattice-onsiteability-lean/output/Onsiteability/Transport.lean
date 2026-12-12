import Onsiteability.Endpoint
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Basic.Real.Basic

/-!
# Transport on free labels and the edge-index character

Algebraic steps of local-sewing-route.md. The witnesses here are operators
for fixed labels. A bounded circuit implementing them is a separate geometric
problem, not part of these identities.
-/

noncomputable section
namespace Onsiteability

variable {G B A X : Type} [Group G] [Group B] [Group A]
  {e : Extension G B} (s : Section e)

/-- Difference of the chosen section and arbitrary left multiplication in G. -/
def multiplier (g : G) (b : B) : Bit :=
  ((coordinates s).symm (g * lift s b)).1

theorem multiplier_spec (g : G) (b : B) :
    g * lift s b = e.inl (multiplier s g b) * lift s (e.rightHom g*b) := by
  have h := (coordinates s).apply_symm_apply (g * lift s b)
  let z := (coordinates s).symm (g * lift s b)
  change e.inl z.1 * lift s z.2 = g * lift s b at h
  have hz : z.2 = e.rightHom g * b := by simpa using congrArg e.rightHom h
  rw [← hz]
  exact h.symm

theorem multiplier_unique (g : G) (b : B) {t : Bit}
    (h : g * lift s b = e.inl t * lift s (e.rightHom g*b)) : multiplier s g b = t :=
  e.inl_injective (mul_right_cancel ((multiplier_spec s g b).symm.trans h))

theorem multiplier_mul (he : Central e) (g h : G) (b : B) :
    multiplier s (g*h) b = multiplier s g (e.rightHom h*b) * multiplier s h b := by
  apply multiplier_unique
  rw [mul_assoc, multiplier_spec s h, ← mul_assoc, (he.inl _ _).symm.eq,
    mul_assoc, multiplier_spec s g, ← mul_assoc, map_mul e.rightHom, mul_assoc (e.rightHom g),
    mul_comm (multiplier s g _), map_mul]

@[simp] theorem multiplier_one (b : B) : multiplier s 1 b = 1 := by
  apply multiplier_unique
  simp

@[simp] theorem multiplier_parity (b : B) : multiplier s (parity e) b = odd := by
  apply multiplier_unique
  simp [parity]

/-- Relative action on a bosonic quotient label, applied even for nonsplit extensions. -/
def relative (V R : G →* A) (b : B) : A := V (lift s b) * (R (lift s b))⁻¹

theorem agrees_kernel {V R : G →* A} (hp : V (parity e) = R (parity e)) (t : Bit) :
    V (e.inl t) = R (e.inl t) := by
  rcases bit_cases t with rfl | rfl
  · simp
  · exact hp

/-- The exact relative-absorption identity of constructive-route.md.
This does not bound the range of a gate controlled by a global label. -/
theorem relative_covariance (he : Central e) (V R : G →* A)
    (hp : V (parity e) = R (parity e)) (g : G) (b : B) :
    relative s V R (e.rightHom g*b) = V g * relative s V R b * (R g)⁻¹ := by
  have ht := multiplier_spec s g b
  rw [(he.inl _ _).eq] at ht
  unfold relative
  rw [← mul_assoc, ← map_mul, mul_assoc, ← mul_inv_rev, ← map_mul, ht, map_mul, map_mul,
    agrees_kernel hp, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Physical defect of a controlled conjugator as in the face construction. -/
def residue (e : Extension G B) [MulAction B X] (V R : G →* A) (C : X → A)
    (g : G) (x : X) : A :=
  (C (e.rightHom g • x))⁻¹ * V g * C x * (R g)⁻¹

theorem residue_mul [MulAction B X] (V R : G →* A) (C : X → A) (g h : G) (x : X) :
    residue e V R C g (e.rightHom h • x) * act (R g) (residue e V R C h x) =
      residue e V R C (g*h) x := by
  simp only [residue, act, map_mul, mul_smul]
  group

theorem residue_parity [MulAction B X] (V R : G →* A) (C : X → A)
    (hp : V (parity e) = R (parity e)) (x : X) (he : Commute (R (parity e)) (C x)) :
    residue e V R C (parity e) x = 1 := by
  rw [residue, hp, show e.rightHom (parity e) = 1 from e.rightHom_inl _, one_smul,
    mul_assoc _ (R _), he.eq, inv_mul_cancel_left, mul_inv_cancel]

section FreeLabel

variable [MulAction B X] (V : G →* A) (S : G → X → A) (base : X → B)

/-- Fix the unique orbit representative with the distinguished label equal to one. -/
def normalizedLabel (x : X) : X := (base x)⁻¹ • x

/-- Open-edge or vertex primitive from a distinguished adjacent label. -/
def primitive (x : X) : A := S (lift s (base x)) (normalizedLabel base x)

theorem primitive_covariance
    (hb : ∀ g x, base (g • x) = g * base x)
    (hm : ∀ g h x, S g (e.rightHom h • x) * act (V g) (S h x) = S (g*h) x)
    (hk : ∀ t g x, S (e.inl t * g) x = S g x) (g : G) (x : X) :
    primitive s S base (e.rightHom g • x) = S g x * act (V g) (primitive s S base x) := by
  have he : normalizedLabel base (e.rightHom g • x) = normalizedLabel base x := by
    simp [normalizedLabel, hb, mul_inv_rev, mul_smul]
  have ht := hm g (lift s (base x)) (normalizedLabel base x)
  rw [proj_lift, show base x • normalizedLabel base x = x from smul_inv_smul _ _,
    multiplier_spec, hk] at ht
  rw [primitive, he, hb, primitive]
  exact ht.symm

end FreeLabel

/-- A finite-group character into the positive index group is trivial.
Use the positive real value, so a Majorana factor is allowed. -/
theorem finite_positive_character [Finite G] (d : G → ℝ)
    (hd : ∀ g, 0 < d g) (h1 : d 1 = 1)
    (hm : ∀ g h, d (g*h) = d g * d h) (g : G) : d g = 1 := by
  have hp (n : ℕ) : d (g^n) = d g ^ n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  have hpow : d g ^ orderOf g = 1 := by rw [← hp, pow_orderOf_eq_one, h1]
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  exact (pow_left_strictMonoOn₀ hn).injOn (hd g).le zero_le_one
    (hpow.trans (one_pow _).symm)

end Onsiteability
