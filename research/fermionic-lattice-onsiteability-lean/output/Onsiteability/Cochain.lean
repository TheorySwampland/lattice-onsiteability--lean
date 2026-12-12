import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Abel

/-!
# Low-degree cochains and the finite blocking calculation

We evaluate a phase at the input label before a monomial operator moves it.
Pullback along left multiplication is a right action. We choose signs so that
`d₀ f g` is the difference between the final and initial phase. All operations
are additive and work for torsion coefficients.
-/

noncomputable section
namespace Onsiteability.Density

open Finset
variable {G M : Type} [Group G] [AddCommGroup M]

abbrev End (M : Type) [AddCommGroup M] := AddMonoid.End M

theorem end_mul (X Y : End M) (a : M) : (X*Y) a = X (Y a) := rfl
theorem end_sub (X Y : End M) (a : M) : (X-Y) a = X a - Y a := rfl
theorem end_add (X Y : End M) (a : M) : (X+Y) a = X a + Y a := rfl
theorem end_id (a : M) : (1 : End M) a = a := rfl

theorem commute_at {X Y : End M} (h : Commute X Y) (a : M) : X (Y a) = Y (X a) :=
  DFunLike.congr_fun h.eq a

/-- Sum over consecutive shifts in one coordinate. -/
def sweep (X : End M) (n : ℕ) : End M := ∑ i ∈ range n, X^i

theorem sweep_comm {X Y : End M} (h : Commute X Y) (n : ℕ) : Commute X (sweep Y n) :=
  Commute.sum_right _ _ _ fun i _ ↦ h.pow_right i

theorem sweep_diff (X : End M) (n : ℕ) : sweep X n * (X-1) = X^n-1 := geom_sum_mul _ _

theorem sweep_fixed {X : End M} {v : M} (h : X v = v) (n : ℕ) :
    sweep X n v = n • v := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have hp : (X^n) v = v := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, end_mul, h, ih]
    rw [sweep, sum_range_succ, end_add, hp, succ_nsmul]
    exact congrArg (· + v) ih

variable (ρ : G → End M)

def d₀ (f : M) (g : G) : M := ρ g f - f

def d₁ (d : G → M) (g h : G) : M := d h - d (g*h) + ρ h (d g)

def d₂ (a : G → G → M) (g h k : G) : M :=
  a h k - a (g*h) k + a g (h*k) - ρ k (a g h)

def d₃ (b : G → G → G → M) (g h k l : G) : M :=
  b h k l - b (g*h) k l + b g (h*k) l - b g h (k*l) + ρ l (b g h k)

theorem d₁_sub (d f : G → M) (g h : G) :
    d₁ ρ (fun g ↦ d g - f g) g h = d₁ ρ d g h - d₁ ρ f g h := by
  simp only [d₁, map_sub]
  abel

theorem d₂_add (a b : G → G → M) (g h k : G) :
    d₂ ρ (fun g h ↦ a g h + b g h) g h k = d₂ ρ a g h k + d₂ ρ b g h k := by
  simp only [d₂, map_add]
  abel

theorem d₂_sub (a b : G → G → M) (g h k : G) :
    d₂ ρ (fun g h ↦ a g h - b g h) g h k = d₂ ρ a g h k - d₂ ρ b g h k := by
  simp only [d₂, map_sub]
  abel

theorem d₃_sub (a b : G → G → G → M) (g h k l : G) :
    d₃ ρ (fun g h k ↦ a g h k - b g h k) g h k l =
      d₃ ρ a g h k l - d₃ ρ b g h k l := by
  simp only [d₃, map_sub]
  abel

theorem d₁_end {X : End M} (hx : ∀ g, Commute (ρ g) X) (d : G → M) (g h : G) :
    d₁ ρ (fun g ↦ X (d g)) g h = X (d₁ ρ d g h) := by
  rw [d₁, d₁, map_add, map_sub, commute_at (hx h)]

theorem d₂_end {X : End M} (hx : ∀ g, Commute (ρ g) X) (a : G → G → M) (g h k : G) :
    d₂ ρ (fun g h ↦ X (a g h)) g h k = X (d₂ ρ a g h k) := by
  rw [d₂, d₂, map_sub X, map_add, map_sub, commute_at (hx k)]

theorem d₃_d₂ (hr : ∀ g h, ρ (g*h) = ρ h * ρ g) (a : G → G → M) (g h k l : G) :
    d₃ ρ (d₂ ρ a) g h k l = 0 := by
  simp only [d₃, d₂, mul_assoc, hr, end_mul, map_sub, map_add]
  abel

/-- Summing the final argument annihilates the degree-three class after
multiplying by the group order. No division in the coefficient group occurs. -/
def weakPrimitive [Fintype G] (w : G → G → G → M) (g h : G) : M :=
  -(∑ t, w g h t)

omit [Group G] in
theorem weakPrimitive_fixed [Fintype G] {w : G → G → G → M} {X : End M}
    (h : ∀ i j k, X (w i j k) = w i j k) (i j : G) :
    X (weakPrimitive w i j) = weakPrimitive w i j := by
  simp only [weakPrimitive, map_neg, map_sum, h]

theorem weakPrimitive_spec [Fintype G] {w : G → G → G → M}
    (hw : ∀ g h k l, d₃ ρ w g h k l = 0)
    (hf : ∀ t g h k, ρ t (w g h k) = w g h k) (g h k : G) :
    d₂ ρ (weakPrimitive w) g h k = Fintype.card G • w g h k := by
  have he (t : G) :
      w h k t - w (g*h) k t + w g (h*k) t - w g h (k*t) = -w g h k := by
    have h0 := hw g h k t
    rw [d₃, hf] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hs := sum_congr (s₁ := (univ : Finset G)) rfl (fun t _ ↦ he t)
  have hr : ∑ t, w g h (k*t) = ∑ t, w g h t :=
    Equiv.sum_comp (Equiv.mulLeft k) (w g h)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, hr, sum_neg_distrib, sum_const, card_univ] at hs
  rw [d₂, weakPrimitive_fixed (hf k)]
  unfold weakPrimitive
  rw [← neg_inj, ← hs]
  abel

end Onsiteability.Density
