import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The central extension and its section

Atlas 96, "Exact lattice action" and "One compatible vanishing condition".
We use Mathlib's exact sequence and its set-theoretic section, including in the
nonsplit case. The distinguished element and the cocycle are computed from them.
-/

noncomputable section
namespace Onsiteability

/-- Multiplicative notation for fermion parity. -/
abbrev Bit : Type := Multiplicative (ZMod 2)

/-- The unique nontrivial parity bit. -/
def odd : Bit := Multiplicative.ofAdd 1

theorem odd_ne_one : odd ≠ 1 := by decide

@[simp] theorem odd_sq : odd * odd = 1 := by decide

theorem bit_cases (b : Bit) : b = 1 ∨ b = odd := by
  have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  exact h b.toAdd

/-- An exact sequence with order-two kernel. -/
abbrev Extension (G B : Type) [Group G] [Group B] := GroupExtension Bit G B

variable {G B : Type} [Group G] [Group B] (e : Extension G B)

/-- The distinguished element of the fermionic group. -/
def parity : G := e.inl odd

theorem parity_ne_one : parity e ≠ 1 := fun h ↦
  odd_ne_one (e.inl_injective (h.trans (map_one e.inl).symm))

@[simp] theorem parity_sq : parity e * parity e = 1 := by
  rw [parity, ← map_mul, odd_sq, map_one]

/-- Centrality in the Atlas extension. -/
def Central : Prop := ∀ g, Commute (parity e) g

theorem Central.inl {e : Extension G B} (he : Central e) (b : Bit) (g : G) :
    Commute (e.inl b) g := by
  rcases bit_cases b with rfl | rfl
  · rw [map_one]
    exact Commute.one_left g
  · exact he g

/-- A normalized section. No multiplicativity is required. -/
abbrev Section := {σ : e.Section // σ 1 = 1}

theorem section_exists : Nonempty (Section e) := by
  let σ := e.surjInvRightHom
  let τ : e.Section := ⟨fun b ↦ σ b * (σ 1)⁻¹, fun b ↦ by simp⟩
  exact ⟨τ, mul_inv_cancel _⟩

variable {e} (s : Section e)

/-- Lift a bosonic group element through the chosen section. -/
def lift (b : B) : G := s.val b

@[simp] theorem lift_one : lift s 1 = 1 := s.property

@[simp] theorem proj_lift (b : B) : e.rightHom (lift s b) = b :=
  s.val.rightHom_section b

/-- Section multiplier in the order-two kernel, i.e. the source's ω₂. -/
def omega (b c : B) : Bit :=
  Classical.choose (show ∃ t, e.inl t = lift s b * lift s c * (lift s (b*c))⁻¹ from
    s.val.mul_mul_mul_inv_mem_range_inl b c)

theorem omega_spec (b c : B) : e.inl (omega s b c) = lift s b * lift s c * (lift s (b*c))⁻¹ :=
  Classical.choose_spec (show ∃ t, e.inl t = lift s b * lift s c * (lift s (b*c))⁻¹ from
    s.val.mul_mul_mul_inv_mem_range_inl b c)

theorem lift_mul (b c : B) :
    lift s b * lift s c = e.inl (omega s b c) * lift s (b*c) := by
  rw [omega_spec, inv_mul_cancel_right]

@[simp] theorem omega_one_left (b : B) : omega s 1 b = 1 := by
  apply e.inl_injective
  simp [omega_spec]

@[simp] theorem omega_one_right (b : B) : omega s b 1 = 1 := by
  apply e.inl_injective
  simp [omega_spec]

theorem omega_cocycle (he : Central e) (a b c : B) :
    omega s a b * omega s (a*b) c = omega s b c * omega s a (b*c) := by
  apply e.inl_injective
  apply mul_right_cancel (b := lift s (a*b*c))
  rw [map_mul, map_mul, mul_assoc, ← lift_mul, ← mul_assoc, ← lift_mul,
    mul_assoc, mul_assoc a b c, mul_assoc (e.inl (omega s b c)), ← lift_mul,
    ← mul_assoc (e.inl (omega s b c)), (he.inl _ _).eq, mul_assoc, ← lift_mul]

theorem coord_bijective : Function.Bijective (fun p : Bit × B ↦ e.inl p.1 * lift s p.2) := by
    constructor
    · rintro ⟨t,b⟩ ⟨u,c⟩ h
      change e.inl t * lift s b = e.inl u * lift s c at h
      have hbc : b = c := by simpa using congrArg e.rightHom h
      subst c
      exact Prod.ext (e.inl_injective (mul_right_cancel h)) rfl
    · intro g
      have h : g * (lift s (e.rightHom g))⁻¹ ∈ e.inl.range := by
        rw [e.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        simp
      obtain ⟨t, ht⟩ := h
      exact ⟨(t, e.rightHom g), by change e.inl t * _ = _; rw [ht, inv_mul_cancel_right]⟩

/-- Decomposition into a quotient label and a parity bit, as sets. -/
def coordinates : Bit × B ≃ G :=
  Equiv.ofBijective (fun p ↦ e.inl p.1 * lift s p.2) (coord_bijective s)

end Onsiteability
