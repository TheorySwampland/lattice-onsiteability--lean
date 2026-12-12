import Onsiteability.ShiftReference
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Simultaneous realization of the squared-index table on one fixed device

Only the numerical table and the quotient order enter the device size.
All charges use the same onsite representation and its product reference.
The correction table itself is not required to be a representation.
-/

noncomputable section
namespace Onsiteability.Tangent.Carrier
open scoped Classical

theorem realize_value {D n a b : ℕ} {x : ℚ}
    (p : 0 < D) (ha : 0 < a) (hb : 0 < b) (da : a ∣ D) (db : b ∣ D)
    (e : x = (a:ℚ)^2 / (b:ℚ)^2 ∨ x = 2*(a:ℚ)^2 / (b:ℚ)^2)
    (pn : 0 < n) (hn : threshold 8 ≤ n) : ∃ u, RimRealizes (geometric D) pn 3 u x := by
  obtain ⟨u,hu⟩ := divisor_shift ha p da pn hn
  obtain ⟨v,hv⟩ := divisor_shift hb p db pn hn
  have k := hu.mul (hv.inverse hn) hn (by decide)
  rcases e with rfl|rfl
  · rw [div_eq_mul_inv]
    exact ⟨_,k.widen hn (by decide)⟩
  · obtain ⟨w,hw⟩ := half_shift D pn hn
    rw [div_eq_mul_inv,mul_assoc]
    exact ⟨_,hw.mul k hn (by decide)⟩

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {ρ : B → ℚ}

theorem realize_table (one : ρ 1 = 1) (h : ∀ g, IndexSquare (ρ g)) :
    ∃ D : ℕ, 0 < D ∧ Nat.card B ∣ D ∧ ∀ n ≥ threshold 8, ∀ pn : 0 < n,
      ∃ S : B → U, S 1 = 1 ∧ ∀ g, RimRealizes (geometric D) pn 3 (S g) (ρ g) := by
  let _ := Fintype.ofFinite B
  unfold IndexSquare at h
  choose a b ha hb he using h
  let D := Nat.card B * ∏ g, a g * b g
  have p : 0 < D := Nat.mul_pos Nat.card_pos (Finset.prod_pos fun i _ ↦ Nat.mul_pos (ha i) (hb i))
  refine ⟨D,p,dvd_mul_right ..,fun n hn pn ↦ ?_⟩
  have di (g : B) : a g * b g ∣ D :=
    (Finset.dvd_prod_of_mem (fun i ↦ a i * b i) (Finset.mem_univ g)).trans (dvd_mul_left ..)
  choose V hv using fun g ↦ realize_value p (ha g) (hb g)
    ((dvd_mul_right ..).trans (di g)) ((dvd_mul_left ..).trans (di g)) (he g) pn hn
  refine ⟨fun g ↦ if g = 1 then 1 else V g,ite_eq_left rfl,fun g ↦ ?_⟩
  dsimp only
  by_cases z : g = 1
  · subst g
    rw [ite_eq_left rfl,one]
    exact RimRealizes.one _ _ hn
  rw [ite_eq_right z]
  exact hv g

theorem stabilized_table (he : Central e) (c : Cell) (one : ρ 1 = 1)
    (h : ∀ g, IndexSquare (ρ g)) :
    ∃ D : ℕ, 0 < D ∧ Nat.card B ∣ D ∧ ∃ v R : Site → G →* U,
      (∀ x, Onsite e (net D x) (v x) ∧ Reference e (net D x) (v x)) ∧
      (∀ x, Onsite e (c.net x ⊔ net D x) (R x) ∧ Reference e (c.net x ⊔ net D x) (R x)) ∧
      ∀ n ≥ threshold 8, ∀ pn : 0 < n,
        ∃ S : B → U, S 1 = 1 ∧ ∀ g, RimRealizes (geometric D) pn 3 (S g) (ρ g) := by
  obtain ⟨D,p,dv,H⟩ := realize_table one h
  obtain ⟨v,R,l,r⟩ := actions he p dv c
  exact ⟨D,p,dv,v,R,l,r,H⟩

end Onsiteability.Tangent.Carrier
