import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Equiv.Basic

/-!
# Matrix units for the bosonic part of the Atlas 96 lattice

Each label `i` carries a full matrix factor of size `d i + 1`. On the Hilbert sum of
copies of a spectator space `E`, an elementary matrix replaces one label. Keeping
all configurations gives a faithful representation on every finite region.
This construction works for nonconstant local dimensions and for an infinite index set.
-/

noncomputable section

namespace Onsiteability.Boson

open scoped ENNReal InnerProductSpace
open Function

variable {ι : Type} [DecidableEq ι] (d : ι → ℕ) (E : Type)
  [NormedAddCommGroup E]

/-- Product basis for the bosonic registers. -/
abbrev Config : Type := ∀ i, Fin (d i + 1)

/-- Hilbert sum with a common fermionic spectator on each configuration. -/
abbrev Space : Type := lp (fun _ : Config d ↦ E) 2

/-- The permutation exchanging two levels of a specified register. -/
def exchange (i : ι) (a b : Fin (d i + 1)) : Equiv.Perm (Config d) :=
  Equiv.piCongrRight (update (fun j ↦ Equiv.refl (Fin (d j + 1))) i (Equiv.swap a b))

theorem exchange_apply (i : ι) (a b : Fin (d i + 1)) (x : Config d) :
    exchange d i a b x = update x i (Equiv.swap a b (x i)) := by
  funext j
  change (update (fun j ↦ Equiv.refl (Fin (d j + 1))) i (Equiv.swap a b) j) (x j) = _
  by_cases h : j = i
  · subst j
    rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]
    rfl

/-- Action on configuration coordinates of the matrix unit with row `a` and column `b`. -/
def entry (i : ι) (a b : Fin (d i + 1)) (ψ : Space d E) (x : Config d) : E :=
  if x i = a then ψ (update x i b) else 0

private theorem norm_entry_le (i : ι) (a b : Fin (d i + 1)) (ψ : Space d E)
    (x : Config d) : ‖entry d E i a b ψ x‖ ≤ ‖ψ (exchange d i a b x)‖ := by
  by_cases h : x i = a
  · simp [entry, exchange_apply, h]
  · simp [entry, h]

private theorem mem_entry (i : ι) (a b : Fin (d i + 1)) (ψ : Space d E) :
    Memℓp (entry d E i a b ψ) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun x ↦ Real.rpow_le_rpow (norm_nonneg _) (norm_entry_le d E i a b ψ x) hp.le)
    (((lp.memℓp ψ).summable hp).comp_injective (exchange d i a b).injective)

variable [InnerProductSpace ℂ E]

/-- Elementary matrix on the given register, initially as a linear map. -/
def matrixUnitLinear (i : ι) (a b : Fin (d i + 1)) : Space d E →ₗ[ℂ] Space d E where
  toFun ψ := ⟨entry d E i a b ψ, mem_entry d E i a b ψ⟩
  map_add' ψ φ := by
    apply lp.ext
    funext x
    change entry d E i a b (ψ + φ) x = entry d E i a b ψ x + entry d E i a b φ x
    by_cases h : x i = a <;> simp [entry, h]
  map_smul' c ψ := by
    apply lp.ext
    funext x
    change entry d E i a b (c • ψ) x = c • entry d E i a b ψ x
    by_cases h : x i = a <;> simp [entry, h]

private theorem matrixUnit_bound (i : ι) (a b : Fin (d i + 1)) (ψ : Space d E) :
    ‖matrixUnitLinear d E i a b ψ‖ ≤ 1 * ‖ψ‖ := by
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum hp]
  refine le_trans (Summable.tsum_le_tsum (fun x ↦
    Real.rpow_le_rpow (norm_nonneg _) (norm_entry_le d E i a b ψ x) hp.le)
    ((mem_entry d E i a b ψ).summable hp)
    (((lp.memℓp ψ).summable hp).comp_injective (exchange d i a b).injective)) ?_
  exact ((exchange d i a b).tsum_eq (fun x ↦ ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal)).le

/-- Bounded matrix unit acting on one bosonic register. -/
def matrixUnit (i : ι) (a b : Fin (d i + 1)) : Space d E →L[ℂ] Space d E :=
  (matrixUnitLinear d E i a b).mkContinuous 1 (matrixUnit_bound d E i a b)

@[simp] theorem matrixUnit_apply (i : ι) (a b : Fin (d i + 1)) (ψ : Space d E)
    (x : Config d) : matrixUnit d E i a b ψ x = if x i = a then ψ (update x i b) else 0 :=
  rfl

@[simp] theorem star_matrixUnit [CompleteSpace E] (i : ι) (a b : Fin (d i + 1)) :
    star (matrixUnit d E i a b) = matrixUnit d E i b a := by
  apply ContinuousLinearMap.ext
  intro ψ
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine Eq.trans ?_ ((exchange d i a b).tsum_eq
    (fun x ↦ inner ℂ (φ x) (matrixUnit d E i b a ψ x)))
  apply tsum_congr
  intro x
  by_cases h : x i = a
  · simp [matrixUnit_apply, exchange_apply, h, update_idem,
      show update x i a = x from h ▸ update_eq_self i x]
  · have hn : Equiv.swap a b (x i) ≠ b := fun he ↦ h
      ((Equiv.swap a b).injective (he.trans (Equiv.swap_apply_left a b).symm))
    simp [matrixUnit_apply, exchange_apply, h, hn]

theorem matrixUnit_mul (i : ι) (a b c e : Fin (d i + 1)) :
    matrixUnit d E i a b * matrixUnit d E i c e =
      if b = c then matrixUnit d E i a e else 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext x
  by_cases h : b = c <;> by_cases k : x i = a <;>
    simp [mul_apply_eq_comp, h, k, update_idem]

theorem matrixUnit_commute {i j : ι} (h : i ≠ j)
    (a b : Fin (d i + 1)) (c e : Fin (d j + 1)) :
    Commute (matrixUnit d E i a b) (matrixUnit d E j c e) := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext x
  by_cases hi : x i = a <;> by_cases hj : x j = c <;>
    simp [mul_apply_eq_comp, hi, hj, update_of_ne h, update_of_ne h.symm,
      update_comm h]

theorem matrixUnit_sum (i : ι) : ∑ a, matrixUnit d E i a a = 1 := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext x
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single (x i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

end Onsiteability.Boson
