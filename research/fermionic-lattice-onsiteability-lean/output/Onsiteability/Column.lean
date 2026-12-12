import Onsiteability.MatrixFactor

/-!
# Unitary control by a finite ordinary label

A matrix unit system in the same ambient algebra supplies the labels. All
coefficients lie in the commuting physical algebra. The exact multiplication
rule keeps their order and their phases. No locality of label dependence is
inferred from the existence of the controlled operator.
-/

noncomputable section
namespace Onsiteability.MatrixFactor

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : StarSubalgebra ℂ Op} (m : MatrixFactor S ι)

/-- Apply `v i` on input label `i` and change that label to `τ i`. -/
def column (τ : ι → ι) (v : ι → U) : Op := ∑ i, (v i).val * m.E (τ i) i

theorem column_entry (τ : ι → ι) (v : ι → U) (i j : ι) {X : Op} (hx : X ∈ S) :
    m.column τ v * (X * m.E i j) = (v i).val * X * m.E (τ i) j := by
  rw [column, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, ← mul_assoc (m.E _ _), (m.comm _ _ _ hx).eq, mul_assoc X,
      m.mul, ite_eq_left rfl, mul_assoc]
  · intro k _ hk
    rw [mul_assoc, ← mul_assoc (m.E _ _), (m.comm _ _ _ hx).eq, mul_assoc X,
      m.mul, ite_eq_right hk, mul_zero, mul_zero]
  · simp

theorem column_mul (τ σ : ι → ι) (v w : ι → U) (hw : ∀ i, (w i).val ∈ S) :
    m.column τ v * m.column σ w =
      m.column (τ ∘ σ) (fun i ↦ v (σ i) * w i) := by
  change m.column τ v * (∑ i, (w i).val * m.E (σ i) i) =
    ∑ i, (v (σ i)).val * (w i).val * m.E (τ (σ i)) i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ m.column_entry τ v _ _ (hw i)

theorem column_id (v : U) : m.column (fun i ↦ i) (fun _ ↦ v) = v.val := by
  rw [column, ← Finset.mul_sum, m.total, mul_one]

theorem column_star (τ : Equiv.Perm ι) (v : ι → U) (hv : ∀ i, (v i).val ∈ S) :
    star (m.column τ v) = m.column τ.symm (fun i ↦ (v (τ.symm i))⁻¹) := by
  rw [column, star_sum, column, ← Equiv.sum_comp τ (fun i ↦ ((v (τ.symm i))⁻¹).val * m.E (τ.symm i) i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, m.adj, (m.comm _ _ _ (star_mem (hv i))).eq, τ.symm_apply_apply]
  rfl

theorem column_unitary (τ : Equiv.Perm ι) (v : ι → U) (hv : ∀ i, (v i).val ∈ S) :
    m.column τ v ∈ unitary Op := by
  rw [Unitary.mem_iff, m.column_star τ v hv]
  constructor
  · rw [m.column_mul _ _ _ _ hv]
    simpa [Function.comp_def] using m.column_id 1
  · have hi (i : ι) : ((v (τ.symm i))⁻¹).val ∈ S := star_mem (hv _)
    rw [m.column_mul _ _ _ _ hi]
    simpa [Function.comp_def] using m.column_id 1

/-- Controlled lift with an arbitrary permutation of the classical labels. -/
def controlled (τ : Equiv.Perm ι) (v : ι → U) (hv : ∀ i, (v i).val ∈ S) : U :=
  ⟨_,m.column_unitary τ v hv⟩

theorem column_mem {T : StarSubalgebra ℂ Op} (he : ∀ i j, m.E i j ∈ T)
    (τ : ι → ι) (v : ι → U) (hv : ∀ i, (v i).val ∈ T) : m.column τ v ∈ T :=
  sum_mem fun i _ ↦ mul_mem (hv i) (he _ _)

theorem column_even (he : ∀ i j, IsEven (m.E i j))
    (τ : ι → ι) (v : ι → U) (hv : ∀ i, IsEven (v i).val) : IsEven (m.column τ v) := by
  unfold IsEven column
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, show grade (v i).val = _ from hv i, show grade (m.E _ _) = _ from he (τ i) i]

end Onsiteability.MatrixFactor
