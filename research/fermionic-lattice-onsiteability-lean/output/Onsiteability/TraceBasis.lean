import Onsiteability.TraceProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthonormal bases for faithful finite normalized traces

The operator basis can be replaced by an arbitrary orthonormal family of
the correct cardinality. The proof realizes each linear functional by an
element of the local algebra. We will apply this to spectator matrix factors.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem states_eq (R : Region) :
    states R = 2^R.1.card * ∏ x ∈ R.2, (level x+1) := by
  unfold states Label
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort R.2 (fun x ↦ level x+1)]

theorem states_sup {A B : Region} (h : Disjoint A B) :
    states (A ⊔ B) = states A * states B := by
  obtain ⟨h₁,h₂⟩ := Prod.disjoint_iff.mp h
  rw [states_eq,states_eq,states_eq]
  change 2^(A.1 ∪ B.1).card * (∏ x ∈ A.2 ∪ B.2, (level x+1)) = _
  rw [Finset.card_union_of_disjoint h₁,Finset.prod_union h₂,pow_add]
  ac_rfl

/-- A full normalized matrix-algebra basis. -/
structure TraceBasis (R : Region) (I : Type) [Fintype I] where
  E : I → Op
  mem : ∀ i, E i ∈ localAlg R
  orth : ∀ i j, normalizedTrace R (star (E i) * E j) = if i = j then 1 else 0
  size : Fintype.card I = states R ^ 2

namespace TraceBasis

variable {R : Region} {I J : Type} [Fintype I] [Fintype J] (m : TraceBasis R I)

/-- Include the actual normalized entries of the statement. -/
def standard (R : Region) : TraceBasis R (Label R × Label R) where
  E i := normalizedEntry R i.1 i.2
  mem _ := normalizedEntry_mem _ _ _
  orth i j := by
    rw [normalizedEntry_hs le_rfl]
    simp only [Prod.ext_iff]
  size := by rw [Fintype.card_prod,states,pow_two]

def vec (i : I) : localAlg R := ⟨m.E i,m.mem i⟩

theorem coefficient (z : I → ℂ) (i : I) :
    normalizedTrace R (star (m.E i) * ∑ j, z j • m.E j) = z i := by
  rw [Finset.mul_sum,normalizedTrace_sum,Finset.sum_eq_single i,
    mul_smul_comm,normalizedTrace_smul,m.orth,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [mul_smul_comm,normalizedTrace_smul,m.orth,ite_eq_right (Ne.symm hj),mul_zero]
  · simp

theorem independent : LinearIndependent ℂ m.vec := by
  refine Fintype.linearIndependent_iff.mpr fun z hz i ↦ ?_
  have he := congrArg (localAlg R).subtype hz
  rw [map_sum,map_zero] at he
  simp only [map_smul] at he
  change ∑ j, z j • m.E j = 0 at he
  rw [← m.coefficient z i,he,mul_zero,normalizedTrace,patchTrace_zero,zero_div]

theorem expansion {X : Op} (hx : X ∈ localAlg R) : ∃ z : I → ℂ, ∑ i, z i • m.E i = X := by
  let _ := finite_local R
  let b := basisOfLinearIndependentOfCardEqFinrank' m.vec m.independent
    (m.size.trans (local_finrank R).symm)
  let v : localAlg R := ⟨X,hx⟩
  refine ⟨fun i ↦ b.repr v i,?_⟩
  have h := congrArg (localAlg R).subtype (b.sum_repr v)
  rw [map_sum] at h
  have hb : ∀ i, (localAlg R).subtype (b i) = m.E i := fun i ↦ by
    simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  simp only [map_smul,hb] at h
  exact h

/-- Riesz representative in the local algebra for the restriction of a
linear functional on the common operator space. -/
def represent (f : Op →ₗ[ℂ] ℂ) : Op := ∑ i, star (f (m.E i)) • m.E i

theorem represent_mem (f : Op →ₗ[ℂ] ℂ) : m.represent f ∈ localAlg R :=
  sum_mem fun _ _ ↦ (localAlg R).smul_mem (m.mem _) _

theorem represent_eval (f : Op →ₗ[ℂ] ℂ) {X : Op} (hx : X ∈ localAlg R) :
    normalizedTrace R (star (m.represent f) * X) = f X := by
  have h (i : I) : normalizedTrace R (star (m.represent f) * m.E i) = f (m.E i) := by
    rw [represent,star_sum,Finset.sum_mul,normalizedTrace_sum,Finset.sum_eq_single i]
    · rw [star_smul,star_star,smul_mul_assoc,normalizedTrace_smul,m.orth,ite_eq_left rfl,mul_one]
    · intro j _ hj
      rw [star_smul,smul_mul_assoc,normalizedTrace_smul,m.orth,ite_eq_right hj,mul_zero]
    · simp
  obtain ⟨z,rfl⟩ := m.expansion hx
  simp only [Finset.mul_sum,normalizedTrace_sum,mul_smul_comm,normalizedTrace_smul,h,
    map_sum,map_smul,smul_eq_mul]

theorem represent_norm (f : Op →ₗ[ℂ] ℂ) :
    f (m.represent f) = ((∑ i, ‖f (m.E i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [represent,map_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- A finite sum of squared coefficients is independent of the normalized basis. -/
theorem sum_norm_sq (n : TraceBasis R J) (f : Op →ₗ[ℂ] ℂ) :
    (∑ i, ‖f (m.E i)‖ ^ 2) = ∑ j, ‖f (n.E j)‖ ^ 2 := by
  have h := normalizedTrace_star R (star (m.represent f) * n.represent f)
  rw [star_mul,star_star,n.represent_eval f (m.represent_mem f),
    m.represent_eval f (n.represent_mem f), m.represent_norm,n.represent_norm] at h
  apply Complex.ofReal_injective
  simpa only [Complex.star_def,Complex.conj_ofReal] using h

end TraceBasis
end Onsiteability
