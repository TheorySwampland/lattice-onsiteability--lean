import Onsiteability.TraceProjection

/-!
# Paired bases for the normalized bilinear trace

A basis and its trace dual suffice for all finite sums below. For a
Hilbert-Schmidt orthonormal basis the dual family consists of the adjoints.
-/

noncomputable section
namespace Onsiteability.Cut

open scoped Classical

structure DualBasis (R : Region) (C : Algebra) (I : Type) [Fintype I] where
  E : I → Op
  F : I → Op
  left : ∀ i, E i ∈ C
  right : ∀ i, F i ∈ C
  dual : ∀ i j, normalizedTrace R (F i * E j) = if i = j then 1 else 0
  size : Fintype.card I = Module.finrank ℂ C
  ambient : C ≤ localAlg R

namespace DualBasis

variable {R : Region} {C : Algebra} {I : Type} [Fintype I]
  (p : DualBasis R C I)

omit [Fintype I] in
private theorem dual_coord {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) (i j : I) : b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

omit [Fintype I] in
theorem dual_family (h : C ≤ localAlg R) (b : Module.Basis I ℂ C) :
    ∃ f : I → C, ∀ i j, normalizedTrace R ((f i).val * (b j).val) =
      if i = j then 1 else 0 := by
  choose f hf using fun i ↦ (perfect h).2 (b.coord i)
  refine ⟨f,fun i j ↦ ?_⟩
  rw [normalizedTrace_mul_comm (h (f i).property) (h (b j).property)]
  exact (LinearMap.congr_fun (hf i) (b j)).trans (dual_coord b i j)

theorem exists_basis (h : C ≤ localAlg R) :
    Nonempty (DualBasis R C (Fin (Module.finrank ℂ C))) := by
  let _ := finite h
  let b := Module.finBasis ℂ C
  obtain ⟨f,hf⟩ := dual_family h b
  exact ⟨⟨fun i ↦ (b i).val,fun i ↦ (f i).val,fun i ↦ (b i).property,fun i ↦ (f i).property,
    hf,Fintype.card_fin _,h⟩⟩

def standard (h : C ≤ localAlg R) : DualBasis R C (Fin (Module.finrank ℂ C)) :=
  Classical.choice (exists_basis h)

theorem l (i : I) : p.E i ∈ localAlg R := p.ambient (p.left i)
theorem r (i : I) : p.F i ∈ localAlg R := p.ambient (p.right i)

def flip : DualBasis R C I where
  E := p.F
  F := p.E
  left := p.right
  right := p.left
  dual i j := by rw [normalizedTrace_mul_comm (p.l _) (p.r _),p.dual,@eq_comm _ j i]
  size := p.size
  ambient := p.ambient

def vec (i : I) : C := ⟨p.E i,p.left i⟩

theorem extract (z : I → ℂ) (i : I) :
    normalizedTrace R (p.F i * ∑ j, z j • p.E j) = z i := by
  rw [Finset.mul_sum,normalizedTrace_sum,Finset.sum_eq_single i,
    mul_smul_comm,normalizedTrace_smul,p.dual,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [mul_smul_comm,normalizedTrace_smul,p.dual,ite_eq_right (Ne.symm hj),mul_zero]
  · simp

theorem independent : LinearIndependent ℂ p.vec := by
  refine Fintype.linearIndependent_iff.mpr fun z hz i ↦ ?_
  have e := congrArg C.subtype hz
  rw [map_sum,map_zero] at e
  simp only [map_smul] at e
  change ∑ j, z j • p.E j = 0 at e
  rw [← p.extract z i,e,mul_zero,normalizedTrace,patchTrace_zero,zero_div]

theorem expand {X : Op} (hx : X ∈ C) : ∑ i, normalizedTrace R (p.F i * X) • p.E i = X := by
  let _ := finite p.ambient
  let b := basisOfLinearIndependentOfCardEqFinrank' p.vec p.independent p.size
  let x : C := ⟨X,hx⟩
  have h := congrArg C.subtype (b.sum_repr x)
  rw [map_sum] at h
  have hb : ∀ i, C.subtype (b i) = p.E i := fun i ↦ by
    simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  simp only [map_smul,hb] at h
  change ∑ i, b.repr x i • p.E i = X at h
  conv_lhs => enter [2,i,1]; rw [← h,p.extract]
  exact h

theorem expand_right {X : Op} (hx : X ∈ C) :
    ∑ i, normalizedTrace R (X * p.E i) • p.F i = X := by
  have h := p.flip.expand hx
  change ∑ i, normalizedTrace R (p.E i * X) • p.F i = X at h
  simp_rw [normalizedTrace_mul_comm (p.l _) (p.ambient hx)] at h
  exact h

end DualBasis
end Onsiteability.Cut
