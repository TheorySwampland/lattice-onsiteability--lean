import Onsiteability.TableUnitary

/-! # Transport of a standard patch basis by a star isomorphism -/

noncomputable section
namespace Onsiteability.Cut
open scoped Classical

variable {R V : Region} {C D : Algebra}

def standardChart (V : Region) : Chart V (Label V) := ⟨Equiv.refl _⟩

def standardEntry (V : Region) (i j : Label V) : localAlg V :=
  ⟨(standardChart V).E i j,(standardChart V).mem i j⟩

theorem standard_mul (V : Region) (i j k l : Label V) :
    standardEntry V i j * standardEntry V k l =
    if j = k then standardEntry V i l else 0 := by
  apply Subtype.ext
  split
  · next h => exact ((standardChart V).mul i j k l).trans (ite_eq_left h)
  · next h => exact ((standardChart V).mul i j k l).trans (ite_eq_right h)

theorem standard_total (V : Region) : ∑ i, standardEntry V i i = 1 := by
  apply (localAlg V).subtype_injective
  rw [map_sum,map_one]
  exact (standardChart V).total

theorem standard_expand (X : localAlg V) :
    ∃ z : Label V → Label V → ℂ, X = ∑ i, ∑ j, z i j • standardEntry V i j := by
  obtain ⟨z,hz⟩ := (standardChart V).expand X.property
  refine ⟨z,?_⟩
  apply (localAlg V).subtype_injective
  simp only [map_sum]
  exact hz

def table (c : C ≤ localAlg R) (f : localAlg V ≃⋆ₐ[ℂ] C) : Table R (Label V) where
  E i j := C.subtype (f (standardEntry V i j))
  mem i j := c (f (standardEntry V i j)).property
  adj i j := by
    have e : star (standardEntry V i j) = standardEntry V j i :=
      Subtype.ext ((standardChart V).adj i j)
    rw [← map_star,← map_star,e]
  mul i j k l := by
    rw [← map_mul,← map_mul,standard_mul]
    split <;> simp
  total := by rw [← map_sum,← map_sum,standard_total,map_one,map_one]

theorem table_mem (c : C ≤ localAlg R) (f : localAlg V ≃⋆ₐ[ℂ] C) (i j : Label V) :
    (table c f).E i j ∈ C := (f (standardEntry V i j)).property

theorem table_action (c : C ≤ localAlg R) (d : D ≤ localAlg R)
    (f : localAlg V ≃⋆ₐ[ℂ] C) (g : localAlg V ≃⋆ₐ[ℂ] D) {u : U}
    (h : ∀ i j, conjugate u ((table c f).E i j) = (table d g).E i j)
    (X : localAlg V) : conjugate u (f X).val = (g X).val := by
  obtain ⟨z,hz⟩ := standard_expand X
  change conjugate u (C.subtype (f X)) = D.subtype (g X)
  rw [hz]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (z i j • ·) (h i j)

theorem inner (f : localAlg R ≃⋆ₐ[ℂ] localAlg R) :
    ∃ u : U, u.val ∈ localAlg R ∧ ∀ X : localAlg R, conjugate u X.val = (f X).val := by
  let id₀ := StarAlgEquiv.refl ℂ (localAlg R)
  obtain ⟨u,hu,h⟩ := (table le_rfl id₀).conjugator (table le_rfl f) rfl
  exact ⟨u,hu,table_action le_rfl le_rfl id₀ f h⟩

end Onsiteability.Cut
