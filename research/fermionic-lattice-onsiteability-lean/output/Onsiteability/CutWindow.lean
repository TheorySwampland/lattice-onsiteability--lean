import Onsiteability.ObservedOverlap

/-!
# Reducing a measured overlap to the common band

K is the moving input window and J the fixed output window. W is the
portion of J in the common band I. All regions needed for the trace are
inside S. The remote band and middle belong to the same Segment for K.
-/

noncomputable section
namespace Onsiteability.Cut

variable {u : U} {S K J I W L R O P : Region}

/-- Geometric and light-cone data for one side of the common cut.
The fixed window J consists of W and a remote part Z. -/
def Window (u : U) (S K J I W L R O P : Region) : Prop :=
  K ≤ S ∧ I ≤ S ∧ W ≤ I ∧
    ∃ M F A H U₀ T Z : Region,
      Segment u K M F A H U₀ T R L I P O ∧
      J = W ⊔ Z ∧ Disjoint I Z ∧ Disjoint (I ⊔ Z) (H ⊔ M) ∧ Z ≤ S ∧ H ⊔ M ≤ S

theorem Window.band (h : Window u S K J I W L R O P) : Band u L R I O P := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,f,_⟩ := h
  exact f.last.symm

theorem Window.reduce (hu : (u⁻¹).val ∈ localAlg S)
    (h : Window u⁻¹ S K J I W L R O P)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : DualBasis I (edge u⁻¹ L I O) ι) (q : DualBasis I (localAlg W) κ) :
    (normalizedOverlapSq S K J u 1 : ℂ) = p.overlap q := by
  obtain ⟨ks,i,w,M,F,A,H,U₀,T,Z,f,j,iz,d,z,r⟩ := h
  have js : J ≤ S := j.le.trans (sup_le (w.trans i) z)
  have j' : localAlg J ≤ localAlg (I ⊔ Z) :=
    localAlg_mono (j.le.trans (sup_le_sup w le_rfl))
  have hs : edge u⁻¹ A H T ⊔ localAlg M ≤ localAlg (H ⊔ M) :=
    (sup_le_sup (edge_le ..) le_rfl).trans (local_sup H M).le
  have he : image u⁻¹ (localAlg K) =
      edge u⁻¹ L I O ⊔ (edge u⁻¹ A H T ⊔ localAlg M) := by
    rw [f.interval,sup_comm (edge _ A _ _) (edge _ L _ _),sup_assoc]
  have h₁ := edge_graded f.first.preserves L I O
  have h₂ := (edge_graded f.first.preserves A H T).sup (graded_local M)
  let a := TraceBasis.standard K
  let b := TraceBasis.standard J
  have c := (edge_le u⁻¹ L I O).trans (localAlg_mono (show I ≤ I ⊔ Z from le_sup_left))
  rw [← a.measured b ks js hu]
  have hleft := DualBasis.drop_left (p.enlarge i) (b.paired js) (a.moved ks hu)
    he (sup_le i z) r d c j' hs h₁ h₂
  have hright := DualBasis.drop_right (q.enlarge i) (p.enlarge i) (b.paired js)
    ((congrArg localAlg j).trans (local_sup W Z).symm) i z iz (localAlg_mono w) (edge_le ..) le_rfl
    (graded_local W) (graded_local Z)
  exact hleft.trans (hright.trans (p.enlarge_overlap q i))

end Onsiteability.Cut
