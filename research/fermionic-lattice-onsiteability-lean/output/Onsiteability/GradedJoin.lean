import Onsiteability.CutCommutant

/-!
# Graded commutation, joins and the mixed local net

These are operations on the given star subalgebras, including all odd
matrix entries of every region.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D E F : Algebra} {R S : Region}

theorem Graded.inf (hc : Graded C) (hd : Graded D) : Graded (C ⊓ D) :=
  fun X hx ↦ ⟨hc X hx.1,hd X hx.2⟩

theorem Graded.sup (hc : Graded C) (hd : Graded D) : Graded (C ⊔ D) := by
  have e : C ⊔ D = StarAlgebra.adjoin ℂ ((C : Set Op) ∪ (D : Set Op)) := by
    refine le_antisymm (le_adjoin C D) (StarAlgebra.adjoin_le ?_)
    rintro X (hx|hx)
    · exact (show C ≤ C ⊔ D from le_sup_left) hx
    · exact (show D ≤ C ⊔ D from le_sup_right) hx
  rw [e]
  apply graded_adjoin
  rintro X (hx|hx)
  · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl (hc X hx))
  · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr (hd X hx))

theorem Supercommute.mono (h : Supercommute C D) (he : E ≤ C) (hf : F ≤ D) :
    Supercommute E F := fun Y hy X hx ↦ h Y (hf hy) X (he hx)

theorem Supercommute.sup (h : Supercommute C D) (h' : Supercommute E D) :
    Supercommute (C ⊔ E) D := by
  intro Y hy X hx
  constructor
  · intro he
    suffices Crosses (StarAlgEquiv.refl ℂ Op) Y X from this.1
    apply crosses_adjoin _ _ _ (le_adjoin C E hx)
    rintro Z (hz | hz)
    · exact Crosses.of_commute _ ((h Y hy Z hz).1 he) ((h Y hy _ (star_mem hz)).1 he)
    · exact Crosses.of_commute _ ((h' Y hy Z hz).1 he) ((h' Y hy _ (star_mem hz)).1 he)
  · intro ho
    suffices Crosses grade Y X from this.1
    apply crosses_adjoin _ _ _ (le_adjoin C E hx)
    rintro Z (hz | hz)
    · exact ⟨(h Y hy Z hz).2 ho,(h Y hy _ (star_mem hz)).2 ho⟩
    · exact ⟨(h' Y hy Z hz).2 ho,(h' Y hy _ (star_mem hz)).2 ho⟩

theorem to_relative (h : Supercommute C D) (hr : C ≤ localAlg R) : C ≤ relative R D :=
  fun X hx ↦ mem_relative.mpr ⟨hr hx,fun Y hy ↦ h Y hy X hx⟩

theorem local_sup (R S : Region) : localAlg R ⊔ localAlg S = localAlg (R ⊔ S) := by
  refine le_antisymm (sup_le (localAlg_mono le_sup_left) (localAlg_mono le_sup_right))
    (StarAlgebra.adjoin_le ?_)
  have l := show localAlg R ≤ localAlg R ⊔ localAlg S from le_sup_left
  have r := show localAlg S ≤ localAlg R ⊔ localAlg S from le_sup_right
  rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,i,j,rfl⟩)
  · rcases Finset.mem_union.mp (show x ∈ R.1 ∪ S.1 from hx) with h | h
    · exact l (create_mem h)
    · exact r (create_mem h)
  · rcases Finset.mem_union.mp (show x ∈ R.2 ∪ S.2 from hx) with h | h
    · exact l (spin_mem h i j)
    · exact r (spin_mem h i j)

theorem local_pair (h : Disjoint R S) : Supercommute (localAlg R) (localAlg S) := by
  have hd := Prod.disjoint_iff.mp h
  apply supercommute_adjoin (R := R) (fun _ hx ↦ StarAlgebra.subset_adjoin ℂ (generator R) hx)
  rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,i,j,rfl⟩) Y hy
  · have hm := (create_crosses (Finset.disjoint_left.mp hd.1 hx) hy).1
    constructor
    · intro he
      rw [show grade Y = _ from he] at hm
      exact hm.symm
    · intro ho
      rw [show grade Y = _ from ho,neg_mul] at hm
      rw [grade_create,neg_mul,hm,neg_neg]
  · have hm := (spin_crosses (Finset.disjoint_left.mp hd.2 hx) i j hy).1
    change spin x i j * Y = Y * spin x i j at hm
    exact ⟨fun _ ↦ hm.symm,fun _ ↦ by rw [grade_spin,hm]⟩

theorem local_relative (h : Disjoint R S) :
    relative (R ⊔ S) (localAlg S) = localAlg R :=
  relative_eq (local_sup R S) (graded_local R) (graded_local S) (local_pair h)

end Onsiteability.Cut
