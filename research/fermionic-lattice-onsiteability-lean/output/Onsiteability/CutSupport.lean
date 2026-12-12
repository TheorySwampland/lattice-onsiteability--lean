import Onsiteability.Intermediate

/-!
# Support algebra in a fixed interior and its disjoint exterior

An intrinsic formula for extracting all interior coefficients of an image.
The minimality test quantifies over graded subalgebras of the interior.
-/

noncomputable section
namespace Onsiteability.Cut

variable {I O P : Region} {M N A : Algebra}

/-- Interior I, exterior O. -/
def support (I O : Region) (M : Algebra) : Algebra :=
  (M ⊔ localAlg O) ⊓ localAlg I

theorem support_le (I O : Region) (M : Algebra) : support I O M ≤ localAlg I :=
  inf_le_right

theorem support_graded (I O : Region) (hm : Graded M) : Graded (support I O M) :=
  (hm.sup (graded_local O)).inf (graded_local I)

theorem support_mono (I O : Region) (h : M ≤ N) : support I O M ≤ support I O N :=
  inf_le_inf (sup_le_sup_right h _) le_rfl

theorem support_join (h : Disjoint I O) (hm : Graded M) (m : M ≤ localAlg (I ⊔ O)) :
    support I O M ⊔ localAlg O = M ⊔ localAlg O :=
  intermediate (local_sup I O) (graded_local I) (graded_local O) (local_pair h)
    le_sup_right (sup_le m (localAlg_mono le_sup_right)) (hm.sup (graded_local O))

theorem contained (h : Disjoint I O) (hm : Graded M) (m : M ≤ localAlg (I ⊔ O)) :
    M ≤ support I O M ⊔ localAlg O := by
  rw [support_join h hm m]
  exact le_sup_left

theorem support_minimal (h : Disjoint I O) (a : A ≤ localAlg I) (ha : Graded A)
    (hm : M ≤ A ⊔ localAlg O) : support I O M ≤ A := by
  have e := intersection (local_sup I O) (graded_local I) (graded_local O) (local_pair h) a ha
  exact (inf_le_inf (sup_le hm le_sup_right) (le_refl (localAlg I))).trans e.le

theorem support_iff (h : Disjoint I O) (hm : Graded M) (m : M ≤ localAlg (I ⊔ O))
    (a : A ≤ localAlg I) (ha : Graded A) :
    support I O M ≤ A ↔ M ≤ A ⊔ localAlg O :=
  ⟨fun h' ↦ (contained h hm m).trans (sup_le_sup_right h' _),support_minimal h a ha⟩

theorem support_exterior (h : Disjoint I O) (h' : Disjoint I P) (op : O ≤ P)
    (hm : Graded M) (m : M ≤ localAlg (I ⊔ O)) : support I P M = support I O M := by
  refine le_antisymm (support_minimal h' (support_le ..) (support_graded I O hm)
    ((contained h hm m).trans (sup_le_sup_left (localAlg_mono op) _))) ?_
  exact inf_le_inf (sup_le_sup_left (localAlg_mono op) M) le_rfl

end Onsiteability.Cut
