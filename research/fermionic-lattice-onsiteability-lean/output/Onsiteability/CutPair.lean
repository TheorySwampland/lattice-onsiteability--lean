import Onsiteability.CutSupport

/-!
# Two images meeting on a band

M and N can extend to opposite sides of the band I. Forward propagation
supplies the two support inclusions. Inverse propagation supplies the
single coverage inclusion. These imply all factor conditions on the band.
-/

noncomputable section
namespace Onsiteability.Cut

variable {I O P : Region} {M N : Algebra}
  (io : Disjoint I O) (ip : Disjoint I P) (op : Disjoint O P)
  (hm : Graded M) (hn : Graded N)
  (m : M ≤ localAlg (I ⊔ O)) (n : N ≤ localAlg (I ⊔ P))

include io ip op hm hn m n in
theorem support_pair (hs : Supercommute M N) :
    Supercommute (support I O M) (support I P N) := by
  have c : M ⊔ localAlg O ≤ localAlg (I ⊔ O) := sup_le m (localAlg_mono le_sup_right)
  have s := hs.sup ((local_pair (disjoint_sup_right.mpr ⟨io.symm,op⟩)).mono le_rfl n)
  have t := (local_pair (disjoint_sup_left.mpr ⟨ip,op⟩)).mono c le_rfl
  have q := (s.symm n hn).sup (t.symm le_rfl (graded_local P))
  exact (q.symm c (hm.sup (graded_local O))).mono inf_le_left inf_le_left

include io ip hm hn m n in
theorem support_generate (cover : localAlg I ≤ M ⊔ N) :
    support I O M ⊔ support I P N = localAlg I := by
  let A := support I O M ⊔ support I P N
  have a : A ≤ localAlg I := sup_le (support_le ..) (support_le ..)
  have ha : Graded A := (support_graded I O hm).sup (support_graded I P hn)
  have iop : Disjoint I (O ⊔ P) := disjoint_sup_right.mpr ⟨io,ip⟩
  have e : (A ⊔ localAlg (O ⊔ P)) ⊓ localAlg I = A :=
    intersection (local_sup ..) (graded_local _) (graded_local _) (local_pair iop) a ha
  have c : localAlg I ≤ A ⊔ localAlg (O ⊔ P) := by
    refine cover.trans (sup_le ((contained io hm m).trans ?_) ((contained ip hn n).trans ?_))
    · exact sup_le_sup le_sup_left (localAlg_mono le_sup_left)
    · exact sup_le_sup le_sup_right (localAlg_mono le_sup_right)
  exact le_antisymm a ((le_inf c le_rfl).trans e.le)

include io ip op hm hn m n in
theorem support_dimensions (hs : Supercommute M N) (cover : localAlg I ≤ M ⊔ N) :
    Module.finrank ℂ (support I O M) * Module.finrank ℂ (support I P N) = states I ^ 2 :=
  dimensions (support_generate io ip hm hn m n cover) (support_graded _ _ hm)
    (support_graded _ _ hn) (support_pair io ip op hm hn m n hs)

include io ip op hm hn m n in
theorem support_commutant (hs : Supercommute M N) (cover : localAlg I ≤ M ⊔ N) :
    relative I (support I P N) = support I O M ∧ relative I (support I O M) = support I P N :=
  mutual_relative (support_generate io ip hm hn m n cover) (support_graded _ _ hm)
    (support_graded _ _ hn) (support_pair io ip op hm hn m n hs)

end Onsiteability.Cut
