import Onsiteability.SingleCut

/-!
# Reading an interval image from its exterior

Recovering the graded commutant requires inverse propagation only on the
output window. The two remote parts of the input can act arbitrarily far
away as long as the stated inclusions hold.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D A B : Algebra} {I J K S H E T : Region} {u : U}

theorem Supercommute.sup_right (a : Supercommute C A) (b : Supercommute C B)
    (ha : Graded A) (hb : Graded B) (hc : Graded C)
    (i : A ≤ localAlg I) (j : B ≤ localAlg J) (k : C ≤ localAlg K) :
    Supercommute C (A ⊔ B) :=
  ((a.symm i ha).sup (b.symm j hb)).symm k hc

theorem combine_pair (ij : Disjoint I J) (h : A ⊔ B = localAlg I)
    (g : C ⊔ D = localAlg J) (ha : Graded A) (hb : Graded B)
    (hc : Graded C) (hd : Graded D) (ab : Supercommute A B) (cd : Supercommute C D) :
    Supercommute (A ⊔ C) (B ⊔ D) := by
  have a : A ≤ localAlg I := le_sup_left.trans h.le
  have b : B ≤ localAlg I := le_sup_right.trans h.le
  have c : C ≤ localAlg J := le_sup_left.trans g.le
  have d : D ≤ localAlg J := le_sup_right.trans g.le
  exact (ab.sup_right ((local_pair ij).mono a d) hb hd ha b d a).sup
    (((local_pair ij.symm).mono c b).sup_right cd hb hd hc b d c)

theorem exterior (hu : Preserves u) (ks : Disjoint K S) (he : Disjoint H E)
    (front : Carries u K H) (back : Carries u⁻¹ H (K ⊔ S))
    (w : C ≤ localAlg H) (hc : Graded C)
    (hw : C ⊔ localAlg E = image u (localAlg S) ⊔ localAlg E) :
    image u (localAlg K) = relative H C := by
  let U₀ := image u (localAlg K)
  let V := image u (localAlg S)
  have a : U₀ ≤ localAlg H := image_le front
  have ha : Graded U₀ := hu.graded (graded_local K)
  have hv : Graded V := hu.graded (graded_local S)
  have v : V ≤ localAlg (H ⊔ E) := by
    have h : V ≤ C ⊔ localAlg E := by rw [hw]; exact le_sup_left
    exact h.trans ((sup_le_sup w le_rfl).trans (local_sup H E).le)
  have h : localAlg H ≤ U₀ ⊔ V := by
    unfold U₀ V
    rw [← image_sup,local_sup]
    exact le_image back
  have c : C ≤ V ⊔ localAlg E := le_sup_left.trans hw.le
  have sc : Supercommute U₀ C :=
    ((hu.pair (local_pair ks)).sup_right ((local_pair he).mono a le_rfl)
      hv (graded_local E) ha v le_rfl a).mono le_rfl c
  have gen : U₀ ⊔ C = localAlg H := by
    have t : U₀ ⊔ C ≤ localAlg H := sup_le a w
    have e := intersection (local_sup H E) (graded_local H) (graded_local E)
      (local_pair he) t (ha.sup hc)
    have ht : localAlg H ≤ (U₀ ⊔ C) ⊔ localAlg E := by
      rw [sup_assoc,hw]
      exact h.trans (sup_le_sup_left le_sup_left _)
    exact le_antisymm t ((le_inf ht le_rfl).trans e.le)
  exact (relative_eq gen ha hc sc).symm

end Onsiteability.Cut
