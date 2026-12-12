import Onsiteability.ParityBalance

/-!
# The first even normalization gate at an index-one cut

The same enlarged-band unitary aligns both graded support algebras.
Its only extra geometric inputs are two disjoint ancillary regions,
each containing at least one mode.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {S I V W A B K J L R O P : Region} {u : U}

theorem right_forced (h : C ⊔ D = localAlg S) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (e : S = V ⊔ W) (vw : Disjoint V W)
    (hu : LocalEven S u) (hf : image u C = localAlg V) :
    image u D = localAlg W := by
  have hf' : image u C ⊔ image u D = localAlg S := by
    rw [← image_sup,h,image_inner hu.1]
  have he := preserves_even hu.2
  rw [← (mutual_relative hf' (he.graded hc) (he.graded hd) (he.pair hs)).2,
    hf,e,sup_comm V W,local_relative vw.symm]

theorem align_pair (h : C ⊔ D = localAlg I) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (i : I = V ⊔ W) (vw : Disjoint V W)
    (f : localAlg V ≃⋆ₐ[ℂ] C) (g : localAlg W ≃⋆ₐ[ℂ] D)
    (ia : Disjoint I A) (ib : Disjoint (I ⊔ A) B) (a : A.1.Nonempty) (b : B.1.Nonempty) :
    ∃ z : U, LocalEven (I ⊔ A ⊔ B) z ∧
      image z (C ⊔ localAlg A) = localAlg (V ⊔ A) ∧
      image z (D ⊔ localAlg B) = localAlg (W ⊔ B) := by
  obtain ⟨w,hw,ew⟩ := ordinary_image h hd hs i vw f g
  have c : C ≤ localAlg I := le_sup_left.trans h.le
  have v := localAlg_mono (show V ≤ I from le_sup_left.trans i.ge)
  obtain ⟨p,hp⟩ := has_internal c hc f
  obtain ⟨z,hz,ez⟩ := stabilize_alignment ia ib a b c v hc (graded_local V)
    hp (local_parity V) hw ew
  rw [local_sup] at ez
  have ab := ib.mono_left (show A ≤ I ⊔ A from le_sup_right)
  have iab : Disjoint I (A ⊔ B) := disjoint_sup_right.mpr ⟨ia,ib.mono_left le_sup_left⟩
  have s := combine_pair iab h (local_sup A B) hc hd (graded_local A) (graded_local B)
    hs (local_pair ab)
  have cov : C ⊔ localAlg A ⊔ (D ⊔ localAlg B) = localAlg (I ⊔ A ⊔ B) := by
    rw [sup_sup_sup_comm,h,local_sup,local_sup,sup_assoc]
  have e : I ⊔ A ⊔ B = V ⊔ A ⊔ (W ⊔ B) := by rw [sup_sup_sup_comm V A W B,← i,sup_assoc]
  have vi : V ≤ I := le_sup_left.trans i.ge
  have wi : W ≤ I := le_sup_right.trans i.ge
  have dis : Disjoint (V ⊔ A) (W ⊔ B) :=
    disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨vw,iab.mono vi le_sup_right⟩,
      disjoint_sup_right.mpr ⟨ia.symm.mono_right wi,ab⟩⟩
  exact ⟨z,hz,ez,right_forced cov (hc.sup (graded_local A)) (hd.sup (graded_local B)) s e dis hz ez⟩

/-- The gate is produced from the original index test, using the exact
window hypotheses of Cut.index_one_iff on both sides. -/
theorem index_one_gate (hu : u.val ∈ localAlg S)
    (h : Window u⁻¹ S K J I W L R O P) (k : Window u⁻¹ S J K I V R L P O)
    (i : I = V ⊔ W) (d : Disjoint V W) (one : IndexOneAt S K J u)
    (ia : Disjoint I A) (ib : Disjoint (I ⊔ A) B) (a : A.1.Nonempty) (b : B.1.Nonempty) :
    ∃ z : U, LocalEven (I ⊔ A ⊔ B) z ∧
      image z (edge u⁻¹ L I O ⊔ localAlg A) = localAlg (V ⊔ A) ∧
      image z (edge u⁻¹ R I P ⊔ localAlg B) = localAlg (W ⊔ B) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := index_one_blocks hu h k i d one
  have e := h.band
  exact align_pair e.generate (edge_graded e.preserves L I O) (edge_graded e.preserves R I P)
    e.pair i d f.symm g.symm ia ib a b

end Onsiteability.Cut
