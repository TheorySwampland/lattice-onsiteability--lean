import Onsiteability.TableMap
import Onsiteability.QuarterTurn

/-!
# Ordinary alignment of the left support algebra

The right factor undergoes the quarter turn on both sides. This leaves us
with two ordinary, commuting tensor tables of the full physical dimension.
Their intertwiner aligns the left factor without any parity assertion.
-/

noncomputable section
namespace Onsiteability.Cut

open scoped Classical
variable {C D : Algebra} {R V W : Region}

namespace Table
variable {I : Type} [Fintype I] (p : Table R I)

def rotate : Table R I where
  E i j := conjugate (turnUnitary R) (p.E i j)
  mem i j := acts_inside (turn_mem R) le_rfl _ (p.mem i j)
  adj i j := by rw [← map_star,p.adj]
  mul i j k l := by rw [← map_mul,p.mul]; split <;> simp
  total := by rw [← map_sum,p.total,map_one]

end Table

theorem ordinary_pair (c : C ≤ localAlg R) (d : D ≤ localAlg R)
    (hd : Graded D) (hs : Supercommute C D) {X Y : Op} (hx : X ∈ C) (hy : Y ∈ D) :
    Commute X (conjugate (turnUnitary R) Y) := by
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split d hd hy
  rw [map_add,turn_even (d he) hE,turn_odd (d ho) hO]
  apply ((hs _ he _ hx).1 hE).symm.add_right
  have h := (hs O ho X hx).2 hO
  rw [Commute,SemiconjBy,mul_smul_comm,smul_mul_assoc,← mul_assoc,pass_parity (c hx),
    mul_assoc,← h,mul_assoc]

theorem tables_commute (c : C ≤ localAlg R) (d : D ≤ localAlg R)
    (hd : Graded D) (hs : Supercommute C D)
    (f : localAlg V ≃⋆ₐ[ℂ] C) (g : localAlg W ≃⋆ₐ[ℂ] D) :
    ∀ i j a b, Commute ((table c f).E i j) ((table d g).rotate.E a b) :=
  fun i j a b ↦ ordinary_pair c d hd hs (table_mem c f i j) (table_mem d g a b)

theorem ordinary_align (h : C ⊔ D = localAlg R) (hd : Graded D) (hs : Supercommute C D)
    (e : R = V ⊔ W) (vw : Disjoint V W)
    (f : localAlg V ≃⋆ₐ[ℂ] C) (g : localAlg W ≃⋆ₐ[ℂ] D) :
    ∃ w : U, w.val ∈ localAlg R ∧ ∀ X : localAlg V, conjugate w (f X).val = X.val := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  have v := localAlg_mono (show V ≤ R from le_sup_left.trans e.ge)
  have t := localAlg_mono (show W ≤ R from le_sup_right.trans e.ge)
  let i := StarAlgEquiv.refl ℂ (localAlg V)
  let j := StarAlgEquiv.refl ℂ (localAlg W)
  have a := tables_commute c d hd hs f g
  have b := tables_commute v t (graded_local W) (local_pair vw) i j
  have sz : Fintype.card (Label V × Label W) = states R := by
    rw [Fintype.card_prod,e,states_sup vw]
    rfl
  let p := (table c f).tensor (table d g).rotate a
  let q := (table v i).tensor (table t j).rotate b
  obtain ⟨w,hw,hm⟩ := p.conjugator q sz
  have k := Table.tensor_left (table c f) (table v i) (table d g).rotate
    (table t j).rotate a b hm
  exact ⟨w,hw,table_action c v f i k⟩

theorem ordinary_image (h : C ⊔ D = localAlg R) (hd : Graded D) (hs : Supercommute C D)
    (e : R = V ⊔ W) (vw : Disjoint V W)
    (f : localAlg V ≃⋆ₐ[ℂ] C) (g : localAlg W ≃⋆ₐ[ℂ] D) :
    ∃ w : U, w.val ∈ localAlg R ∧ image w C = localAlg V := by
  obtain ⟨w,hw,he⟩ := ordinary_align h hd hs e vw f g
  refine ⟨w,hw,?_⟩
  ext X
  rw [mem_image]
  constructor
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨Z,hz⟩ := f.surjective ⟨Y,hy⟩
    have e' : (f Z).val = Y := congrArg Subtype.val hz
    rw [← e',he Z]
    exact Z.property
  · intro hx
    exact ⟨_,(f ⟨X,hx⟩).property,he ⟨X,hx⟩⟩

end Onsiteability.Cut
