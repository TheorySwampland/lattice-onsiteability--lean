import Onsiteability.SlotReadout
import Onsiteability.JointColumn

/-! # Refining a phase column after entangling the auxiliary slot -/

noncomputable section
namespace Onsiteability
open SignWord

theorem OnColumn.restrict {P : Op} {u v : U} (h : OnColumn P u v) (Q : Op) :
    OnColumn (P*Q) u v := by
  change u.val * (P*Q) = v.val * (P*Q)
  rw [← mul_assoc,← mul_assoc v.val,h]

theorem joint_target {P Q R S V : Op} (h : R * (V*P) = V*P) (k : S * (V*Q) = V*Q)
    (d : Commute P Q) : (R*S) * (V * (P*Q)) = V * (P*Q) := by
  rw [mul_assoc R,d.eq,← mul_assoc V,← mul_assoc S,k,mul_assoc V,d.symm.eq,
    ← mul_assoc V,← mul_assoc R,h]

namespace Face
open Density.Texture

variable {G B I J : Type} [Group G] [Group B] [Fintype B] [Fintype I] [Fintype J]
  {e : Extension G B} {s : Section e} {L D : ℕ} {c : Cell} {Q : G →* U}
  (p : Letters e L I) (y : SlotReadout s L Q J)

theorem slot_label_sep (L : ℕ) (B : Type) :
    Disjoint ((torus L).sup (register B)) ((torus L).sup (RegularNet.slot B 2)) := by
  refine Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦ ?_
  rw [register_device,RegularNet.asDevice]
  exact Device.disjoint _ _ (Or.inr (by decide))

theorem label_sep (L : ℕ) (B : Type) :
    Disjoint ((torus L).sup (register B)) ((torus L).sup (Pack.labelNet (Nat.card B))) :=
  (slot_label_sep L B).mono_right (labels_le B L)

def dualRead (c : Cell) (D : ℕ) : Resolution ((torus L).sup (recorded c D B)) (I × J) :=
  (p.joint.joint y.joint (label_sep L B)).promote
    (sup_le (Finset.sup_mono_fun (fun _ _ ↦ le_sup_right)) ((labels_le B L).trans
      (Finset.sup_mono_fun (fun _ _ ↦ le_trans le_sup_right le_sup_left))))

theorem dualRead_eq (c : Cell) (D : ℕ) (i : I × J) :
    (dualRead p y c D).P i = p.joint.P i.1 * y.joint.P i.2 := rfl

theorem dualRead_test (c : Cell) (D : ℕ) (i j : I × J) {x z : Site} {H : Finset Site}
    (m : H ⊆ torus L)
    (b : (x ∈ H ∧ p.read i.1 x ≠ p.read j.1 x) ∨
         (z ∈ H ∧ y.read i.2 z ≠ y.read j.2 z)) :
    ∃ Z ∈ localAlg (H.sup (recorded c D B)), IsEven Z ∧
      (dualRead p y c D).P i * Z = (dualRead p y c D).P i ∧ Z * (dualRead p y c D).P j = 0 := by
  have u := p.joint.commute y.joint (label_sep L B)
  simp only [dualRead_eq]
  rcases b with ⟨h,w⟩|⟨h,w⟩
  · obtain ⟨Z,a,t,l,k⟩ := p.distinguish _ _ (m h) w
    refine ⟨Z,localAlg_mono (Finset.le_sup_of_le h le_sup_right) a,t,?_,?_⟩
    · rw [(u i.1 i.2).eq,mul_assoc,l]
    · rw [← mul_assoc,k,zero_mul]
  obtain ⟨Z,a,t,l,k⟩ := y.test _ _ _ (m h) w
  refine ⟨Z,localAlg_mono (Finset.le_sup_of_le h
    ((label_le B z).trans (le_trans le_sup_right le_sup_left))) a,t,?_,?_⟩
  · rw [mul_assoc,l]
  · rw [(u j.1 j.2).eq,← mul_assoc,k,zero_mul]

end Face
end Onsiteability
