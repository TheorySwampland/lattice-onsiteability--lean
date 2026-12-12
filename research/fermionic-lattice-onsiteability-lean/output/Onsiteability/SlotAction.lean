import Onsiteability.TwoLabels

/-! # Restriction to both label columns and the original rotation sign -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture SignWord

variable {G B I J : Type} [Group G] [Group B] [Fintype B] [Fintype I] [Fintype J]
  {e : Extension G B} {s : Section e} {L D : ℕ} {c : Cell} {Q : G →* U}
  (p : Letters e L I) (y : SlotReadout s L Q J)

namespace SlotReadout
variable {V T : G →* U}
  (k : Onsite e ((torus L).sup (RegularNet.slot B 2)) Q)
  (m : ∀ g, LocalEven ((torus L).sup (enlarged c D)) (V g))
  (a : ∀ g, T g = V g * Q g)
include k m a

omit m in
theorem split (g : G) : T g * p.action g = (V g * p.action g) * Q g := by
  have h := (k.1 g).commute (p.genuine.1 g) (Prod.disjoint_iff.mp (slot_label_sep L B).symm)
  rw [a,mul_assoc,h.eq,mul_assoc]

omit k a in
theorem quiet (g : G) {X : Op} (l : X ∈ localAlg ((torus L).sup (RegularNet.slot B 2))) :
    Commute (V g * p.action g).val X :=
  (commute_external (Prod.disjoint_iff.mp (fresh_regions c D B _ _)) (m g).1 (m g).2 l).mul_left
    (commute_external (Prod.disjoint_iff.mp (slot_label_sep L B)) (p.genuine.1 g).1 (p.genuine.1 g).2 l)

theorem move_both (g : G) (i : I × J) (j : I)
    (v : p.joint.P j * ((T g * p.action g).val * p.joint.P i.1) =
      (T g * p.action g).val * p.joint.P i.1) :
    ∃ l, (∀ x ∈ torus L, y.read l x = e.rightHom g * y.read i.2 x) ∧
      (dualRead p y c D).P (j,l) * ((T g * p.action g).val * (dualRead p y c D).P i) =
        (T g * p.action g).val * (dualRead p y c D).P i := by
  obtain ⟨l,t,z⟩ := y.move g i.2
  refine ⟨l,t,joint_target v ?_ (p.joint.commute y.joint (label_sep L B) _ _)⟩
  have u := quiet p m g (localAlg_mono (labels_le B L) (y.joint.mem l))
  rw [split p k a]
  change y.joint.P l * ((V g * p.action g).val * (Q g).val * y.joint.P i.2) = _
  rw [mul_assoc,← mul_assoc (y.joint.P l),u.symm.eq,mul_assoc,z,← mul_assoc]
  rfl

theorem rotation (g : B) (i : I × J) (x : Site) (hx : x ∈ torus L) :
    Rotates ((dualRead p y c D).P i) (T (lift s g) * p.action (lift s g))
      (majorana (RegularNet.mode 2 x)) (coeff (omega s) g (y.read i.2 x)) := by
  have u := Finset.le_sup (f := RegularNet.slot B 2) hx
  have l := majorana_mem (x := RegularNet.mode 2 x) (u.1 (Finset.mem_singleton_self _))
  have b := slot_label_sep L B
  have h := commute_external (Prod.disjoint_iff.mp b.symm)
    (k.1 (lift s g)).1 (k.1 _).2 (p.joint.mem i.1)
  have t := commute_external (Prod.disjoint_iff.mp b) (p.joint.mem i.1) (p.joint.even _) l
  rw [split p k a]
  exact Pack.multiply_mode h t.symm (quiet p m _ l) (y.spin g i.2 x hx)

end SlotReadout
end Onsiteability.Face
