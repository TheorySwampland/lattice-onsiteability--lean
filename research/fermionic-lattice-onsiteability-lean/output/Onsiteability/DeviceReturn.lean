import Onsiteability.SingleDevice

/-! # Returning a circuit on the recorded torus to the statement's blocking -/

noncomputable section
namespace Onsiteability.Face
open Onsiteability.Face.Bundle

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {f : Family G} {L D r : ℕ} {A T : G → U} {C : Circuit}

theorem Bundle.turned (L D d : ℕ) (w : U) (v : Site → G →* U) (g : G) :
    (single L D d).product (Pack.turn w v) g = act w (onsiteProduct (torus L).toList v g) := by
  change _ = (MulAut.conj w) (((torus L).toList.map fun i ↦ v i g).prod)
  rw [map_list_prod,List.map_map]
  rfl

theorem Products.return_ad [Finite B] (h : Products e f D L A T) (p : 0 < D)
    (l : ∀ g, LocalEven ((torus L).sup f.cell.net) (f.op L g))
    (c : ValidCircuit (recorded f.cell D B) (torus L) L r C)
    (a : ∀ g, ∃ z : Angle, value C * A g * (value C)⁻¹ = phase z.toMul * T g) :
    OnsiteAdAt e f (max r (device D (Nat.card B)).dim) L := by
  obtain ⟨v,u,hv,hu,i,t⟩ := h
  obtain ⟨w,y,fixes,k⟩ := Bundle.global p B L f.cell
  let b := single L D (Nat.card B)
  have cv : ValidCircuit (b.net f.cell) (torus L) L r (recodeCircuit w C) :=
    c.change_slots y (fun x hx ↦ (k x hx).2.2)
  refine ⟨b,Pack.turn w v,Pack.turn w u,recodeCircuit w C,bounded _ _ _ (le_max_right ..),
    fun x hx ↦ ⟨(k x hx).1.onsite (hv x hx).1,(k x hx).1.reference (hv x hx).2,
      (k x hx).2.1.onsite (hu x hx).1⟩,cv.widen (le_max_left ..),fun g X _ ↦ ?_⟩
  have q : act w (f.op L g) = f.op L g := Subtype.ext (fixes _ (l g).1)
  have j : f.op L g * b.product (Pack.turn w v) g = act w (A g) := by
    rw [i,stabilized,act_mul,q,turned]
  obtain ⟨z,z'⟩ := a g
  have eq : act w (phase z.toMul) = phase z.toMul := by
    rw [act,(phase_central _ _).symm.eq,mul_inv_cancel_right]
  rw [j,recode_value,← act_mul,← Pentagon.act_inv,← act_mul,z',act_mul,eq,t,
    turned,conjugate_mul,conjugate_scalar]

end Onsiteability.Face
