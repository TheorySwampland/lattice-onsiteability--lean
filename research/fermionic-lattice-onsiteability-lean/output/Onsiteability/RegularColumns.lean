import Onsiteability.ProgramTail

/-!
# Keep the actual quotient labels on the translated regular slot

Its auxiliary complex mode can be used again after the four controls.
The controller need not preserve this additional readout.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Fintype B] {e : Extension G B} {s : Section e}

theorem Pack.LocalColumn.transfer {x y : Address} {R S : Region}
    {p : Resolution (∅,{x}) B} {q : Resolution (∅,{y}) B}
    {u : G →* U} {w : U} (h : LocalColumn s R u p)
    (a : ∀ b, conjugate w (p.P b) = q.P b)
    (t : ∀ i ∈ S.1, ∃ j ∈ R.1, conjugate w (majorana j).val = (majorana i).val) :
    LocalColumn s S ((MulAut.conj w).toMonoidHom.comp u) q := by
  constructor
  · intro g b
    change conjugate (act w (u g)) _ = _
    rw [← a,conjugate_act,← conjugate_mul w⁻¹,inv_mul_cancel,conjugate_one,h.1,a]
  intro i hi g b
  obtain ⟨j,hj,k⟩ := t i hi
  change conjugate ((act w (u (lift s g)))⁻¹) _ * _ = _
  rw [← k,← a b,← Pentagon.act_inv,conjugate_act,← conjugate_mul w⁻¹,inv_mul_cancel,
    conjugate_one,← map_mul,h.2 _ hj,map_mul,act_scale,map_mul]

namespace Face
open Relabel

def HasColumns (s : Section e) (q : Site → G →* U) : Prop :=
  ∀ i, ∃ p : Resolution (Pack.labelNet (Nat.card B) i) B,
    Pack.LocalColumn s (RegularNet.slot B 2 i) (q i) p

theorem regular_columns (s : Section e) (he : Central e) :
    ∃ q, RegularCopy e q ∧ HasColumns s q := by
  classical
  let z := RegularNet.label B 2
  let R : Region := ({RegularNet.mode 2 0},∅)
  have hz : z 0 ∉ R.2 := by simp [R]
  have hd : Fintype.card B = level (z 0) + 1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card B = Nat.card B - 1 + 1
    have := Nat.card_pos (α := B)
    omega
  let σ := Fintype.equivFinOfCardEq hd
  let v := regularRep s (labelFactor hz σ) he
  let p := fun x ↦ Pack.labelResolution (z := z x) σ
  have h : Onsite e (RegularNet.slot B 2 0) v := regularRep_onsite s he hz σ
  have r : Reference e (RegularNet.slot B 2 0) v := regularRep_reference s he hz σ
  have l : Pack.LocalColumn s (RegularNet.slot B 2 0) v (p 0) :=
    ⟨Pack.regular_projection s he (labelFactor hz σ),
      fun _ k ↦ Pack.inverse_rotation s he (labelFactor hz σ) k⟩
  choose W a b using single_device (regularDevice B) 2 0
  have c (x) : Reindexes (W x) (RegularNet.slot B 2 0) (RegularNet.slot B 2 x) := by
    rw [RegularNet.asDevice,RegularNet.asDevice]
    exact (b x).reindexes (a x)
  refine ⟨fun x ↦ (MulAut.conj (W x)).toMonoidHom.comp v,
    ⟨fun x ↦ ⟨(c x).onsite h,(c x).reference r⟩,?_⟩,fun x ↦ ⟨p x,?_⟩⟩
  · intro x y w m g
    change act w (act (W x) (v g)) = act (W y) (v g)
    rw [act_act]
    have o := (h.1 g).1
    rw [RegularNet.asDevice] at o
    exact Subtype.ext ((m.after (b x)).same (b y) _ o)
  apply l.transfer (fun i ↦ (b x).matrix (σ i) (σ i))
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  refine ⟨RegularNet.mode 2 0,Finset.mem_singleton_self _,?_⟩
  change conjugate (W x) (majoranaOp (0,2,0)) = majoranaOp (x,2,0)
  rw [majoranaOp,majoranaOp,map_add,map_star,(b x).creator (j := 0) Nat.zero_lt_one]

end Face
end Onsiteability
