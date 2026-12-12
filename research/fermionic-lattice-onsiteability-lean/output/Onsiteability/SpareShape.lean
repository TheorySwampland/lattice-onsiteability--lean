import Onsiteability.SlotTransfer

/-! # Dimensions and support of a single device for the three registers -/

noncomputable section
namespace Onsiteability.Face.Bundle
open Tangent Majorana

def device (D d : ℕ) : Device := ⟨2,D*d*d - 1⟩

def put (D d : ℕ) (x : Site) := (device D d).region x 1

def temporary (D d : ℕ) := Carrier.pure (D*d*d) 4

def boson (D d : ℕ) (x : Site) : Region := (∅,{(x,1,D-1),(x,2,d-1),(x,3,d-1)})

def start (x : Site) := port (x,1,0) ⊔ port (x,2,0)
def finish (x : Site) := port (x,1,0) ⊔ port (x,1,1)

variable {D d : ℕ}

theorem dim (p : 0 < D) (q : 0 < d) : (device D d).dim = 4 * (D*d*d) := by
  rw [device,Device.dim,Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos p q) q)]
  rfl

theorem size (p : 0 < D) (q : 0 < d) (x : Site) : states (boson D d x) = D*d*d := by
  simp [states_eq,boson,level,Nat.sub_add_cancel p,Nat.sub_add_cancel q,mul_assoc]

theorem raw (D : ℕ) (B : Type) (x : Site) :
    spare D B x = start x ⊔ boson D (Nat.card B) x := by
  ext a <;> simp [spare,Carrier.net,Carrier.device,Device.region,Finset.range_one,
    RegularNet.slot,RegularNet.mode,RegularNet.label,register,boson,start,port]

theorem target (D d : ℕ) (x : Site) :
    put D d x = finish x ⊔ Carrier.pure (D*d*d) 1 x := by
  have r : Finset.range 2 = {0,1} := by decide
  ext a <;> simp [put,device,Device.region,r,finish,port,Carrier.pure]

def area (D : ℕ) (B : Type) := spare D B ⊔ put D (Nat.card B) ⊔ temporary D (Nat.card B)

theorem geometric (D : ℕ) (B : Type) : Geometric (area D B) :=
  ((spare_geo D B).join fun x ↦ (device D (Nat.card B)).located x 1).join (Carrier.pure_geo _ _)

theorem fresh (c : Cell) (D : ℕ) (B : Type) (x y : Site) :
    Disjoint (c.net x) (area D B y) := by
  rw [area,Pi.sup_apply,Pi.sup_apply,disjoint_sup_right,disjoint_sup_right]
  have m : temporary D (Nat.card B) y = Device.region ⟨0,D*Nat.card B*Nat.card B-1⟩ y 4 := by
    simp [temporary,Carrier.pure,Device.region]
  rw [m]
  exact ⟨⟨spare_fresh ..,Device.disjoint _ _ (Or.inr (by decide))⟩,
    Device.disjoint _ _ (Or.inr (by decide))⟩

end Onsiteability.Face.Bundle
