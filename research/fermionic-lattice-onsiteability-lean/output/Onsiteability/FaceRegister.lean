import Onsiteability.ControlAssembly
import Onsiteability.Supply
import Onsiteability.ReadRatio

/-!
# One bosonic copy of the quotient regular action at each physical site

The carrier and the edge regular slot have tags one and two.
The new pure boson has tag three and is disjoint from both.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

def register (B : Type) (x : Site) : Region := (∅,{RegularNet.label B 3 x})

def recorded (c : Cell) (D : ℕ) (B : Type) := balanced c D B ⊔ register B

theorem register_device (B : Type) (x : Site) :
    register B x = Device.region ⟨0,Nat.card B-1⟩ x 3 := by simp [register,Device.region,RegularNet.label]

theorem register_geo (B : Type) : Geometric (register B) := by
  intro x
  simp [register,Located,RegularNet.label]

theorem recorded_geo (c : Cell) (D : ℕ) (B : Type) : Geometric (recorded c D B) :=
  (balanced_geo c D B).join (register_geo B)

theorem register_fresh (c : Cell) (D : ℕ) (B : Type) (x y : Site) :
    Disjoint (balanced c D B x) (register B y) := by
  rw [balanced,Pi.sup_apply,enlarged,Pi.sup_apply,RegularNet.asDevice,register_device,
    disjoint_sup_left,disjoint_sup_left]
  exact ⟨⟨Device.disjoint _ _ (Or.inr (by decide)),Device.disjoint _ _ (Or.inr (by decide))⟩,
    Device.disjoint _ _ (Or.inr (by decide))⟩

theorem register_sep (c : Cell) (D : ℕ) (B : Type) (A E : Finset Site) :
    Disjoint (A.sup (balanced c D B)) (E.sup (register B)) :=
  Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦ register_fresh ..

variable {G B : Type} [Group G] [Group B] [Fintype B] {e : Extension G B}

theorem register_rep (s : Section e) (he : Central e) (x : Site) :
    ∃ (v : G →* U) (p : Resolution (register B x) B),
      Onsite e (register B x) v ∧ Reference e (register B x) v ∧
      ∀ g b, conjugate (v g) (p.P b) = p.P (e.rightHom g * b) := by
  classical
  let z := RegularNet.label B 3 x
  have hd : Fintype.card B = level z + 1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card B = Nat.card B - 1 + 1
    have := Nat.card_pos (α := B)
    omega
  let σ := Fintype.equivFinOfCardEq hd
  have hz : z ∉ (⊥ : Region).2 := by simp
  refine ⟨regularRep s (labelFactor hz σ) he,Pack.labelResolution σ,?_,?_,?_⟩
  · have k := regularRep_onsite s he hz σ
    rw [bot_sup_eq] at k
    exact k
  · have k := regularRep_reference s he hz σ
    rw [bot_sup_eq] at k
    exact k
  exact Pack.regular_projection s he (labelFactor hz σ)

end Onsiteability.Face
