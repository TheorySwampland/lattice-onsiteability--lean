import Onsiteability.UnpadLift

/-! # Bidirectional propagation and actual defect after a change of coordinates -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}

theorem unpad_range (q : Onsite e T Z) (d : Disjoint (A.sup n) T)
    (l : ∀ x, n x ≤ m x) (h : A.sup m = A.sup n ⊔ T)
    (a : ∀ g, Bidirectional m A j (Y g))
    (p : ∀ g X, X ∈ localAlg T → conjugate (Y g) X = conjugate (Z (lift s g)) X)
    (g : B) : Bidirectional n A j (unpadLift s Y Z g) := by
  have v := unpad_local q (R := A.sup n) (fun g ↦ h ▸ (a g).localEven) p
  have x := unpad_action d q v g
  exact ⟨v g,spreads_after_cancellation l (a g).forward (fun _ t ↦ (x _ t).1),
    spreads_after_cancellation l (a g).backward (fun _ t ↦ (x _ t).2)⟩

/-- The change of coordinates points from the physical disk to the calculated one. -/
def pullDisk (s : Section e) (w : U) (Y : B → U) (Z : G →* U) :=
  unpadLift s (fun g ↦ act w⁻¹ (Y g)) Z

theorem pull_pad : (fun g ↦ act w (padLift s (pullDisk s w Y Z) Z g)) = Y := by
  rw [pullDisk,pad_unpad]
  funext g
  rw [act_act,mul_inv_cancel,one_act]

theorem pull_defect (q : Onsite e T Z) (d : Disjoint R T)
    (x : LocalEven (R ⊔ T) w) (a : ∀ g, LocalEven (R ⊔ T) (Y g))
    (p : ∀ g X, X ∈ localAlg T →
      conjugate (act w⁻¹ (Y g)) X = conjugate (Z (lift s g)) X)
    (g h : B) :
    defect s (regionParity R) (pullDisk s w Y Z) g h =
      act w⁻¹ (defect s (regionParity (R ⊔ T)) Y g h) := by
  have t (g : B) : LocalEven (R ⊔ T) (act w⁻¹ (Y g)) :=
    (x.inv.mul (a g)).mul x.inv.inv
  rw [pullDisk,unpad_defect d q t p,recode_defect _ _ _ (Pentagon.act_comm
    x.inv.commutes_parity.symm)]

end Onsiteability
