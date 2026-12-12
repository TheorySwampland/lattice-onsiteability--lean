import Onsiteability.ColumnReduction

/-!
# Removing a bulk onsite action from section lifts with arbitrary defects

The section need not split. Only the action on the removed algebra has to
agree with the corresponding restriction of a genuine representation.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}

def unpadLift (s : Section e) (Y : B → U) (Z : G →* U) (g : B) :=
  Y g * (Z (lift s g))⁻¹

theorem pad_unpad : padLift s (unpadLift s Y Z) Z = Y := by
  ext1 g
  rw [padLift,unpadLift,inv_mul_cancel_right]

theorem unpad_local (q : Onsite e T Z) (a : ∀ g, LocalEven (R ⊔ T) (Y g))
    (k : ∀ g X, X ∈ localAlg T → conjugate (Y g) X = conjugate (Z (lift s g)) X)
    (g : B) : LocalEven R (unpadLift s Y Z g) := by
  have h := (q.1 (lift s g)).inv
  refine (supported_remove ((a g).mul (h.mono le_sup_right)) ?_).localEven
  intro X hx
  rw [conjugate_mul,k g _ (h.ad_mem hx),← conjugate_mul,mul_inv_cancel,conjugate_one]

theorem unpad_defect (d : Disjoint R T) (q : Onsite e T Z)
    (a : ∀ g, LocalEven (R ⊔ T) (Y g))
    (k : ∀ g X, X ∈ localAlg T → conjugate (Y g) X = conjugate (Z (lift s g)) X)
    (g h : B) :
    defect s (regionParity R) (unpadLift s Y Z) g h = defect s (regionParity (R ⊔ T)) Y g h := by
  rw [← defect_pad_disjoint s d (unpad_local q a k) q,pad_unpad]

theorem unpad_action (d : Disjoint R T) (q : Onsite e T Z)
    (a : ∀ g, LocalEven R (unpadLift s Y Z g)) (g : B) (X : Op) (h : X ∈ localAlg R) :
    conjugate (unpadLift s Y Z g) X = conjugate (Y g) X ∧
    conjugate (unpadLift s Y Z g)⁻¹ X = conjugate (Y g)⁻¹ X := by
  constructor
  · rw [unpadLift,conjugate_mul,(q.1 _).inv.fixes (Prod.disjoint_iff.mp d.symm) h]
  conv_rhs => rw [← pad_unpad (Y := Y) (Z := Z) (s := s),padLift,mul_inv_rev,conjugate_mul]
  rw [(q.1 _).inv.fixes (Prod.disjoint_iff.mp d.symm) ((a g).inv.ad_mem h)]

end Onsiteability
