import Onsiteability.DefectIdentity
import Onsiteability.PairCorrection

/-!
# Exact homogeneous factorization on two separated algebras

The odd branch is obtained from an actual parity flip. Its existence
forces a mode at each end, even if the ambient cell has no modes.
-/

noncomputable section
namespace Onsiteability.Cut

variable {A B : Region} {u : U}

theorem Normalizes.split_even (h : Normalizes u A) (hu : LocalEven (A ⊔ B) u)
    (p : conjugate u (regionParity A).val = (regionParity A).val) :
    ∃ x y : U, LocalEven A x ∧ LocalEven B y ∧ u = x*y := by
  obtain ⟨x,hx,eq⟩ := h.inner_even p
  have m := (hx.inv.mono (le_sup_left : A ≤ A ⊔ B)).mul hu
  refine ⟨x,x⁻¹*u,hx,m.trim (S := A) (le_of_eq (sup_comm _ _)) ?_,
    (mul_inv_cancel_left x u).symm⟩
  intro X hX
  rw [conjugate_mul,← eq X hX,← conjugate_mul,inv_mul_cancel,conjugate_one]

theorem flip_has_modes (s : Disjoint A B) (hu : LocalEven (A ⊔ B) u)
    (p : conjugate u (regionParity A).val ≠ (regionParity A).val) :
    A.1.Nonempty ∧ B.1.Nonempty := by
  constructor
  · by_contra! e
    apply p
    rw [parity_bosonic e]
    exact map_one (conjugate u)
  · by_contra! e
    have t : regionParity (A ⊔ B) = regionParity A := by
      rw [regionParity_sup s,parity_bosonic e,mul_one]
    apply p
    rw [← t]
    exact ad_fixed (congrArg Subtype.val hu.commutes_parity.symm.eq)

theorem Normalizes.split_homogeneous (h : Normalizes u A) (s : Disjoint A B)
    (hu : LocalEven (A ⊔ B) u) : ∃ x y : U, EndpointPair A B x y ∧ u = x*y := by
  by_cases p : conjugate u (regionParity A).val = (regionParity A).val
  · obtain ⟨x,y,hx,hy,e⟩ := h.split_even hu p
    exact ⟨x,y,⟨hx.1,hy.1,Or.inl ⟨hx.2,hy.2⟩⟩,e⟩
  have f := (h.sign (preserves_even hu.2)).resolve_left p
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := flip_has_modes s hu p
  have a := majorana_mem (R := A) hi
  have b := majorana_mem (R := B) hj
  have m : Normalizes (pairGate i j) A :=
    (show Normalizes (majorana i) A from image_inner a).mul
      (Normalizes.odd_external s.symm b (majorana_odd j))
  have v := pair_local (R := A ⊔ B) ((le_sup_left : A ≤ A ⊔ B).1 hi)
    ((le_sup_right : B ≤ A ⊔ B).1 hj)
  have t : conjugate (pairGate i j) (regionParity A).val = -(regionParity A).val := by
    rw [pairGate,conjugate_mul,ad_fixed (parity_external s b).symm,majorana_flips hi]
  have z : conjugate ((pairGate i j)⁻¹ * u) (regionParity A).val = (regionParity A).val := by
    rw [conjugate_mul,f,← t,← conjugate_mul,inv_mul_cancel,conjugate_one]
  obtain ⟨x,y,hx,hy,e⟩ := (m.inv.mul h).split_even (v.inv.mul hu) z
  refine ⟨majorana i * x,majorana j * y,
    ⟨mul_mem a hx.1,mul_mem b hy.1,Or.inr ⟨?_,?_⟩⟩,?_⟩
  · change grade ((majorana i).val * x.val) = -(_ * _)
    rw [map_mul,show grade (majorana i).val = _ from majorana_odd i,
      show grade x.val = _ from hx.2,neg_mul]
  · change grade ((majorana j).val * y.val) = -(_ * _)
    rw [map_mul,show grade (majorana j).val = _ from majorana_odd j,
      show grade y.val = _ from hy.2,neg_mul]
  · rw [interchange (hx.commutes_unit s b)]
    exact inv_mul_eq_iff_eq_mul.mp e

end Onsiteability.Cut
