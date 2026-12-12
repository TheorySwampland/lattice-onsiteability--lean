import Onsiteability.SectionOffset
import Onsiteability.DefectSpread

/-!
# Extend an even section table to the full fermionic group

Multiplication of the extended table has exactly the section defect.
This argument uses centrality and the physical parity on all modes.
-/

noncomputable section
namespace Onsiteability.Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)

def full (R : Region) (D : B → U) (g : G) : U :=
  kernelRep R (multiplier s g 1) * D (e.rightHom g)

theorem decompose (g : G) : g = e.inl (multiplier s g 1) * lift s (e.rightHom g) := by
  simpa only [lift_one,mul_one] using multiplier_spec s g 1

theorem bit_mul (he : Central e) (g k : G) :
    multiplier s (g*k) 1 = omega s (e.rightHom g) (e.rightHom k) *
      (multiplier s g 1 * multiplier s k 1) := by
  apply multiplier_unique
  rw [lift_one,mul_one,map_mul e.rightHom,mul_one,mul_comm (omega s _ _) _,map_mul,map_mul,
    mul_assoc,← lift_mul,← interchange (he.inl _ _).symm,← decompose,← decompose]

variable {R : Region} {D : B → U}

theorem at_coord (R : Region) (D : B → U) (i : Bit) (b : B) :
    full s R D (e.inl i * lift s b) = kernelRep R i * D b := by
  have eq : multiplier s (e.inl i * lift s b) 1 = i := by
    apply multiplier_unique
    simp
  simp [full,eq]

theorem at_lift (R : Region) (D : B → U) (b : B) : full s R D (lift s b) = D b := by
  simpa using at_coord s R D 1 b

theorem at_one (R : Region) (h : D 1 = 1) : full s R D 1 = 1 := by simp [full,h]

theorem at_parity (R : Region) (h : D 1 = 1) : full s R D (parity e) = regionParity R := by
  have a := at_coord s R D odd 1
  rw [lift_one,mul_one,h,mul_one] at a
  exact a

theorem full_motion {t : Site → Region} {A : Finset Site} {m : ℕ} (gt : Geometric t)
    (q : ∀ g, Bidirectional t A m (D g)) (g : G) :
    Bidirectional t A m (full s (A.sup t) D g) := by
  have a := (Bidirectional.parity gt A (multiplier s g 1)).mul (q (e.rightHom g)) gt
  rw [zero_add] at a
  exact a

theorem full_defect (he : Central e) (h : ∀ g, LocalEven R (D g)) (g k : G) :
    full s R D g * full s R D k * (full s R D (g*k))⁻¹ =
      defect s (regionParity R) D (e.rightHom g) (e.rightHom k) := by
  have right (a : G) : full s R D a = D (e.rightHom a) * kernelRep R (multiplier s a 1) :=
    ((h _).commutes_kernel _).eq
  have tail : full s R D (g*k) =
      (kernelRep R (omega s (e.rightHom g) (e.rightHom k)) * D (e.rightHom g * e.rightHom k)) *
      kernelRep R (multiplier s g 1 * multiplier s k 1) := by
    rw [full,bit_mul s he,map_mul e.rightHom,map_mul,mul_assoc,((h _).commutes_kernel _).eq,mul_assoc]
  rw [tail,right g,right k,interchange ((h _).commutes_kernel _),← map_mul,
    mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  rfl

end Onsiteability.Face
