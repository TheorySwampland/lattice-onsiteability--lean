import Onsiteability.Regular
import Onsiteability.Padding
import Onsiteability.Restriction

/-!
# Changing the normalized section of the parity extension

The ratio is a one-cochain, not a character. No splitting assumption is
made. Multiplying the disk lifts on the right by the corresponding powers
of the *full* disk parity preserves the defect exactly.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} (s t : Section e)

def offset (g : B) : Bit := multiplier s (lift t g) 1

theorem offset_eq (g : B) : lift t g = e.inl (offset s t g) * lift s g := by
  simpa only [lift_one,mul_one,proj_lift,offset] using multiplier_spec s (lift t g) 1

theorem offset_right (he : Central e) (g : B) :
    lift t g = lift s g * e.inl (offset s t g) :=
  (offset_eq s t g).trans (he.inl _ _).eq

theorem offset_law (he : Central e) (g h : B) :
    omega t g h * offset s t (g*h) = omega s g h * (offset s t g * offset s t h) := by
  apply e.inl_injective
  apply mul_right_cancel (b := lift s (g*h))
  rw [map_mul,map_mul,map_mul,mul_assoc,← offset_eq,← lift_mul,offset_eq s t g,offset_eq s t h,
    interchange (he.inl _ _).symm, lift_mul s,← mul_assoc,
    ← map_mul,← map_mul,mul_comm (offset s t g * offset s t h)]
  simp only [map_mul,mul_assoc]

/-- This is the one-cochain action on genuine disk operators. -/
def shiftedLifts (R : Region) (D : B → U) (g : B) : U :=
  D g * kernelRep R (offset s t g)

theorem LocalEven.commutes_kernel {R : Region} {u : U} (h : LocalEven R u) (b : Bit) :
    Commute (kernelRep R b) u := by
  rcases bit_cases b with rfl | rfl
  · rw [map_one]
    exact Commute.one_left _
  · exact h.commutes_parity

theorem offset_defect (he : Central e) {R : Region} {D : B → U}
    (hd : ∀ g, LocalEven R (D g)) (g h : B) :
    defect t (regionParity R) (shiftedLifts s t R D) g h = defect s (regionParity R) D g h := by
  have eq : kernelRep R (omega t g h) * shiftedLifts s t R D (g*h) =
      kernelRep R (omega s g h) * D (g*h) * kernelRep R (offset s t g * offset s t h) := by
    rw [shiftedLifts,((hd (g*h)).commutes_kernel (offset s t (g*h))).symm.eq,
      ← mul_assoc,← map_mul,offset_law s t he,map_mul,mul_assoc,
      ((hd (g*h)).commutes_kernel _).eq,mul_assoc]
  change shiftedLifts s t R D g * shiftedLifts s t R D h *
    (kernelRep R (omega t g h) * shiftedLifts s t R D (g*h))⁻¹ =
    D g * D h * (kernelRep R (omega s g h) * D (g*h))⁻¹
  rw [eq,shiftedLifts,shiftedLifts,interchange ((hd h).commutes_kernel _),← map_mul,
    mul_inv_rev,mul_assoc (D g * D h),mul_inv_cancel_left]

theorem DiskQCA.times_parity {n : Site → Region} {A : Finset Site} {r : ℕ} {u : U}
    (hu : DiskQCA n A r u) (b : Bit) : DiskQCA n A r (u * kernelRep (A.sup n) b) := by
  rcases bit_cases b with rfl | rfl
  · simpa using hu
  let P := regionParity (A.sup n)
  have hp : P⁻¹ = P := inv_eq_of_mul_eq_one_right (regionParity_square _)
  have aux {v : U} (h : Spreads n A (r*r) v) : Spreads n A (r*r) (v * P) := by
    intro i hi X hx
    rw [conjugate_mul,show conjugate P X = grade X from
      regionParity_conjugate (localAlg_mono (Finset.le_sup hi) hx),
      ← regionParity_conjugate hx]
    exact h i hi _ ((regionParity_local _).ad_mem hx)
  have h := hu.1.localEven
  change DiskQCA n A r (u * P)
  refine ⟨(h.mul (regionParity_local _)).supported,aux hu.2.1,?_⟩
  rw [show u * P = P * u from h.commutes_parity.symm.eq,mul_inv_rev,hp]
  exact aux hu.2.2

end Onsiteability
