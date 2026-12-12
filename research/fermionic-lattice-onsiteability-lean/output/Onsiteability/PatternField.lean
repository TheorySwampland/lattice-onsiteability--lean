import Onsiteability.PatternReadout

/-! # Fine and coarse plane fields in one finite assignment resolution -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open scoped Classical

variable {B : Type} [Fintype B] {n : Site → Region} {A : Finset Site}
  {s : ∀ i, Resolution (n i) B} {p : Resolution (A.sup n) (A → B)}
variable {net : Site → Region} {a : A} {q d : ℕ}

def pin (a : A) (z : Site) : A := if h : z ∈ A then ⟨z,h⟩ else a

theorem pin_mem (a : A) {z : Site} (h : z ∈ A) : pin a z = ⟨z,h⟩ :=
  dite_eq_left h

def fine (a : A) (q : ℕ) (x : A → B) : Config B :=
  fun z ↦ x (pin a (shift q z))

theorem origin_plane (n d : ℕ) (z : Point) (l : Grid d) :
    shift (2*n) (shift d z + gridPoint l) ∈ window 0 (2*n*d) (shift (2*n*d) z) := by
  refine Finset.mem_image.mpr ⟨_,Face.block_offset (n := n) l
    (show (0 : Site) ∈ box (2*n) by simp [mem_box]),?_⟩
  rw [zero_add,shift_add,shift_mul,wrap_zero]

namespace IsPattern
variable (h : IsPattern s p) (a : A)
include h

theorem fine_test (sub : ∀ i ∈ A, n i ≤ net i) (q : ℕ) :
    ReadsInside p (fine a q) net A q 0 := by
  intro z hz x y ne
  have u : shift q z ∈ window 0 0 (shift q z) :=
    Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero,wrap_zero]⟩
  have m := hz u
  simp only [fine,pin_mem a m] at ne
  obtain ⟨Z,m₁,m₂⟩ := h.distinguish x y ⟨_,m⟩ ne
  exact ⟨Z,localAlg_mono (Finset.le_sup_of_le u (sub _ m)) m₁,m₂⟩

theorem coarse_test (sub : ∀ i ∈ A, n i ≤ net i) (b d : ℕ) :
    ReadsInside p (fun x ↦ Face.coarse d (fine a (2*b) x)) net A (2*b*d) (2*b*d) := by
  intro z hz x y ne
  obtain ⟨l,t⟩ := Function.ne_iff.mp ne
  have u := origin_plane b d z l
  have m := hz u
  simp only [Face.coarse,fine,pin_mem a m] at t
  obtain ⟨Z,m₁,m₂⟩ := h.distinguish x y ⟨_,m⟩ t
  exact ⟨Z,localAlg_mono (Finset.le_sup_of_le u (sub _ m)) m₁,m₂⟩

variable [Group B] {D : B → U}
    (move : ∀ (g : B) (i : A) (b : B), conjugate (D g) ((s i).P b) = (s i).P (g*b))
include move

theorem permute (g : B) (x : A → B) :
    conjugate (D g) (p.P (g⁻¹ • x)) = p.P x := by
  apply h.transport
  intro i
  rw [move]
  change (s i).P (g * (g⁻¹ * x i)) = _
  rw [mul_inv_cancel_left]

theorem fine_shifts (q : ℕ) : Shifts p (fine a q) D :=
  fun g x ↦ ⟨g⁻¹ • x,rfl,h.permute move g x⟩

theorem coarse_shifts (q d : ℕ) : Shifts p (fun x ↦ Face.coarse d (fine a q x)) D :=
  fun g x ↦ ⟨g⁻¹ • x,rfl,h.permute move g x⟩

end IsPattern

end Onsiteability.Plaquette
