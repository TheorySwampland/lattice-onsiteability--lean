import Onsiteability.GradedRadius

/-! # The presence and support of all retained pairs, without periodic aliasing -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}
variable {D₀ : Disk} {q τ ζ ρ k : ℕ} {A S : Finset Site} {V : U} {g : B}
  {y : Square N → Site}
open Cut
variable {A₀ : Arc} {d₀ : Cut} {b₀ : ℝ} {β i : ℕ} {U₁ : B → U}
open Plaquette.Round
variable {w : ℕ}

namespace Wired
variable (wire : Wired p)
include wire
omit [NeZero d] in
theorem supp_eq (z : Edge (Square N)) :
    p.supp z = window (2*n*(d*N)) (gradeWidth n a d) (shift (2*n*d) (coord z.2)) := by
  rw [PairPanel.supp,wire.1,cellCenter,← shift_mul,centered_window
    (N := N) (show 2*n*(d*N) = 2*n*d*N by simp [Nat.mul_assoc])]
  rfl

omit [NeZero d] in
theorem coverage (hp : 0 < 2*n*d) (big : 2*(l+1+1) < N)
    (z : Edge (Square N)) (sub : p.supp z ⊆ (disk (2*n*d) l w).core (pad w)) :
    coord z.2 ∈ cells l := by
  let L := 2*n*(d*N)
  let y := shift (2*n*d) (rep z.2)
  have eq : L = 2*n*d*N := by simp [L,Nat.mul_assoc]
  have h : wrap L y ∈ p.supp z := by
    rw [PairPanel.supp,wire.1,cellCenter,← shift_mul]
    exact Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero]⟩
  have t := sub h
  obtain ⟨i,hi,k⟩ := coord_at (v := z.2) (k := 0) eq
    (show wrap L y ∈ window L 0 (shift (2*n*d) (rep z.2)) from
      Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero]⟩)
  have u := norm_close (window_close k)
  rw [Disk.core,Disk.mem_sites,Round.center,sub_zero,Round.radius] at t
  have j : i ∈ cells l := (scaled_mem hp).mpr (by push_cast at u; linarith [(abs_le.mp u).2])
  rw [hi,wrap_of_mem (box_subset (by omega : 2*l < N) (Finset.mem_filter.mp j).1)]
  exact j

omit [NeZero d] in
theorem inside (hp : 0 < 2*n*d) (s : 2*n*d + gradeWidth n a d + ζ ≤ w)
    (fit : FitsDisk (disk (2*n*d) l w) (2*n*(d*N)) ρ) :
    p.Fits ((disk (2*n*d) l w).core ζ) (partialFill v l u t g) := by
  intro z h x
  by_contra e
  obtain ⟨i,b,q⟩ := disk_active e
  have a := forward_inside s (forward_norm hp b q)
  rw [wire.supp_eq,plane_window (a.trans (((disk _ _ _).core_sub ζ).trans fit.subset))] at h
  exact h a

end Wired

end Onsiteability.Face
