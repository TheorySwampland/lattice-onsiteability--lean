import Onsiteability.PlaquetteMask

/-!
# The exact two endpoints after a half-plane cut

A contiguous central column is sufficient. No length estimate for a
digital circle or enumeration of the other boundary edges is needed.
-/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {A : Type} [AddCommGroup A] {F : Mask} {l h : ℤ}

theorem seam (F : Mask) (z : A) (i : Point) :
    current F east (fun _ ↦ z) i =
      if i.1 = -1 then keep (F (i+ex+ey)) z - keep (F (i+ex)) z else 0 := by
  have p : east (i+ey) = east i := by simp [east,ey]
  simp only [current,boundary,diff,clip,p,side_const,add_right_comm i ey ex]
  have b : east (i+ex) = decide (0 ≤ i.1+1) := by simp [east,ex]; rfl
  rw [b,east]
  by_cases u : 0 ≤ i.1
  · simp only [keep,decide_eq_true u,decide_eq_true (by omega : 0 ≤ i.1+1),
      ite_true,ite_eq_right (by omega : i.1 ≠ -1)]
    abel
  by_cases k : i.1 = -1
  · simp [keep,k]
  simp [keep,u,k,show ¬0 ≤ i.1+1 by omega]

theorem Column.jump (c : Column F l h) (p : l ≤ h) (z : A) (t : ℤ) :
    keep (F (0,t+1)) z - keep (F (0,t)) z =
      (if t = l-1 then z else 0) - (if t = h then z else 0) := by
  simp only [c _,keep,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | simp_all

def lower (l : ℤ) : Point := (-1,l-1)
def upper (h : ℤ) : Point := (-1,h)

theorem endpoints (c : Column F l h) (p : l ≤ h) (z : A) (i : Point) :
    current F east (fun _ ↦ z) i =
      (if i = lower l then z else 0) - (if i = upper h then z else 0) := by
  obtain ⟨x,y⟩ := i
  rw [seam]
  by_cases hx : x = -1
  · subst x
    simpa [ex,ey,lower,upper] using c.jump p z y
  simp [lower,upper,hx]

theorem disk_endpoints (n : ℕ) (z : A) (i : Point) :
    current (round n) east (fun _ ↦ z) i =
      (if i = lower (-(n:ℤ)) then z else 0) - (if i = upper n then z else 0) :=
  endpoints (round_column n) (by omega) z i

end Onsiteability.Plaquette
