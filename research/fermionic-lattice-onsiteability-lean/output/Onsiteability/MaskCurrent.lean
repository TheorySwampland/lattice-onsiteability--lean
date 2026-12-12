import Onsiteability.FiniteEdges

/-! # Disk edge fields and their signed boundary on the same centered grid -/

noncomputable section
namespace Onsiteability.Plaquette
open Density Density.Texture
open Onsiteability.Texture (Square Edge Edges rep reduce incidence X Y)
open scoped Classical
variable {N d k l : ℕ} [NeZero N] {z x i : Site} {M : Mask}
  {f g : Site → F₂}
variable {B : Type} [Group B] {u t : B → Bits B} {c : B → B → Bits B}
  {w : Config B} {a : Bits B}

def diskEdges (N l d : ℕ) (w : Config B) (u t : Bits B) :=
  meshEdges N (clip (edge (round l) ey) (sample d w u))
    (clip (edge (round l) ex) (sample d w t))

def rimEdges (N l d : ℕ) (M : Mask) (w : Config B) (a : Bits B) :=
  meshEdges N (clip M (side (round l) ey (sample d w a)))
    (fun z ↦ -clip M (side (round l) ex (sample d w a)) z)

omit [NeZero N] [Group B] in
theorem disk_active {e : Edge (Square N)} {u t : Bits B} (h : diskEdges N l d w u t e ≠ 0) :
    ∃ i ∈ [ex,ey], edge (round l) i (coord e.2) = true := by
  by_contra! m
  have x := m ex (by simp)
  have y := m ey (by simp)
  exact h (by simp [diskEdges,meshEdges,clip,keep,x,y])

omit [NeZero N] [Group B] in
theorem rim_active {e : Edge (Square N)} (h : rimEdges N l d M w a e ≠ 0) :
    M (coord e.2) = true ∧ ∃ i ∈ [ex,ey], round l (coord e.2) ≠ round l (coord e.2+i) := by
  by_cases b : e.1 = true
  · rw [rimEdges,meshEdges,ite_eq_left b] at h
    obtain ⟨p,q⟩ := side_hits h
    exact ⟨p,ey,by simp,q⟩
  rw [rimEdges,meshEdges,ite_eq_right b,Ne,neg_eq_zero] at h
  obtain ⟨p,q⟩ := side_hits h
  exact ⟨p,ex,by simp,q⟩

omit [Group B] in
theorem disk_incidence (big : 2*(l+1+1) < N) (u t : Bits B) (v : Square N) :
    incidence (X N) (Y N) (diskEdges N l d w u t) v =
      cutFlow (round l) (sample d w u,sample d w t) (coord v) :=
  mesh_incidence big (edge_clip (i := ey) (by simp [ey,mem_box]))
    (edge_clip (i := ex) (by simp [ex,mem_box])) v

omit [Group B] in
theorem rim_incidence (big : 2*(l+1+1) < N) (v : Square N) :
    incidence (X N) (Y N) (rimEdges N l d M w a) v =
      arcValue (round l) M d w a (coord v) :=
  mesh_incidence big (side_box (i := ey) (by simp [ey,mem_box]))
    (fun z h ↦ side_box (i := ex) (by simp [ex,mem_box]) z (neg_ne_zero.mp h)) v

omit [NeZero N] [Group B] in
theorem disk_full (w : Config B) (t : Periodic (d*N) w)
    (u v : Bits B) (e : Edge (Square N)) (a : coord e.2 ∈ cells l) :
    diskEdges N l d w u v e = Face.edgeValues d w u v e := by
  have h := cells_iff.mp a
  rw [Face.edgeValues]
  change _ = sample d w (if e.1 then u else v) (rep e.2)
  rw [sample_coord t]
  cases b : e.1 <;> simp [diskEdges,meshEdges,b,clip,keep,edge,h]

end Onsiteability.Plaquette
