import Onsiteability.RoundRadius

/-! # Closed directions and strict clearance for half-open physical sectors -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}

def quarter (D : Disk) := D.circumference/4
def eastArc (D : Disk) : Arc := ⟨-quarter D,quarter D + quarter D⟩

theorem east_long (h : D.Large r) : D.Long r (eastArc D) := by
  unfold Disk.Long eastArc quarter
  dsimp only
  constructor <;> linarith [h.long,buffer_pos r]

theorem split_room (h : D.Large r) :
    buffer r ≤ quarter D ∧ quarter D + buffer r ≤ (eastArc D).length := by
  simp only [eastArc,quarter]
  constructor <;> linarith [h.long,buffer_pos r]

def Marked (D : Disk) (A : Arc) (x : Site) :=
  ∃ i : ℤ, let t := D.radius * (position x - D.center).arg + (i:ℝ)*D.circumference
           A.start ≤ t ∧ t ≤ A.start + A.length

theorem thick_of_mark (h : D.Large (wide w)) (m : Marked D A x)
    (a : x ∈ D.collar (thin w)) (c : close w x y) :
    y ∈ D.thick (wide w) A.start A.length := by
  have d := Disk.collar_close a c (show thin w + 8*w ≤ wide w by unfold wide; omega)
  have u := Disk.collar_mono (show thin w ≤ wide w by unfold wide; omega) a
  obtain ⟨i,l,r⟩ := m
  obtain ⟨k,t⟩ := angular_near _ _ h.radius_pos.le (h.half u) (h.half d)
  rw [sub_sub_sub_cancel_right] at t
  have q : |D.radius * (position x-D.center).arg + (i:ℝ)*D.circumference -
      (D.radius * (position y-D.center).arg + ((i+k:ℤ):ℝ)*D.circumference)| ≤ 8*w := by
    rw [show D.radius * (position x-D.center).arg + (i:ℝ)*D.circumference -
          (D.radius * (position y-D.center).arg + ((i+k:ℤ):ℝ)*D.circumference) =
        D.radius*((position x-D.center).arg - (position y-D.center).arg - k*(2*π)) by
          rw [Int.cast_add,Disk.circumference]; ring]
    linarith [close_norm c]
  have b : 8*(w:ℝ) < wide w := by exact_mod_cast (show 8*w < wide w by unfold wide; omega)
  obtain ⟨u₁,v₁⟩ := abs_le.mp q
  rw [Disk.thick,Disk.band,Finset.mem_filter]
  refine ⟨d,i+k,?_⟩
  dsimp only at l r ⊢
  constructor <;> linarith

theorem close_grow (hb : b ≤ w) (a : close b x y) : close w x y :=
  ⟨a.1.trans hb,a.2.trans hb⟩

theorem marked_sector (hb : b ≤ w) (h : (disk p N w).Large (wide w))
    (same : u.inside = (disk p N w).sites 0)
    (m : Marked (disk p N w) A x) (a : |‖position x‖ - (p:ℝ)*N| ≤ 2*w) :
    window 0 b x ⊆ u.sector (disk p N w) (wide w) A := by
  intro y hy
  have c := window_close hy
  refine Finset.mem_inter.mpr ⟨?_,thick_of_mark h m (in_thin a) (close_grow hb c)⟩
  rw [same]
  exact inside_of_near hb (by linarith [(abs_le.mp a).2]) c

end Onsiteability.Plaquette.Round
