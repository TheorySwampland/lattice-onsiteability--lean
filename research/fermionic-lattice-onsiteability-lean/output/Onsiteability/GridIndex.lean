import Onsiteability.AmbientFlow

/-! # The squared flow of any labeled product of face defects on a grid coordinate -/

noncomputable section
namespace Onsiteability

theorem CircleNet.Step.increase {s : CircleNet} {L j : ℕ} {v w : ℝ}
    (h : s.Step L j v) (p : v ≤ w) : s.Step L j w := by
  intro x hx y hy e k
  obtain ⟨l,q⟩ := h x hx y hy e k
  exact ⟨l,q.trans p⟩

namespace Face
open Tangent

def radius (r j m : ℕ) := frameBound r + 6*j + m + 1
def scale (r j m : ℕ) := (radius r j m:ℝ) * radius r j m

theorem radius_pos (r j m : ℕ) : 1 ≤ radius r j m := by unfold radius; omega

theorem radius_le (r j m : ℕ) : (radius r j m:ℝ) ≤ scale r j m :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast radius_pos r j m)

theorem scale_nonneg (r j m : ℕ) : 0 ≤ scale r j m := by unfold scale; positivity

variable {N n D j k r m b : ℕ} {pn : 0 < n} {G B : Type} [Group G] [Group B]
  {e : Extension G B} {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U}

def measured (s : CircleNet) (c : Cell) (D : ℕ) := s.replaceNet (geo c D).separated

namespace TileData
variable (h : TileData e f D j r k pn v R Y) (p : 0 < N)
include h p

theorem faults_motion (g : G) (u : Grid N → G) :
    Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) (j+j+j) (faults Y g u) := by
  have l (i : Grid N) := (h.2.2 i).2.2.1
  exact across_motion (geo f.cell D).separated pn p (u := fun i ↦ fault (Y i) g (u i))
    (fun i ↦ ((l i g).mul (l i (u i))).mul (l i _).inv)

theorem faults_index {s : CircleNet} (hn : threshold (bufferNat (r+1)) ≤ n)
    (step : s.Step (2*n*N) (radius r j m) (radius r j m))
    (room : 24*scale r j m ≤ s.period) (a : s.active = strip n N b) (wide : gridWidth r k j ≤ b)
    (g : G) (u : Grid N → G) : (measured s f.cell D).Reads (faults Y g u) (scale r j m) 1 := by
  obtain ⟨C,_,c,y⟩ := h.four_faults hn g u
  have t : strip n N (r+1) ⊆ s.active := by
    rw [a]
    exact strip_mono (by unfold gridWidth at wide; omega)
  have v : ValidCircuit (balanced f.cell D B) s.active (2*n*N) (frameBound r) C :=
    c.enlarge (Finset.coe_subset.mpr t)
  have w : frameBound r ≤ radius r j m := by unfold radius; omega
  have size : (frameBound r:ℝ)*(radius r j m) ≤ scale r j m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w) (by positivity)
  have sub : s.active ⊆ torus (2*n*N) := by rw [a]; exact strip_sub pn p b
  have z : (measured s f.cell D).Step (2*n*N) (radius r j m) (radius r j m) := step
  exact z.stable_circuit (by change 16*scale r j m ≤ s.period; linarith [scale_nonneg r j m])
    (by positivity) (radius_le r j m) (by unfold radius; omega) w size
    (balanced_geo _ _ _).separated (fun _ ↦ le_sup_left) sub
    ((h.faults_local g u).mono (Finset.sup_mono t)) (h.faults_motion p g u) v y

end TileData
end Face
end Onsiteability
