import Onsiteability.FrameDiameter

/-! # Physical layout estimates for the angular four-layer construction -/

noncomputable section
namespace Onsiteability.Tangent

def frameBound (r : ℕ) := 4 + 2*(r+1) + 192*bufferNat (r+1)

theorem frame_ge (r : ℕ) : 4 ≤ frameBound r := by unfold frameBound; omega

theorem frame_estimate (r : ℕ) :
    2*(↑(r+1:ℕ):ℝ) + 12*(16*(6*width r)) ≤ frameBound r := by
  unfold frameBound width
  simp only [Nat.cast_add,Nat.cast_mul,bufferNat_cast,Nat.cast_ofNat,Nat.cast_one]
  linarith [buffer_pos (r+1)]

variable {s : CircleNet} {n r : ℕ}

theorem frame_small (hn : threshold (bufferNat (r+1)) ≤ n) (a : s.active = frame n (r+1))
    (f : s.coord = coord n) (p : s.period = (disk n).circumference)
    (x y : ℝ) (e : y ≤ x+16*(6*width r)) : Small 0 (frameBound r) (s.slice x y) := by
  intro i hi j hj
  obtain ⟨a₁,k,k₁,k₂⟩ := s.mem.mp hi
  obtain ⟨a₂,l,l₁,l₂⟩ := s.mem.mp hj
  rw [a] at a₁ a₂
  have t := frame_diameter a₁ a₂ (by have := (enough hn).2; omega) (l-k)
  have eq : (n:ℝ) * ((vector n i).arg - (vector n j).arg - ((l-k:ℤ):ℝ)*(2*Real.pi)) =
      s.lift i k - s.lift j l := by
    simp only [CircleNet.lift,f,p,coord,Disk.circumference,disk,Int.cast_sub]
    ring
  rw [eq] at t
  have g : |s.lift i k - s.lift j l| ≤ 16*(6*width r) :=
    abs_le.mpr ⟨by linarith only [e,k₁,l₂],by linarith only [e,k₂,l₁]⟩
  refine ⟨0,?_⟩
  rw [show shift 0 0 = 0 by simp [shift],add_zero]
  exact close_of_norm (t.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 12))).trans (frame_estimate r)))

theorem frame_mode (hn : threshold (bufferNat (r+1)) ≤ n) (a : s.active = frame n (r+1))
    (f : s.coord = coord n) (p : s.period = (disk n).circumference)
    (v : ∀ x ∈ s.active, (s.n x).1.Nonempty) (x : ℝ) :
    (s.arc x (x+6*width r)).1.Nonempty := by
  obtain ⟨i,m,j,z⟩ := frame_anchor (n := n) (by have := (enough hn).2; omega) (x+3*width r)
  have k : i ∈ s.active := a.symm ▸ frame_mono (by omega : 1 ≤ r+1) m
  have b : i ∈ s.slice x (x+6*width r) := by
    refine s.mem.mpr ⟨k,j,?_⟩
    rw [CircleNet.lift,f,p]
    obtain ⟨l,u⟩ := abs_le.mp z
    constructor <;> linarith [width_low r]
  exact (v i k).mono (Finset.le_sup (f := s.n) b).1

theorem frame_form {p : CircleNet} {u : U}
    (hn : threshold (bufferNat (r+1)) ≤ n) (a : s.period = (disk n).circumference)
    (pad : s.Padding p (6*width r) (frameBound r)) (h : s.Reads u (6*width r) 1) :
    ∃ C : Circuit, C.length = 4 ∧ ValidCircuit (s.joined p) p.active 0 (frameBound r) C ∧
      value C = u := by
  have w : 0 < 6*width r := by linarith [width_low r]
  have q : 16*(6*width r) ≤ s.period := by rw [a]; linarith [width_room hn]
  refine CircleNet.normal_form pad w q (frame_ge r) h.1 h.2.1 (fun t ↦ ?_)
  exact (h.2.1.test h.1.1 w.le (by linarith : t-5*(6*width r)+2*(6*width r) ≤ t)
    (by linarith : t+2*(6*width r) ≤ t+5*(6*width r)) (by linarith)).mpr (h.2.2 t)

end Onsiteability.Tangent
