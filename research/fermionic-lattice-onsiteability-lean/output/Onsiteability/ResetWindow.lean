import Onsiteability.ParallelTrim

/-! # Physical windows around coarse cells at every periodic seam -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture

variable {N s r t a : ℕ} [NeZero N] {i j : Square N}

def view (s r : ℕ) (i : Square N) : Finset Site :=
  window (s*N) (s*r) (shift s (rep i))

def region (net : Site → Region) (s r : ℕ) (i : Square N) := (view s r i).sup net

omit [NeZero N] in
theorem mono (s : ℕ) (i : Square N) (p : r ≤ t) : view s r i ⊆ view s t i :=
  window_mono (Nat.mul_le_mul_left s p) _ _

omit [NeZero N] in
theorem near_mono (i : Square N) (p : r ≤ t) : near N r i ⊆ near N t i :=
  Finset.image_mono _ (box_mono p)

theorem inside (s : ℕ) (h : j ∈ near N t i) : view s r j ⊆ view s (t+r) i := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  rw [view,view,window_shift,shift_add,Nat.mul_add,Nat.add_comm (s*t)]
  exact window_enlarge hz _ _ _

omit [NeZero N] in
theorem scale_bound {z x y : Site} (p : 0 < s) (hx : x ∈ box (s*r))
    (hy : y ∈ box (s*t)) (e : shift s z = x-y) : z ∈ box (r+t) := by
  rw [mem_box] at hx hy ⊢
  have h := congrArg Prod.fst e
  have k := congrArg Prod.snd e
  simp only [shift,Prod.fst_sub,Prod.snd_sub] at h k
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [Nat.mul_add,← Int.natAbs_natCast s,← Int.natAbs_mul,h,Int.natAbs_natCast]
    omega
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_add,← Int.natAbs_natCast s,← Int.natAbs_mul,k,Int.natAbs_natCast]
  omega

theorem outside (p : 0 < s) (d : j ∉ near N (r+t) i) :
    Disjoint (view s r i) (view s t j) := by
  refine Finset.disjoint_left.mpr fun y h k ↦ d ?_
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
  obtain ⟨v,hv,f⟩ := Finset.mem_image.mp k
  obtain ⟨a,ha⟩ := wrap_eq_add (s*N) (shift s (rep i)+u)
  obtain ⟨b,hb⟩ := wrap_eq_add (s*N) (shift s (rep j)+v)
  rw [e] at ha
  rw [f] at hb
  let z := rep j - rep i + (shift N a - shift N b)
  have sub (x y : Site) : shift s (x-y) = shift s x - shift s y := by
    rw [eq_sub_iff_add_eq,← shift_add,sub_add_cancel]
  have l : shift s z = u-v := by
    unfold z
    rw [shift_add,sub,sub,← shift_mul,← shift_mul]
    rw [show shift s (rep i) = y + shift (s*N) a - u from eq_sub_of_add_eq ha,
      show shift s (rep j) = y + shift (s*N) b - v from eq_sub_of_add_eq hb]
    abel
  have q (x : Site) : reduce N (shift N x) = 0 := by simp [reduce,shift]
  exact Finset.mem_image.mpr ⟨z,scale_bound p hu hv l,by simp [z,q]⟩

theorem away {net : Site → Region} (g : Geometric net) (p : 0 < s)
    (d : j ∉ near N (r+t) i) : Disjoint (region net s r i) (region net s t j) :=
  Prod.disjoint_iff.mpr (g.separated.on_sets (outside p d))

end Onsiteability.Face.Reset
