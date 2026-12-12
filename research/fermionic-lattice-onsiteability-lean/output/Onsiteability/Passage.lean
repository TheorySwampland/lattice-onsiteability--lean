import Onsiteability.CommonComparison
import Onsiteability.CommonDiskPhase
import Onsiteability.LiftPentagon

/-!
# A common coordinate system for transporting one long interval

The actual device net is held fixed at r. The integer j in a support
estimate is measured in units of buffer r. We can choose the test
disk and arc sufficiently large before beginning a comparison.
-/

noncomputable section
namespace Onsiteability

def passageBound (r : ℕ) := 1000 * bufferNat r

theorem passage_ge (r : ℕ) : r ≤ passageBound r := by
  have := bufferNat_le r
  unfold passageBound
  omega

structure Passage where
  D : Disk
  I : Arc
  d : Cut
  c : Cell
  r : ℕ
  large : D.Large (passageBound r)
  long : D.Long (passageBound r) I

namespace Passage
variable (p : Passage)

def n := p.d.net p.D p.r p.c
def a := p.I.start
def b := p.I.start + p.I.length
def mid := p.I.start + p.I.length/2
def w := buffer p.r
def radius (j : ℕ) := j * bufferNat p.r
def sites (j : ℕ) (x y : ℝ) := p.d.expanded p.D (p.radius j) x (y-x)
def region (j : ℕ) (x y : ℝ) := (p.sites j x y).sup p.n
def Local (j : ℕ) (x y : ℝ) (u : U) := LocalEven (p.region j x y) u
def Motion (k : ℕ) (u : U) := Bidirectional p.n p.d.inside (k*(p.r*p.r)) u

theorem geo : Geometric p.n := p.d.geometric p.c p.D p.r
theorem hd : p.D.Large p.r := p.large.lower (passage_ge _)
theorem hi : p.D.Long p.r p.I := p.long.lower (passage_ge _)
theorem pos : 0 < p.w := buffer_pos _
theorem small : (p.r:ℝ) ≤ p.w := by
  unfold w
  linarith [short_ge p.r,short_le p.r,buffer_pos p.r]

theorem radius_cast (j : ℕ) : (p.radius j : ℝ) = j*p.w := by simp [radius,w]

theorem radius_le {j : ℕ} (h : j ≤ 1000) : p.radius j ≤ passageBound p.r :=
  Nat.mul_le_mul_right _ h

theorem room : 2000*p.w ≤ p.mid-p.a ∧ 2000*p.w ≤ p.b-p.mid ∧
    p.b+4000*p.w ≤ p.a+p.D.circumference := by
  have v := p.long
  have b₀ : 1000*p.w ≤ buffer (passageBound p.r) := by
    have t : (passageBound p.r:ℝ) ≤ buffer (passageBound p.r) := by
      rw [← bufferNat_cast]
      exact_mod_cast bufferNat_le _
    simpa only [passageBound,Nat.cast_mul,Nat.cast_ofNat,bufferNat_cast,w] using t
  unfold mid a b
  exact ⟨by linarith [v.1],by linarith [v.1],by linarith [v.2]⟩

theorem radius_room {j : ℕ} (h : j ≤ 1000) : 2*(p.radius j:ℝ) ≤ p.D.radius := by
  have t := (p.large.lower (p.radius_le h)).margin
  linarith

theorem sub (j : ℕ) (x y : ℝ) : p.sites j x y ⊆ p.d.inside := Finset.inter_subset_left

theorem as_slice {j : ℕ} (h : j ≤ 1000) (x y : ℝ) :
    (p.d.circle p.c (p.large.lower (p.radius_le h))).slice (x-j*p.w) (y+j*p.w) =
      p.sites j x y := by
  rw [← p.radius_cast j,show y+(p.radius j:ℝ) = x+(y-x)+p.radius j by ring,
    p.d.circle_expanded]
  rfl

end Passage
end Onsiteability
