import Onsiteability.LatticeAnchor
import Onsiteability.RegularCollar

/-!
# Placing the balancing modes strictly inside the original belt

Every old active device is retained. The new slots use the dormant tag
at sites of the old core which will become part of the widened collar.
Their set and representation are independent of the boundary unitary.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

def innerBand (D : Disk) (r : ℕ) := D.core r \ D.core (r+6)
def beltWidth (r : ℕ) : ℝ := buffer r / 2
def beltBound (r : ℕ) : ℕ := 2000 * (r+1)^2

theorem width_min (r : ℕ) : 50 ≤ beltWidth r := by
  unfold beltWidth buffer
  nlinarith [sq_nonneg (r:ℝ),show (0:ℝ) ≤ r by positivity]

namespace Cut
variable {D : Disk} {r : ℕ} (d : Cut) (B : Type)

def wide (D : Disk) (r : ℕ) := d.belt D r ∪ innerBand D r

theorem inner_disjoint (D : Disk) (r : ℕ) : Disjoint (d.belt D r) (innerBand D r) :=
  (D.collar_disjoint r).symm.mono Finset.inter_subset_right (Finset.sdiff_subset ..)

theorem wide_sub (D : Disk) (r : ℕ) : d.wide D r ⊆ D.collar (r+6) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · have hc := (Finset.mem_inter.mp h).2
    obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp hc
    have e : (r:ℝ) ≤ (↑(r+6:ℕ):ℝ) := by simp
    exact Finset.mem_sdiff.mpr ⟨D.mono e ho,fun k ↦ hn (D.mono (neg_le_neg e) k)⟩
  · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨D.mono (by push_cast; linarith : -(r:ℝ) ≤ (↑(r+6:ℕ):ℝ)) a,b⟩

def interior (h : D.Large r) : CircleNet where
  n := RegularNet.partialNet B (innerBand D r)
  separated := (RegularNet.partial_geometric B _).separated
  active := d.wide D r
  coord x := D.radius * (position x - D.center).arg
  period := D.circumference
  pos := lt_of_lt_of_le (mul_pos (by norm_num) (buffer_pos r)) h.long

theorem interior_fresh (c : Cell) (h : D.Large r) :
    Disjoint (d.circle c h).whole (d.interior B h).whole := by
  refine Finset.disjoint_sup_left.mpr (fun x hx ↦ Finset.disjoint_sup_right.mpr fun y _ ↦ ?_)
  by_cases e : y ∈ innerBand D r
  · have ne : x ≠ y := fun eq ↦ Finset.disjoint_left.mp (d.inner_disjoint D r) hx (eq ▸ e)
    have f := d.geometric c D r x
    have g := RegularNet.partial_geometric B (innerBand D r) y
    exact Prod.disjoint_iff.mpr
      ⟨Finset.disjoint_left.mpr fun z hz hz' ↦ ne (((f.1 z hz).symm).trans (g.1 z hz')),
        Finset.disjoint_left.mpr fun z hz hz' ↦ ne (((f.2 z hz).symm).trans (g.2 z hz'))⟩
  · change Disjoint _ (RegularNet.partialNet B (innerBand D r) y)
    rw [RegularNet.partialNet,ite_eq_right e]
    exact disjoint_bot_right

theorem interior_mode (h : D.Large r) (a : ℝ) :
    ((d.interior B h).arc a (a+beltWidth r)).1.Nonempty := by
  obtain ⟨x,hx,hx',j,hj⟩ := h.anchor (a+beltWidth r/2)
  have he : x ∈ innerBand D r := Finset.mem_sdiff.mpr ⟨hx,hx'⟩
  have hm : x ∈ (d.interior B h).slice a (a+beltWidth r) := by
    refine (d.interior B h).mem.mpr ⟨Finset.mem_union_right _ he,j,?_⟩
    obtain ⟨lo,up⟩ := abs_le.mp hj
    simp only [CircleNet.lift,interior]
    constructor <;> linarith [width_min r]
  have n : ((d.interior B h).n x).1.Nonempty := by
    change (RegularNet.partialNet B (innerBand D r) x).1.Nonempty
    rw [RegularNet.partialNet,ite_eq_left he]
    exact Finset.singleton_nonempty _
  exact n.mono (show (d.interior B h).n x ≤ _ from Finset.le_sup hm).1

end Cut
end Onsiteability
