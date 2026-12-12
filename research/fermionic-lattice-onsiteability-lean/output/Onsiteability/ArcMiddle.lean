import Onsiteability.PatchCone
import Onsiteability.ArcSplit

/-!
# Clearance of an interior input after both propagations

The first propagation may pass through the interior of the disk.
Only the sites returning to the belt are tested in arc coordinates.
-/

noncomputable section
namespace Onsiteability

theorem buffer_estimate (r : ℕ) : 16*(r:ℝ)*r + 2*r + 1 ≤ buffer r/2 := by
  unfold buffer
  nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]

namespace Cut
variable {d : Cut} {D : Disk} {r : ℕ} {I : Arc}

def middle (d : Cut) (D : Disk) (r : ℕ) (I : Arc) :=
  d.strip D r (I.start + buffer r/2) (I.length - buffer r)

def capSites (d : Cut) (D : Disk) (r : ℕ) (a : ℝ) := d.inside ∩ D.cap r a

def ends (d : Cut) (D : Disk) (r : ℕ) (I : Arc) :=
  d.capSites D r I.start ∪ d.capSites D r (I.start + I.length)

theorem circle_middle (d : Cut) (c : Cell) (h : D.Large r) (I : Arc) :
    (d.circle c h).slice (I.start + buffer r/2) (I.start + I.length - buffer r/2) =
      d.middle D r I := by
  rw [show I.start + I.length - buffer r/2 = I.start + buffer r/2 +
      (I.length - buffer r) by ring,d.circle_strip]
  rfl

theorem circle_cap (d : Cut) (c : Cell) (h : D.Large r) (a : ℝ) :
    (d.circle c h).slice (a-r) (a+r) = d.capSites D r a := by
  rw [show a+(r:ℝ) = a-r + 2*r by ring,d.circle_strip]
  rfl

theorem middle_inside : d.middle D r I ⊆ d.inside := Finset.inter_subset_left

theorem middle_patch (d : Cut) (c : Cell) (h : D.Large r) (ht : D.Long r I) :
    let E := patch d.inside (d.middle D r I) (r*r+r*r)
    (∀ x ∈ E, x ∈ d.belt D r → x ∈ d.strip D r I.start I.length) ∧
    Disjoint (d.ends D r I) E := by
  let s := d.circle c h
  let F := s.slice (I.start+r) (I.start+I.length-r)
  have sub : F ⊆ d.strip D r I.start I.length := by
    rw [← d.circle_strip c h]
    exact s.slice_mono (by simp) (by simp)
  have mb : ∀ y ∈ patch d.inside (d.middle D r I) (r*r+r*r),
      y ∈ d.belt D r → y ∈ F := by
    intro y hy hb
    obtain ⟨_,x,hx,k⟩ := mem_patch.mp hy
    rw [← d.circle_middle c h] at hx
    have u := (d.circle_step c h (r*r+r*r)).moved le_rfl hx hb k
    refine s.slice_mono ?_ ?_ u
    all_goals push_cast; nlinarith [buffer_estimate r]
  have dis : Disjoint (d.ends D r I) F := by
    rw [ends,← d.circle_cap c h,← d.circle_cap c h,Finset.disjoint_union_left]
    have p : I.length + 4*buffer r ≤ s.period := ht.2
    have b : 0 ≤ buffer r := (buffer_pos r).le
    exact ⟨s.slice_disjoint le_rfl (by linarith), (s.slice_disjoint le_rfl (by linarith)).symm⟩
  refine ⟨fun x hx hb ↦ sub (mb x hx hb),Finset.disjoint_left.mpr fun x hx hy ↦ ?_⟩
  have m : x ∈ d.belt D r := by
    rw [ends,← d.circle_cap c h,← d.circle_cap c h] at hx
    exact (Finset.mem_union.mp hx).elim (fun a ↦ s.slice_sub _ _ a) (fun a ↦ s.slice_sub _ _ a)
  exact Finset.disjoint_left.mp dis hx (mb x hy m)

end Cut
end Onsiteability
