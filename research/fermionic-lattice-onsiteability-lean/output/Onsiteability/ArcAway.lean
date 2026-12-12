import Onsiteability.CapFactor

/-!
# The interval away from both enlarged caps

The comparison arena includes the radial excursion of a conjugated
boundary operator. The remaining cone is measured in the physical disk.
-/

noncomputable section
namespace Onsiteability.Cut

variable {D : Disk} {I : Arc} {r : ℕ} (d : Cut) (c : Cell)

def arcPatch (D : Disk) (r : ℕ) (I : Arc) :=
  patch d.inside (d.expanded D r I.start I.length) (r*r)

def away (D : Disk) (r : ℕ) (I : Arc) :=
  d.arcPatch D r I \ d.ends D (bufferNat r) I

theorem away_inside (D : Disk) (r : ℕ) (I : Arc) : d.away D r I ⊆ d.inside :=
  Finset.Subset.trans (Finset.sdiff_subset ..) patch_inside

include c in
theorem arc_excess (hd : D.Large r) {y : Site}
    (hy : y ∈ d.belt D r)
    (m : y ∈ patch d.inside (d.expanded D r I.start I.length) (5*(r*r))) :
    y ∈ d.strip D r I.start I.length ∨ y ∈ d.ends D (r+40*(r*r)) I := by
  obtain ⟨_,z,hz,v⟩ := mem_patch.mp m
  rw [← d.circle_expanded c hd] at hz
  let s := d.circle c hd
  have e := (d.circle_step c hd (5*(r*r))).moved le_rfl hz hy v
  obtain ⟨b,j,p,f⟩ := s.mem.mp e
  have le : r ≤ r+40*(r*r) := by omega
  have eq : (↑(r+40*(r*r):ℕ):ℝ) = r + 8*(↑(5*(r*r):ℕ):ℝ) := by push_cast; ring
  by_cases u : I.start ≤ s.lift y j
  · by_cases w : s.lift y j < I.start + I.length
    · left
      rw [← d.circle_strip c hd]
      exact s.mem.mpr ⟨b,j,u,w⟩
    · right
      apply Finset.mem_union_right
      apply d.to_cap c hd le le_rfl le_rfl
      apply s.mem.mpr
      rw [eq]
      exact ⟨b,j,by linarith,by linarith⟩
  · right
    apply Finset.mem_union_left
    apply d.to_cap c hd le le_rfl le_rfl
    apply s.mem.mpr
    rw [eq]
    exact ⟨b,j,by linarith,by linarith⟩

include c in
theorem away_cone (hd : D.Large r) (I : Arc) :
    let E := patch d.inside (d.away D r I) (4*(r*r))
    (∀ x ∈ E, x ∈ d.belt D r → x ∈ d.strip D r I.start I.length) ∧
    Disjoint (d.ends D r I) E := by
  let E := patch d.inside (d.away D r I) (4*(r*r))
  have sub : E ⊆ patch d.inside (d.expanded D r I.start I.length) (5*(r*r)) := by
    intro y hy
    obtain ⟨a,x,hx,h⟩ := mem_patch.mp hy
    obtain ⟨_,z,hz,u⟩ := mem_patch.mp (Finset.mem_sdiff.mp hx).1
    have w := close_add u h
    rw [show r*r+4*(r*r) = 5*(r*r) by omega] at w
    exact mem_patch.mpr ⟨a,z,hz,w⟩
  have sep : Disjoint (d.ends D (r+40*(r*r)) I) E := by
    apply Finset.disjoint_left.mpr
    intro y hy ey
    obtain ⟨_,x,hx,h⟩ := mem_patch.mp ey
    have u : r+40*(r*r)+8*(4*(r*r)) ≤ bufferNat r := by unfold bufferNat; nlinarith
    have room : 2*(bufferNat r:ℝ) ≤ D.radius := by
      rw [bufferNat_cast]
      unfold Disk.Large at hd
      linarith [buffer_pos r]
    exact (Finset.mem_sdiff.mp hx).2 (patch_ends u room
      (mem_patch.mpr ⟨d.away_inside D r I hx,y,hy,close_rev h⟩))
  exact ⟨fun y hy hb ↦ (d.arc_excess c hd hb (sub hy)).resolve_right
    (Finset.disjoint_right.mp sep hy),sep.mono_left (ends_mono (by omega))⟩

end Onsiteability.Cut
