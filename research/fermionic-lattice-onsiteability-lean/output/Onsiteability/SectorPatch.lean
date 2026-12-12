import Onsiteability.SectorFactors

/-! # Physical neighborhoods of sectors and the restricted change of basis -/

noncomputable section
namespace Onsiteability
variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell}
  {C : Circuit} {p q : U} {t : ℝ}
variable {L j k : ℕ} {b : Blocking L} {W : Circuit}

theorem Cut.patch_sector (c : Cell) (hd : D.Large r) (room : m+8*j ≤ r) :
    patch d.inside (d.sector D m I) j ⊆ d.sector D r I := by
  let s := d.circle c hd
  have l : (m:ℝ)+8*j ≤ r := by exact_mod_cast room
  intro y hy
  obtain ⟨a,x,hx,h⟩ := mem_patch.mp hy
  have t : x ∈ s.slice (I.start-m) (I.start+I.length+m) := by
    rw [show I.start+I.length+(m:ℝ) = I.start-m+(I.length+2*(m:ℝ)) by ring,
      show s = d.circle c hd from rfl,d.circle_strip c hd]
    exact d.strip_widen D (by omega : m ≤ r) _ _ hx
  have v : y ∈ s.active := Finset.mem_inter.mpr ⟨a,Disk.collar_close
    (Disk.band_subset _ _ _ _ (Finset.mem_inter.mp hx).2) h room⟩
  rw [sector,← d.circle_expanded c hd]
  exact s.slice_mono (by linarith) (by linarith) ((d.circle_step c hd j).moved le_rfl t v h)

theorem Blocking.sector_implemented (hd : D.Large r) (room : m+8*(j*j) ≤ r)
    (w : ValidCircuit (b.net c) (b.inside D) 0 j W)
    (a : Implemented (b.net c) ((b.cut D).sector D m I) 0 k p) :
    Implemented ((b.cut D).net D r c) ((b.cut D).sector D r I) 0 (j+k+j)
      (act (value W)⁻¹ p) :=
  pull_sector a w Finset.inter_subset_left (Cut.patch_sector c hd room) ((b.cut D).sector_sub ..)

theorem Blocking.cap_even (hd : D.Large r) (room : m+8*(j*j) ≤ r)
    (w : ValidCircuit (b.net c) (b.inside D) 0 j W)
    (a : LocalEven (((b.cut D).capSites D m t).sup (b.net c)) p) :
    LocalEven ((b.cut D).endRegion D r c t) (act (value W)⁻¹ p) := by
  have l : 2*(r:ℝ) ≤ D.radius := by
    have : (r:ℝ) ≤ buffer r := by rw [← bufferNat_cast]; exact_mod_cast bufferNat_le r
    unfold Disk.Large at hd
    linarith [buffer_pos r]
  have k := (diskQCA_of_circuit (b.net_geometric c) w).both.inv
  apply (k.at_cap (d := b.cut D) (b.net_geometric c) a room l).mono
  apply Finset.sup_mono_fun
  intro x hx
  have y : x ∈ (b.cut D).belt D r :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,Disk.band_subset _ _ _ _
      (Finset.mem_inter.mp hx).2⟩
  exact le_of_eq (belt_same y).symm

end Onsiteability
