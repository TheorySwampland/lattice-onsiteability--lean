import Onsiteability.SectorCap

/-! # Actual endpoint factors reconciling two sector circuits with the boundary cutoff -/

noncomputable section
namespace Onsiteability
variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell}
  {C : Circuit} {p q : U} {t : ℝ}
variable {P H : Circuit} {x y : U}

def Arc.first (I : Arc) (t : ℝ) : Arc := ⟨I.start,t⟩
def Arc.last (I : Arc) (t : ℝ) : Arc := ⟨I.start+t,I.length-t⟩

theorem Cut.sector_sub (d : Cut) (D : Disk) (r : ℕ) (I : Arc) :
    d.sector D r I ⊆ d.belt D r :=
  Finset.inter_subset_inter (Finset.Subset.refl _) (D.band_subset _ _ _)

theorem Cut.sector_mono {J : Arc} (h : I.start ≤ J.start) (k : J.start + J.length ≤ I.start+I.length) :
    d.sector D r J ⊆ d.sector D r I := by
  classical
  refine Finset.inter_subset_inter (Finset.Subset.refl _) fun v hv ↦ ?_
  rw [Disk.thick,Disk.band,Finset.mem_filter] at hv ⊢
  obtain ⟨b,i,q,s⟩ := hv
  exact ⟨b,i,by dsimp; constructor <;> linarith⟩

theorem Cut.sector_adjust (hd : D.Large r) (hi : D.Long r I) (room : 8*m*m ≤ r)
    (l : 0 ≤ t) (b : t ≤ I.length)
    (hb : ValidCircuit (d.net D r c) (d.belt D r) 0 m C)
    (first : ValidCircuit (d.net D r c) (d.sector D r (I.first t)) 0 r P)
    (last : ValidCircuit (d.net D r c) (d.sector D r (I.last t)) 0 r H)
    (eq : value C = q*(value P*value H))
    (hq : LocalEven ((d.sector D r (I.outside D)).sup (d.net D r c)) q) :
    ∃ x y, EndpointPair (d.endRegion D r c I.start) (d.endRegion D r c (I.start+I.length)) x y ∧
      x*y*value (cutoff (d.strip D r I.start I.length) C) = value P * value H := by
  have p := first.enlarge (Finset.coe_subset.mpr (show d.sector D r (I.first t) ⊆
    d.sector D r I from sector_mono le_rfl (add_le_add_right b I.start)))
  have t' := last.enlarge (Finset.coe_subset.mpr (show d.sector D r (I.last t) ⊆
    d.sector D r I from sector_mono (le_add_of_nonneg_right l) (by simp [Arc.last,add_assoc])))
  have f := sector_quotient hd hi room hb eq (p.local_value.mul t'.local_value) hq
  have g := d.geometric c D r
  have sub : d.sector D r I ⊆ d.inside := Finset.inter_subset_left
  have a := (diskQCA_of_circuit g (p.enlarge (Finset.coe_subset.mpr sub))).both
  have z := (diskQCA_of_circuit g (t'.enlarge (Finset.coe_subset.mpr sub))).both
  have e := (diskQCA_of_circuit g ((cutoff_valid hb (d.strip D r I.start I.length)).enlarge
    (Finset.coe_subset.mpr (show d.strip D r I.start I.length ⊆ d.inside from
      Finset.inter_subset_left)))).both
  have mr : m ≤ r := by nlinarith
  have w : r*r+r*r+m*m ≤ 11*(r*r) := by have := Nat.mul_le_mul mr mr; omega
  obtain ⟨x,y,h,a'⟩ := physical_caps hd hi ((a.mul z g).mul e.inv g) w f
  exact ⟨x,y,h,by rw [← a',inv_mul_cancel_right]⟩

end Onsiteability
