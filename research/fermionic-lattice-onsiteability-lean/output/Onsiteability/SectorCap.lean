import Onsiteability.SectorQuotient

/-! # The quotient belongs to the two physical end caps of the given width -/

noncomputable section
namespace Onsiteability
variable {D : Disk} {I : Arc} {r m : ℕ} {d : Cut} {c : Cell}
  {C : Circuit} {p q : U} {t : ℝ}

def Arc.outside (I : Arc) (D : Disk) : Arc := ⟨I.start + I.length,D.circumference - I.length⟩

def Cut.sector (d : Cut) (D : Disk) (r : ℕ) (I : Arc) : Finset Site :=
  d.expanded D r I.start I.length

theorem Cut.outside_slice (d : Cut) (c : Cell) (hd : D.Large r) (I : Arc) :
    (d.circle c hd).slice (I.start+I.length-r) (I.start+(d.circle c hd).period+r) =
      d.sector D r (I.outside D) := by
  rw [sector,← d.circle_expanded c hd]
  change (d.circle c hd).slice _ (I.start+D.circumference+r) = _
  simp only [Arc.outside]
  rw [show I.start+I.length+(D.circumference-I.length) = I.start+D.circumference by ring]

theorem Cut.sector_quotient (hd : D.Large r) (hi : D.Long r I) (room : 8*m*m ≤ r)
    (hb : ValidCircuit (d.net D r c) (d.belt D r) 0 m C) (eq : value C = q*p)
    (hp : LocalEven ((d.sector D r I).sup (d.net D r c)) p)
    (hq : LocalEven ((d.sector D r (I.outside D)).sup (d.net D r c)) q) :
    LocalEven ((d.ends D r I).sup (d.net D r c))
      (p * (value (cutoff (d.strip D r I.start I.length) C))⁻¹) := by
  have sz : (m:ℝ)*(8*m) ≤ r := by
    rw [mul_comm (m:ℝ)]
    exact_mod_cast room
  have le : I.start + r ≤ I.start + I.length - r := by
    linarith [hi.1,buffer_estimate r,sq_nonneg (r:ℝ)]
  rw [sector,← d.circle_expanded c hd] at hp
  rw [← d.outside_slice c hd] at hq
  have h := (d.circle_step c hd m).sector_quotient (by positivity) sz le hb eq hp hq
  rw [CircleNet.arc,CircleNet.arc,d.circle_cap c hd,d.circle_cap c hd,d.circle_strip c hd,
    ← Finset.sup_union] at h
  exact h

theorem Cut.physical_caps (hd : D.Large r) (hi : D.Long r I)
    (h : Bidirectional (d.net D r c) d.inside m p) (room : m ≤ 11*(r*r))
    (f : LocalEven ((d.ends D r I).sup (d.net D r c)) p) :
    ∃ x y, EndpointPair (d.endRegion D r c I.start) (d.endRegion D r c (I.start+I.length)) x y ∧
      p = x*y := by
  have sep : Disjoint (d.capSites D (2*bufferNat r) I.start)
      (d.capSites D (2*bufferNat r) (I.start+I.length)) :=
    hi.caps.mono Finset.inter_subset_right Finset.inter_subset_right
  have z := bufferNat_le r
  have w : r + 8*m ≤ 2*bufferNat r := by have := bufferNat_step r; omega
  exact patch_factor (d.geometric c D r) Finset.inter_subset_left
    (sep.mono (patch_cap w hd.cap_room) (cap_mono (by omega))) h f

end Onsiteability
