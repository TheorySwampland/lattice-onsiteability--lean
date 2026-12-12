import Onsiteability.ShortCap

/-! # Opposite-end commutation for the actual short ratio factors -/

noncomputable section
namespace Onsiteability.Cut

variable (d : Cut) (c : Cell) {D : Disk} {r j k : ℕ} (hd : D.Large r) {I : Arc} {t : ℝ}

theorem short_far_first (hI : D.Long r I)
    (q : t + buffer r ≤ I.length) (m : j+k ≤ 10*(r*r)) :
    Disjoint (patch d.inside (d.firstSites D r I t) j)
      (patch d.inside (d.shortCap c hd (I.start+I.length)) k) := by
  rw [firstSites,← d.circle_expanded c hd,shortCap]
  have p : (↑(j+k:ℕ):ℝ) ≤ 10*r*r := by rw [mul_assoc]; exact_mod_cast m
  apply patch_separate
  apply (d.circle_step c hd (j+k)).not_close
  · linarith [short_space r]
  · change _ ≤ _ + D.circumference
    linarith [hI.2,short_space r,buffer_pos r]

theorem short_far_last (hI : D.Long r I)
    (l : buffer r ≤ t) (m : j+k ≤ 10*(r*r)) :
    Disjoint (patch d.inside (d.shortCap c hd I.start) j)
      (patch d.inside (d.lastSites D r I t) k) := by
  rw [← d.circle_last c hd,shortCap]
  have p : (↑(j+k:ℕ):ℝ) ≤ 10*r*r := by rw [mul_assoc]; exact_mod_cast m
  apply patch_separate
  apply (d.circle_step c hd (j+k)).not_close
  · linarith [short_space r]
  · change _ ≤ _ + D.circumference
    linarith [hI.2,short_space r,buffer_pos r]

theorem short_separate (hI : D.Long r I) (m : j ≤ 11*(r*r)) :
    Disjoint (patch d.inside (d.shortCap c hd I.start) j)
      (d.shortCap c hd (I.start+I.length)) := by
  have w : bufferNat r + 8*j ≤ 2*bufferNat r := by have := bufferNat_step r; omega
  have s : patch d.inside (d.shortCap c hd I.start) j ⊆
      d.capSites D (2*bufferNat r) I.start := by
    intro x hx
    obtain ⟨a,y,b,z⟩ := mem_patch.mp hx
    exact patch_cap w hd.cap_room (mem_patch.mpr ⟨a,y,d.short_cap c hd _ b,z⟩)
  exact hI.caps.mono (s.trans Finset.inter_subset_right)
    (((d.short_cap c hd _).trans (cap_mono (show bufferNat r ≤ 2*bufferNat r by omega))).trans
      Finset.inter_subset_right)

theorem factor_short {u : U} (hI : D.Long r I)
    (p : Bidirectional (d.net D r c) d.inside j u) (m : j ≤ 11*(r*r))
    (h : LocalEven ((d.expanded D r I.start I.length).sup (d.net D r c)) u)
    (f : ∀ X ∈ localAlg ((d.innerArc c hd I).sup (d.net D r c)), conjugate u X = X) :
    ∃ x y : U, EndpointPair (d.shortRegion c hd I.start) (d.shortRegion c hd (I.start+I.length))
      x y ∧ u = x*y := by
  refine patch_factor (d.geometric c D r) (d.short_subset c hd _)
    (d.short_separate c hd hI m) p (h.trim ?_ f)
  rw [← Finset.sup_union]
  exact Finset.sup_mono (d.short_cover c hd hI)

end Onsiteability.Cut
