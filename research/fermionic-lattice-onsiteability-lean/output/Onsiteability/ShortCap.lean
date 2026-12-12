import Onsiteability.EvenDegree

/-! # Short angular caps for differences on the same boundary belt -/

noncomputable section
namespace Onsiteability

def shortWidth (r : ℕ) : ℝ := r + 8*(r:ℝ)*r

theorem short_ge (r : ℕ) : (r:ℝ) ≤ shortWidth r := by
  unfold shortWidth
  nlinarith

theorem short_le (r : ℕ) : shortWidth r ≤ buffer r/2 := by
  unfold shortWidth
  nlinarith [buffer_estimate r]

theorem short_space (r : ℕ) : shortWidth r + 8*(10*(r:ℝ)*r) + r ≤ buffer r := by
  unfold shortWidth
  linarith [pentagon_space r]

namespace Cut
variable (d : Cut) (c : Cell) {D : Disk} {r : ℕ} (hd : D.Large r) {I : Arc} {t : ℝ}

def shortCap (t : ℝ) := (d.circle c hd).slice (t-shortWidth r) (t+shortWidth r)

def shortRegion (t : ℝ) := (d.shortCap c hd t).sup (d.net D r c)

def innerArc (I : Arc) := (d.circle c hd).slice (I.start+shortWidth r)
  (I.start+I.length-shortWidth r)

theorem short_subset (t : ℝ) : d.shortCap c hd t ⊆ d.inside :=
  Finset.Subset.trans ((d.circle c hd).slice_sub _ _) Finset.inter_subset_left

theorem short_cap (t : ℝ) : d.shortCap c hd t ⊆ d.capSites D (bufferNat r) t :=
  d.to_cap c hd (bufferNat_le r) (by rw [bufferNat_cast]; linarith [short_le r,buffer_pos r])
    (by rw [bufferNat_cast]; linarith [short_le r,buffer_pos r])

theorem short_le_cap (t : ℝ) : d.shortRegion c hd t ≤ d.capRegion D r c t :=
  Finset.sup_mono (d.short_cap c hd t)

theorem short_first (hI : D.Long r I) :
    d.shortCap c hd I.start ⊆ d.leftArena c hd I :=
  (d.circle c hd).slice_mono (by linarith [short_le r])
    (by linarith [short_le r,hI.1,buffer_pos r])

theorem short_last (hI : D.Long r I) :
    d.shortCap c hd (I.start+I.length) ⊆ d.rightArena c hd I :=
  (d.circle c hd).slice_mono (by linarith [short_le r,hI.1,buffer_pos r])
    (by linarith [short_le r])

theorem short_cover (hI : D.Long r I) :
    d.expanded D r I.start I.length ⊆
      (d.shortCap c hd I.start ∪ d.shortCap c hd (I.start+I.length)) ∪ d.innerArc c hd I := by
  let s := d.circle c hd
  rw [← d.circle_expanded c hd,Finset.union_right_comm]
  unfold shortCap innerArc
  have h := short_le r
  have w : 0 ≤ shortWidth r := le_trans (by positivity) (short_ge r)
  rw [s.slice_split (by linarith) (by linarith [hI.1,buffer_pos r]),
    s.slice_split (by linarith [hI.1,buffer_pos r]) (by linarith)]
  exact s.slice_mono (by linarith [short_ge r]) (by linarith [short_ge r])

theorem inner_separate (hI : D.Long r I) :
    Disjoint (d.ends D r I) (d.innerArc c hd I) := by
  let s := d.circle c hd
  have p : I.length + 4*buffer r ≤ s.period := hI.2
  rw [ends,← d.circle_cap c hd,← d.circle_cap c hd,Finset.disjoint_union_left]
  have e := short_ge r
  have w := buffer_pos r
  exact ⟨s.slice_disjoint (by linarith) (by linarith),
    (s.slice_disjoint (by linarith) (by linarith)).symm⟩

end Cut
end Onsiteability
