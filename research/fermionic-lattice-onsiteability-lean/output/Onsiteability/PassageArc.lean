import Onsiteability.PassageGeometry

/-! # Place an original belt arc inside any allowed support estimate -/

noncomputable section
namespace Onsiteability.Passage
variable (p : Passage)

def original := p.d.circle p.c p.hd

theorem arc_sub {x y a b : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (l : a-j*p.w ≤ x) (q : y ≤ b+j*p.w) :
    p.original.slice x y ⊆ p.sites j a b := by
  have m : p.r ≤ p.radius j :=
    (bufferNat_le _).trans (Nat.le_mul_of_pos_left _ hj)
  apply Finset.Subset.trans (p.original.slice_mono l q)
  rw [show b+j*p.w = a-j*p.w + (b-a+2*(j*p.w)) by ring,← p.radius_cast]
  unfold original
  rw [p.d.circle_strip]
  exact p.d.strip_widen p.D m _ _

theorem original_first : p.d.firstSites p.D p.r p.I (p.I.length/2) ⊆ p.sites 1 p.a p.mid := by
  rw [Cut.firstSites,← p.d.circle_expanded p.c p.hd]
  exact p.arc_sub le_rfl (by rw [Nat.cast_one,one_mul]; unfold a; linarith [p.small])
    (by rw [Nat.cast_one,one_mul]; unfold mid; linarith [p.small])

theorem original_last : p.d.lastSites p.D p.r p.I (p.I.length/2) ⊆ p.sites 1 p.mid p.b := by
  rw [← p.d.circle_last p.c p.hd]
  exact p.arc_sub le_rfl (by rw [Nat.cast_one,one_mul]; unfold mid; linarith [p.small])
    (by rw [Nat.cast_one,one_mul]; unfold b; linarith [p.small])

theorem original_end (x : ℝ) : p.d.endRegion p.D p.r p.c x ≤ p.region 1 x x := by
  apply Finset.sup_mono
  change p.d.capSites p.D p.r x ⊆ _
  rw [← p.d.circle_cap p.c p.hd]
  exact p.arc_sub le_rfl (by simp; linarith [p.small]) (by simp; exact p.small)

theorem arc_middle {x y : ℝ} (l : p.a+p.w/2 ≤ x) (q : y ≤ p.b-p.w/2) :
    p.original.slice x y ⊆ p.d.middle p.D p.r p.I := by
  rw [← p.d.circle_middle p.c p.hd]
  exact p.original.slice_mono l q

theorem arc_motion {x y : ℝ} {C : Circuit}
    (h : ValidCircuit p.n (p.original.slice x y) 0 p.r C) : p.Motion 1 (value C) := by
  have s : p.original.slice x y ⊆ p.d.inside :=
    (p.original.slice_sub x y).trans Finset.inter_subset_left
  rw [Motion,one_mul]
  exact (diskQCA_of_circuit p.geo (h.enlarge (Finset.coe_subset.mpr s))).both

theorem arc_split {x y t : ℝ} {C : Circuit} (l : x ≤ t) (q : t ≤ y)
    (h : ValidCircuit p.n (p.original.slice x y) 0 p.r C) :
    ∃ P Q : Circuit, ValidCircuit p.n (p.original.slice (x-p.w) (t+p.w)) 0 p.r P ∧
      ValidCircuit p.n (p.original.slice t y) 0 p.r Q ∧ value C = value P * value Q := by
  have m : (p.r:ℝ)*(8*p.r) ≤ p.w := by unfold w buffer; nlinarith [sq_nonneg (p.r:ℝ)]
  obtain ⟨P,Q,_,_,hp,hq,v⟩ :=
    (p.d.circle_step p.c p.hd p.r).split (by positivity) m l q h
  exact ⟨P,Q,hp,hq,v⟩

end Onsiteability.Passage
