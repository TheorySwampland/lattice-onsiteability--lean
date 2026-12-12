import Onsiteability.DeltaSplit
import Onsiteability.IntervalSplit
import Onsiteability.RetainedDisk

/-! # The unchanged interval cochain on the retained disk -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {d : Cut} {c : Cell}

theorem buffer_mono (hr : r ≤ R) : buffer r ≤ buffer R := by
  unfold buffer
  gcongr

theorem Disk.Long.lower (h : D.Long R I) (hr : r ≤ R) : D.Long r I :=
  ⟨by linarith [h.1,buffer_mono hr],by linarith [h.2,buffer_mono hr]⟩

theorem beltBound_clearance (h : beltBound r ≤ R) :
    buffer r ≤ (R:ℝ) ∧ 2*r+6 ≤ R := by
  have e : (beltBound r : ℝ) ≤ R := by exact_mod_cast h
  unfold beltBound at h e
  push_cast at e
  constructor
  · unfold buffer
    nlinarith [sq_nonneg ((r:ℝ)+1)]
  · nlinarith

theorem Cut.strip_widen (d : Cut) (D : Disk) (hr : r ≤ R) (x t : ℝ) :
    d.strip D r x t ⊆ (d.retain D r).strip D R x t := by
  classical
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Disk.collar_mono hr (Finset.mem_filter.mp b).1,(Finset.mem_filter.mp b).2⟩⟩

theorem Cut.slice_widen (d : Cut) (c : Cell) (h : D.Large R) (hr : r ≤ R)
    {x y u v : ℝ} (hx : u ≤ x) (hy : y ≤ v) :
    (d.circle c (h.lower hr)).slice x y ⊆ ((d.retain D r).circle c h).slice u v := by
  apply Finset.Subset.trans ((d.circle c (h.lower hr)).slice_mono hx hy)
  rw [show v = u+(v-u) by ring,d.circle_strip c (h.lower hr),
    (d.retain D r).circle_strip c h]
  exact d.strip_widen D hr u (v-u)

theorem Cut.end_widen (d : Cut) (c : Cell) (h : D.Large R) (hr : r ≤ R) (x : ℝ) :
    d.endRegion D r c x ≤ (d.retain D r).endRegion D R c x := by
  change (d.capSites D r x).sup (d.net D r c) ≤
    ((d.retain D r).capSites D R x).sup ((d.retain D r).net D R c)
  rw [d.retain_net D c hr,← d.circle_cap c (h.lower hr),← (d.retain D r).circle_cap c h]
  have t : (r:ℝ) ≤ R := by exact_mod_cast hr
  exact Finset.sup_mono (d.slice_widen c h hr (by linarith) (by linarith))

theorem Cut.cutoff_retain (hr : r ≤ R) {C : Circuit}
    (h : ValidCircuit (d.net D r c) (d.belt D r) 0 r C) (x t : ℝ) :
    cutoff ((d.retain D r).strip D R x t) C = cutoff (d.strip D r x t) C := by
  apply h.cutoff_eq
  intro i hi
  have a := (Finset.mem_inter.mp hi).2
  simp only [strip,retain,Finset.mem_inter,Disk.band,Finset.mem_filter,a,Disk.collar_mono hr a]

omit [Group B] in
theorem IntervalChoice.retained_interval (hr : r ≤ R)
    (hc : ∀ g k, ValidCircuit (a.cut.net D r c) (a.cut.belt D r) 0 r (a.boundary g k)) :
    i.interval (a.retained D r a.boundary) D R I = i.interval a D r I := by
  funext g k
  simp only [interval,Restriction.retained,Cut.cutoff_retain hr (hc g k)]

theorem Restriction.BoundaryValid.retained (hb : a.BoundaryValid D r F s)
    (h : D.Large R) (hr : r ≤ R) :
    (a.retained D r a.boundary).BoundaryValid D R F s := by
  apply (boundary_iff h).mpr
  intro g k
  rw [retained_omega hr]
  refine ⟨?_,(hb g k).2.2⟩
  change ValidCircuit ((a.cut.retain D r).net D R F.cell) (a.cut.belt D R) 0 R (a.boundary g k)
  rw [a.cut.retain_net D F.cell hr]
  exact (((hb g k).2.1).widen hr).enlarge (Finset.coe_subset.mpr (Cut.belt_mono hr))

end Onsiteability
