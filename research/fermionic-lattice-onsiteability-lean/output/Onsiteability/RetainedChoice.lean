import Onsiteability.IntervalSplit
import Onsiteability.IntervalMargin

/-!
# All arcs for a retained boundary table

An arbitrary table already passing the boundary tests admits honest
half circuits at the wider scale. Valid old readings can also be
transported to that same disk and table.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {D : Disk} {r R : ℕ} {a : Restriction B}

theorem Restriction.retained_choice (hd : D.Large R) (hR : beltBound r ≤ R)
    (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s) :
    let b := a.retained D r a.boundary
    b.Agrees D R f s ∧ b.BoundaryValid D R f s ∧
      (∀ g k, b.omegaBoundary D R f s g k = a.omegaBoundary D r f s g k) ∧
      ∀ I : Arc, D.Long R I →
        (∃ j : IntervalChoice B, j.Factors b D R I f.cell ∧
          ∀ g k, j.adjustL g k = 1 ∧ j.adjustR g k = 1) ∧
        (∀ i : IntervalChoice B, i.Valid a D r I f.cell →
          ∃ j : IntervalChoice B, j.Valid b D R I f.cell) := by
  have h := (beltBound_clearance hR).2
  have hr : r ≤ R := by omega
  have w : 8*r*r ≤ R := by
    apply le_trans _ hR
    unfold beltBound
    nlinarith
  let b := a.retained D r a.boundary
  have gate (g k : B) :
      ValidCircuit (b.cut.net D R f.cell) (b.cut.belt D R) 0 r (b.boundary g k) := by
    change ValidCircuit ((a.cut.retain D r).net D R f.cell) (a.cut.belt D R) 0 r (a.boundary g k)
    rw [a.cut.retain_net D f.cell hr]
    exact (hb g k).2.1.enlarge (Finset.coe_subset.mpr (Cut.belt_mono hr))
  refine ⟨ha.retained hr,hb.retained hd hr,retained_omega hr,fun I hi ↦ ⟨?_,?_⟩⟩
  · obtain ⟨j,_,fj,_,out⟩ := cut_factors (a := b) hd (by omega : r+2 ≤ R) w
      hi.midpoint.1 hi.midpoint.2 gate
    exact ⟨j,fj,fun g k ↦ ⟨(out g k).1,(out g k).2.1⟩⟩
  · intro i fi
    obtain ⟨j,_,fj,_⟩ := fi.move hd hR hi ha hb hi.midpoint.1 hi.midpoint.2
    exact ⟨j,fj⟩

end Onsiteability
