import Onsiteability.PackedInterval
import Onsiteability.IntervalRange

/-! # The extension of the disk parity cancels the added multiplier in every formula -/

noncomputable section
namespace Onsiteability.CommonDevice.Packing

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {d : Cut} {D : Disk} {r R : ℕ} {I : Arc} {f : Family G} {s : Section e}
  (p : Packing e d D r R f.cell) {a : Restriction B} (ec : a.cut = d.retain D r)
  (ha : a.Agrees D R f s) (hb : a.BoundaryValid D R f s) {i : IntervalChoice B}
  (fi : i.Factors a D R I f.cell) (ei : i.EvenAssociators a D R I f.cell)

include ec hb fi

theorem associator (g h k : B) :
    gamma (p.pack s a).disk ((i.recode p.w).interval (p.pack s a) D R I) g h k =
      act p.w (gamma a.disk (i.interval a D R I) g h k) := by
  have m (z : G) (g k : B) : Commute (p.total z) (i.interval a D R I g k) :=
    (p.onsite.1 z).commute (fi.interval_range g k).localEven
      (Prod.disjoint_iff.mp (p.old_disjoint ec).symm)
  rw [p.interval ec hb]
  exact (recode_gamma p.w (padLift s a.disk p.total) (i.interval a D R I) g h k).trans
    (congrArg (act p.w) (gamma_pad s a.disk p.total _ m g h k))

include ei in
theorem even : (i.recode p.w).EvenAssociators (p.pack s a) D R I f.cell := by
  intro g h k
  obtain ⟨eq,L,T⟩ := ei g h k
  refine ⟨?_,p.change.maps_even (p.carries_end ec _) L,p.change.maps_even (p.carries_end ec _) T⟩
  rw [p.associator ec hb fi,eq,act_mul]
  rfl

include ha ei in
theorem formulas :
    let b := p.pack s a
    let j := i.recode p.w
    j.deltaL b D R I = (fun g h k l ↦ act p.w (i.deltaL a D R I g h k l)) ∧
    delta b.disk (j.interval b D R I) (j.interval b D R I) =
      (fun g h k l ↦ act p.w (delta a.disk (i.interval a D R I) (i.interval a D R I) g h k l)) ∧
    j.four b D R I = (fun g h k l ↦ act p.w (i.four a D R I g h k l)) := by
  dsimp only
  let A := a.cut.inside.sup (a.cut.net D R f.cell)
  have l (g h : B) : LocalEven A (i.leftPart g h) := (fi.2.2 g h).2.1.local_value.mono
    (Finset.sup_mono Finset.inter_subset_left)
  have o (g h : B) : LocalEven A (i.interval a D R I g h) := (fi.interval_range g h).localEven
  have m (g h k : B) : LocalEven A (i.gammaL g h k) :=
    (ei g h k).2.1.mono (Finset.sup_mono Finset.inter_subset_left)
  obtain ⟨_,z,u,v⟩ := interval_pad s (p.old_disjoint ec) p.onsite
    (fun g ↦ (ha.2 g).1.1.localEven) o l m
  unfold IntervalChoice.deltaL IntervalChoice.four
  rw [p.interval ec hb,i.recode_left,← z,← u,← v]
  exact ⟨funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ recode_delta _ _ _ _ _ _ _ _,
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ recode_delta _ _ _ _ _ _ _ _,
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ recode_nu _ _ _ _ _ _ _ _ _⟩

end Onsiteability.CommonDevice.Packing
