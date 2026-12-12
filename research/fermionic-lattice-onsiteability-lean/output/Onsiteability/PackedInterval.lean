import Onsiteability.PackedDisk

/-! # Actual cutoffs, homogeneous endpoint pairs and both prescribed halves -/

noncomputable section
namespace Onsiteability

def IntervalChoice.recode {B : Type} (i : IntervalChoice B) (w : U) : IntervalChoice B :=
  { adjustL := fun g h ↦ act w (i.adjustL g h)
    adjustR := fun g h ↦ act w (i.adjustR g h)
    split := i.split
    first := fun g h ↦ recodeCircuit w (i.first g h)
    last := fun g h ↦ recodeCircuit w (i.last g h)
    gammaL := fun g h k ↦ act w (i.gammaL g h k)
    gammaR := fun g h k ↦ act w (i.gammaR g h k)
    cochain := i.cochain }

theorem IntervalChoice.recode_left {B : Type} (i : IntervalChoice B) (w : U) :
    (i.recode w).leftPart = fun g h ↦ act w (i.leftPart g h) :=
  funext fun _ ↦ funext fun _ ↦ recode_value _ _

namespace CommonDevice.Packing
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {d : Cut} {D : Disk} {r R : ℕ} {I : Arc} {f : Family G} {s : Section e}
  (p : Packing e d D r R f.cell) {a : Restriction B} (ec : a.cut = d.retain D r)
  (hb : a.BoundaryValid D R f s) {i : IntervalChoice B}

include ec

theorem carries_end (z : ℝ) :
    Carries p.w (a.cut.endRegion D R f.cell z)
      ((outerCut D r (Nat.card B)).endRegion D R f.cell z) := by
  rw [ec]
  exact p.carry Finset.inter_subset_left
    (Finset.inter_subset_inter p.valid.2.1 (Finset.Subset.refl (D.cap R z)))

include hb

theorem interval (i : IntervalChoice B) (I : Arc) :
    (i.recode p.w).interval (p.pack s a) D R I = fun g k ↦ act p.w (i.interval a D R I g k) := by
  funext g k
  have u : a.cut.inside ⊆ (outerCut D r (Nat.card B)).inside := by rw [ec]; exact p.valid.2.1
  have q : cutoff ((outerCut D r (Nat.card B)).strip D R I.start I.length) (a.boundary g k) =
      cutoff (a.cut.strip D R I.start I.length) (a.boundary g k) := by
    apply (hb g k).2.1.cutoff_eq
    intro x hx
    have v := (Finset.mem_inter.mp hx).1
    simp only [Cut.strip,Finset.mem_inter,v,u v,true_and]
  change act p.w (i.adjustL g k) * act p.w (i.adjustR g k) *
    value (cutoff ((outerCut D r (Nat.card B)).strip D R I.start I.length)
      (recodeCircuit p.w (a.boundary g k))) = _
  rw [recode_cutoff,q,recode_value,IntervalChoice.interval,act_mul,act_mul]

theorem factors (fi : i.Factors a D R I f.cell) :
    (i.recode p.w).Factors (p.pack s a) D R I f.cell := by
  refine ⟨fi.1,fi.2.1,fun g k ↦ ?_⟩
  obtain ⟨l,o,q,z⟩ := fi.2.2 g k
  refine ⟨l.recode p.change (p.carries_end ec _) (p.carries_end ec _),
    p.circuit ec (A := D.thick R I.start i.split) o,
    p.circuit ec (A := D.thick R (I.start+i.split) (I.length-i.split)) q,?_⟩
  rw [p.interval ec hb,i.recode_left]
  dsimp only
  rw [z,act_mul]
  exact congrArg (act p.w (i.leftPart g k) * ·) (recode_value p.w (i.last g k)).symm

end CommonDevice.Packing
end Onsiteability
