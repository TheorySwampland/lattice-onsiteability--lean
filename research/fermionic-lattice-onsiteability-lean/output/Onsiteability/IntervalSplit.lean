import Onsiteability.ArcSplit
import Onsiteability.Attach
import Onsiteability.ExactDisk

/-!
# Factor the actual cutoff at any admissible split

The two unmodified endpoint adjustments are both one. The fields for
the later tests may then be filled without changing any of these data.
-/

noncomputable section
namespace Onsiteability

variable {B : Type} {D : Disk} {I : Arc} {r R : ℕ}
  {a : Restriction B} {c : Cell} {t : ℝ}

theorem Restriction.cut_factors (hd : D.Large R) (hr : r+2 ≤ R) (hw : 8*r*r ≤ R)
    (ht : buffer R ≤ t) (tb : t + buffer R ≤ I.length)
    (hc : ∀ g h, ValidCircuit (a.cut.net D R c) (a.cut.belt D R) 0 r (a.boundary g h)) :
    ∃ i : IntervalChoice B, i.split = t ∧ i.Factors a D R I c ∧ OddEndpoint.Room i R ∧
      ∀ g h, i.adjustL g h = 1 ∧ i.adjustR g h = 1 ∧
        (i.first g h).length = (a.boundary g h).length ∧
        (i.last g h).length = (a.boundary g h).length ∧
        i.interval a D R I g h =
          value (cutoff (a.cut.strip D R I.start I.length) (a.boundary g h)) := by
  have p := buffer_pos R
  choose P Q A H U V E using fun g h ↦ Cut.split_cutoff (a := I.start) hd
    (by omega : r ≤ R) hw (by linarith : 0 ≤ t) (by linarith : t ≤ I.length) (hc g h)
  let i : IntervalChoice B := {emptyInterval B R with split := t, first := P, last := Q}
  have eq (g h : B) : i.interval a D R I g h =
      value (cutoff (a.cut.strip D R I.start I.length) (a.boundary g h)) := by
    simp [IntervalChoice.interval,i,emptyInterval]
  refine ⟨i,rfl,⟨ht,tb,fun g h ↦ ⟨endpoint_one _ _,U g h,V g h,
    (eq g h).trans (E g h)⟩⟩,?_,fun g h ↦ ⟨rfl,rfl,A g h,H g h,eq g h⟩⟩
  intro g h
  have k := (hc g h).1
  change (P g h).length + 2 ≤ R ∧ (Q g h).length + 2 ≤ R
  rw [A,H]
  omega

theorem Disk.Long.midpoint (h : D.Long R I) :
    buffer R ≤ I.length/2 ∧ I.length/2 + buffer R ≤ I.length := by
  constructor <;> linarith [h.1,buffer_pos R]

end Onsiteability
