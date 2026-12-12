import Onsiteability.ChangeCircuit
import Onsiteability.ParallelTables

/-!
# Keeping both interval calculations when making room for a change of lifts

The added onsite representation is identical on both systems. Enlarging
the comparison collar does not change either original table or a supplied
four-operator. The new half schedules can be chosen at the midpoint.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r R : ℕ} {a : Restriction B} {d : Cut}

theorem Cut.retain_slots (d : Cut) (D : Disk) (hr : r ≤ R) :
    ∀ i ∈ innerBand D R, (d.retain D r).pad i = none := by
  intro i hi
  have n : i ∉ d.belt D r := fun k ↦
    Finset.disjoint_right.mp (d.inner_disjoint D R) hi (belt_mono hr k)
  exact ite_eq_right n

namespace Restriction

def backed (a : Restriction B) (d : Cut) (s : Section e) (V : G →* U) : Restriction B :=
  ⟨d,padLift s a.disk V,a.boundary⟩

theorem backing (hd : D.Large R) (hR : beltBound r ≤ R)
    (p : Collar (d.retain D r) D R F.cell) {V : G →* U} (hv : Onsite e (d.inside.sup p.add) V)
    (hq : ∀ g, DiskQCA p.add d.inside R (V g)) (ec : a.cut = d)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) :
    let b := a.backed p.result s V
    b.Agrees D R F s ∧ b.BoundaryValid D R F s ∧
      (∀ g h, b.omegaBoundary D R F s g h = a.omegaBoundary D r F s g h) ∧
      ∀ I : Arc, D.Long R I → ∀ i : IntervalChoice B, i.Factors a D r I F.cell →
        i.EvenAssociators a D r I F.cell →
        ∃ j : IntervalChoice B, j.Factors b D R I F.cell ∧ j.EvenAssociators b D R I F.cell ∧
          j.interval b D R I = i.interval a D r I ∧ j.four b D R I = i.four a D r I ∧
          j.cochain = i.cochain ∧ j.split = I.length/2 ∧ OddEndpoint.Room j R := by
  subst d
  have le : r ≤ R := by have := (beltBound_clearance hR).2; omega
  let c := a.retained D r a.boundary
  have h : c.Agrees D R F s := ha.retained le
  have v : c.BoundaryValid D R F s := hb.retained hd le
  refine ⟨c.enlarged_agrees s p V h hv hq,c.enlarged_boundary s p V h v hv,
    fun g k ↦ (c.enlarged_omega s p V h hv g k).trans (retained_omega le g k),?_⟩
  intro I hI i hf hg
  obtain ⟨j,ct,hj,room,_,z,co,eq,_,f⟩ :=
    IntervalChoice.automatic_support hd hR hI ha hb hf hI.midpoint.1 hI.midpoint.2
  obtain ⟨p₁,p₂,p₃⟩ := IntervalChoice.enlarged_phase h hj (z hg) p hv
  exact ⟨j,p₁,p₂,eq,p₃.trans f,co,ct,room⟩

end Restriction
end Onsiteability
