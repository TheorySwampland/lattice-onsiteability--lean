import Onsiteability.IntervalMargin

/-!
# From the first index test to all actual interval factorizations

The same disk system and the same table of boundary circuits work
simultaneously for every long arc and every allowed division point.
No associator, discrepancy or phase test is postulated here.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {r R : ℕ} {a : Restriction B}

theorem Restriction.assemble_factors (he : Central e) (hd : D.Large R)
    (hR : beltBound (regularBound B r) ≤ R) (ha : a.Agrees D r F s)
    (hi : After.Initial a D r F s) :
    ∃ b : Restriction B, b.cut.inside = a.cut.inside ∧ b.Agrees D R F s ∧
      b.BoundaryValid D R F s ∧
      (∀ g k, (b.boundary g k).length = 4 ∧
        b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k) ∧
      ∀ I : Arc, D.Long R I → ∀ t : ℝ, buffer R ≤ t → t + buffer R ≤ I.length →
        ∃ i : IntervalChoice B, i.split = t ∧ i.Factors b D R I F.cell ∧
          OddEndpoint.Room i R ∧ ∀ g k, i.adjustL g k = 1 ∧ i.adjustR g k = 1 ∧
            (i.first g k).length = 4 ∧ (i.last g k).length = 4 ∧
            i.interval b D R I g k =
              value (cutoff (b.cut.strip D R I.start I.length) (b.boundary g k)) := by
  let m := regularBound B r
  have ge : 2*m+6 ≤ R := (beltBound_clearance hR).2
  have hr : m ≤ R := by omega
  have hw : 8*m*m ≤ R := by
    apply le_trans _ hR
    change 8*m*m ≤ beltBound m
    unfold beltBound
    nlinarith
  obtain ⟨c,ec,_,_,_,p,v,_,_,hc,bc,eq⟩ := assemble_boundary he (hd.lower hr) le_rfl ha hi
  let d := After.extended s c p v
  let b := d.retained D m d.boundary
  have short (g k : B) : (b.boundary g k).length = 4 := (eq g k).1
  have gate (g k : B) :
      ValidCircuit (b.cut.net D R F.cell) (b.cut.belt D R) 0 m (b.boundary g k) := by
    change ValidCircuit ((d.cut.retain D m).net D R F.cell) (d.cut.belt D R) 0 m (d.boundary g k)
    rw [d.cut.retain_net D F.cell hr]
    exact (bc g k).2.1.enlarge (Finset.coe_subset.mpr (Cut.belt_mono hr))
  refine ⟨b,?_,hc.retained hr,bc.retained hd hr,fun g k ↦ ⟨short g k,?_⟩,
    fun I _ t ht te ↦ ?_⟩
  · change c.cut.inside = _
    rw [ec]
    rfl
  · exact (retained_omega (a := d) (cs := d.boundary) hr g k).trans (eq g k).2.2.1
  · obtain ⟨i,ct,hf,room,out⟩ := cut_factors hd (by omega : m+2 ≤ R) hw ht te gate
    refine ⟨i,ct,hf,room,fun g k ↦ ?_⟩
    obtain ⟨x,y,z,w,u⟩ := out g k
    exact ⟨x,y,z.trans (short g k),w.trans (short g k),u⟩

end Onsiteability
