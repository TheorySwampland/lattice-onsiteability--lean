import Onsiteability.RegularBand

/-! # Making either correction on a previously fixed band -/

noncomputable section
namespace Onsiteability.RegularNet.Band
open OddEndpoint
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {D : Disk} {d : Cut} {r R : ℕ} {I : Arc} {a : Restriction B} {i : IntervalChoice B}
  (p : Band e d D r R f.cell) (he : Central e) (hd : D.Large R) (ec : a.cut = d)
  (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s) (hI : D.Long R I)
  (fi : i.Factors a D r I f.cell)

include p hd hI in
theorem path {t : ℝ} (ct : t = I.length/2) :
    Nonempty (SlotPath (d.retain D r) D R I (innerBand D r) t) :=
  slot_path (hd.lower p.le) p.width p.sub hI
    (by rw [ct]; exact hI.midpoint.1) (by rw [ct]; exact hI.midpoint.2)

include he hd ec ha hb hI fi

theorem zero {χ : B → B → Bit} (m : i.HasDegree a D r I f.cell (binaryBoundary χ)) :
    ∃ j : IntervalChoice B, j.Factors (p.extend s a) D R I f.cell ∧
      j.HasDegree (p.extend s a) D R I f.cell (fun _ _ _ ↦ 1) := by
  subst d
  let b := a.retained D r a.boundary
  have u : b.Agrees D R f s := ha.retained p.le
  have v : b.BoundaryValid D R f s := hb.retained hd p.le
  obtain ⟨j,cj,hj,room,_,_,_,eq,_,_⟩ := IntervalChoice.automatic_support hd p.width
    hI ha hb fi hI.midpoint.1 hI.midpoint.2
  obtain ⟨P⟩ := p.path hd hI cj
  have m' := m.retain he hd p.width hI ha hb fi eq
  obtain ⟨k,fk,_,mk⟩ := realize_degree (a := b) (p := p.q) (V := p.total) he hd hI
    u v hj m' p.sub p.net p.onsite p.spread room P χ
  refine ⟨k,fk,fun g h l ↦ ?_⟩
  have z := mk g h l
  dsimp only at z
  have sq : binaryBoundary χ g h l * binaryBoundary χ g h l = 1 := by
    rcases bit_cases (binaryBoundary χ g h l) with t|t <;> simp [t]
  rw [sq] at z
  exact z

theorem correct (ei : i.EvenAssociators a D r I f.cell)
    {χ : B → B → Bit} (hχ : Closed χ) {z : B → B → B → Phase}
    (m : ∀ g h k l, i.four a D r I g h k l * phase (correction s χ g h k l) =
      phase (d3 z g h k l)) :
    ∃ j : IntervalChoice B, j.Valid (p.extend s a) D R I f.cell ∧ j.split = I.length/2 ∧
      j.cochain = z := by
  subst d
  let b := a.retained D r a.boundary
  have u : b.Agrees D R f s := ha.retained p.le
  have v : b.BoundaryValid D R f s := hb.retained hd p.le
  obtain ⟨j,cj,hj,room,x,ej,_,_,_,same⟩ := IntervalChoice.automatic_support hd p.width
    hI ha hb fi hI.midpoint.1 hI.midpoint.2
  obtain ⟨P⟩ := p.path hd hI cj
  obtain ⟨k,ck,zk,_,_,_,_,_,_,valid⟩ := adjust (a := b) (V := p.total) (i := j)
    s he u v p.sub p.q p.net p.onsite p.twist hj (ej ei) x room P hχ z
  refine ⟨k,valid.mpr ?_,ck.trans cj,zk⟩
  rw [← same] at m
  exact m

end Onsiteability.RegularNet.Band
