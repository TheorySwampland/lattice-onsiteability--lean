import Onsiteability.PhaseAfterAttachment

/-!
# Full same-disk comparison, including an odd change of representatives

The formula is an equality for the given two four-operators on the
original disk. The single auxiliary disk is used in the proof and
supplies the otherwise missing room and regular modes. The cochain χ
is fixed by the original relative interval operators.
-/

noncomputable section
namespace Onsiteability.IntervalChoice
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r R : ℕ} {a b : Restriction B}
  {i j : IntervalChoice B}

theorem common_disk_phase (he : Central e) (hd : D.Large R) (hR : regularBound B r ≤ R)
    (hI : D.Long R I) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hb' : b.BoundaryValid D r F s) (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors b D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (hg' : j.EvenAssociators b D r I F.cell) :
    ∃! χ : B → B → Bit, Closed χ ∧
      (∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
        (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) (χ g h)) ∧
      ∃ z : B → B → B → Phase, ∀ g h k l, j.four b D r I g h k l =
        phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  obtain ⟨C,rfl⟩ := Restriction.same_disk ec ed
  let b := a.withTable C
  have ha' : b.Agrees D r F s := ha
  obtain ⟨u,v,w⟩ := regularBound_spec B r
  have hr : r ≤ R := (Nat.le_add_right r 6).trans (u.trans hR)
  have d := hd.lower hr
  have h := hI.lower hr
  obtain ⟨χ,⟨hχ,deg⟩,uniq⟩ :=
    difference_closed he d h ha hb ha' hb' rfl rfl hf hj hg hg'
  refine ⟨χ,⟨hχ,deg,?_⟩,fun y hy ↦ uniq y ⟨hy.1,hy.2.1⟩⟩
  let c := a.retained D r a.boundary
  have hc : c.Agrees D R F s := ha.retained hr
  have bc : c.BoundaryValid D R F s := hb.retained hd hr
  have bc' : (c.withTable C).BoundaryValid D R F s := hb'.retained hd hr
  have hs : innerBand D r ⊆ c.cut.belt D R := Cut.inner_subset (d := a.cut) ha.1 (u.trans hR)
  obtain ⟨p,V,hp,hv,hq,ht⟩ :=
    RegularNet.action s he F.cell hc.1 hs (a.cut.retain_empty D r) (w.trans hR)
  obtain ⟨m,ct,hm,room,hx,me,_,eq,_,mi⟩ := automatic_support hd (v.trans hR) hI ha hb hf
    hI.midpoint.1 hI.midpoint.2
  obtain ⟨n,_,hn,_,_,ne,_,eq',_,nj⟩ := automatic_support hd (v.trans hR) hI ha' hb' hj
    hI.midpoint.1 hI.midpoint.2
  obtain ⟨P⟩ := slot_path d (v.trans hR) hs hI
    (by rw [ct]; exact hI.midpoint.1 : buffer R ≤ m.split) (by rw [ct]; exact hI.midpoint.2)
  have grown (x y : B) : EndDegree (c.cut.capRegion D R F.cell I.start)
      (n.interval (c.withTable C) D R I x y * (m.interval c D R I x y)⁻¹) (χ x y) := by
    obtain ⟨_,_,k,e'⟩ := difference_factors d h hb hb' rfl rfl hf hj x y
    have mv := (deg x y).grow_pair (a.cut.separate_caps F.cell h)
      (c.cut.separate_caps F.cell hI) (a.cut.retain_cap D F.cell (v.trans hR) _)
      (a.cut.retain_cap D F.cell (v.trans hR) _) k e'
    have e₁ : n.interval (c.withTable C) D R I = j.interval b D r I := eq'
    have e₂ : m.interval c D R I = i.interval a D r I := eq
    rw [e₁,e₂]
    exact mv
  obtain ⟨z,hz⟩ := compare_after he hd hI hc bc bc' hm hn (me hg) (ne hg')
    hx room hχ grown hs hp hv hq ht P
  have e₁ : n.four (c.withTable C) D R I = j.four b D r I := nj
  have e₂ : m.four c D R I = i.four a D r I := mi
  rw [e₁,e₂] at hz
  exact ⟨z,hz⟩

end Onsiteability.IntervalChoice
