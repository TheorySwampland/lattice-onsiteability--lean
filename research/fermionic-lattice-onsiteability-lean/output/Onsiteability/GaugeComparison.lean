import Onsiteability.GaugeHalves

/-!
# Even endpoint changes preserve the class on a common disk

The old and new representatives need only have the same full defects.
They can have different boundary tables, interval operators, division
points, half circuits and choices of endpoint phase.
-/

noncomputable section
namespace Onsiteability.IntervalChoice
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {a b : Restriction B} {i j : IntervalChoice B} {P Q : B → B → U}

theorem left_ratio (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (p : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h))
    (g h k l : B) :
    let O := i.interval a D r I
    ratio a.disk (adjusted O P) (adjusted i.leftPart P) (redefine a.disk O i.gammaL P) g h k l =
      i.four a D r I g h k l := by
  have geo := a.cut.geometric F.cell D r
  have sep := Prod.disjoint_iff.mp (a.cut.separate_endpoints F.cell hI).symm
  have d := (ha.2 g).1.both
  have v := triple_range ha hf g h k
  have u := pair_range ha g h
  rw [← original_ratio hd hI ha hf hg]
  refine ratio_change _ _ _ _ _ i.gammaR g h k l (fun x y z ↦ (hg x y z).1.symm)
    ?_ ?_ ((hf.2.2 k l).2.2.2) ?_ ?_ ?_ ?_
  · exact (hg.pair hd g h k).2.1.commute (v.short_transport hd (by omega) (p (g*h*k) l)) sep
  · exact (d.end_transport hd (by omega) (hg h k l).2.2).commute
      ((d.act (triple_range ha hf h k l) geo).short_transport hd (by omega)
        (p g (h*(k*l)))) sep
  · exact hf.short_at_last hd hI (interval_disk_range ha hf g h) (hf.interval_range g h)
      (by omega) (p (g*h) (k*l)) k l
  · exact hf.short_at_last hd hI u d (by omega) (p h (k*l)) k l
  · exact hf.short_at_last hd hI u (d.act (hf.interval_range h (k*l)) geo)
      (by omega) (p g (h*(k*l))) k l
  · obtain ⟨z,hz⟩ := four_scalar hd hI ha hb hf hg g h k l
    rw [original_ratio hd hI ha hf hg,hz]
    exact phase_central z _

theorem right_invisible (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (p : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h))
    (q : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h))
    {Γ : B → B → B → U}
    (m : ∀ g h k, LocalEven (a.cut.endRegion D r F.cell I.start) (Γ g h k)) (g h k l : B) :
    let O := i.interval a D r I
    ratio a.disk (adjusted O (fun x y ↦ P x y * Q x y)) (adjusted i.leftPart P) Γ g h k l =
      ratio a.disk (adjusted O P) (adjusted i.leftPart P) Γ g h k l := by
  have geo := a.cut.geometric F.cell D r
  have sep := Prod.disjoint_iff.mp (a.cut.separate_endpoints F.cell hI).symm
  have d := (ha.2 g).1.both
  have y := (q g h).mono ((a.cut.short_le_cap F.cell hd _).trans (a.cut.capRegion_le D r F.cell _))
  refine ratio_remove a.disk (i.interval a D r I) (adjusted i.leftPart P) Γ P Q g h k l ?_ ?_ ?_
  · exact (d.short_transport hd (by omega) (q h k)).commute
      ((d.act (hf.interval_range h k) geo).end_transport hd (by omega) (m g (h*k) l)) sep
  · exact y.commute ((hf.interval_range g h).end_transport hd (by omega) (m (g*h) k l)) sep
  · have t := interval_disk_range ha hf g h
    rw [adjusted,act_mul]
    exact (y.commute (t.short_transport hd (by omega) (p k l)) sep).mul_right
      (hf.short_at_first hd hI t (by omega) (q g h) k l)

theorem even_comparison (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ha' : b.Agrees D r F s) (hb' : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hf : i.Factors a D r I F.cell) (hf' : j.Factors b D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (hg' : j.EvenAssociators b D r I F.cell)
    (v : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) 1) :
    ∃ z : B → B → B → Phase, ∀ g h k l,
      j.four b D r I g h k l = phase (d3 z g h k l) * i.four a D r I g h k l := by
  obtain ⟨P,Q,p,q,eq⟩ := even_difference hd hI hb hb' ec ed hf hf' v
  obtain ⟨z,hz,hm⟩ := gauge_phase hd hI ha hf hg ec ed hg' p q eq
  have eq' : j.interval b D r I = adjusted (i.interval a D r I) (fun g h ↦ P g h * Q g h) := eq
  have hv := corrected_delta hd hI ha' hb' ec hf hf' p q eq
  unfold deltaL at hv
  refine ⟨z,fun g h k l ↦ ?_⟩
  change nu b.disk (j.interval b D r I) j.leftPart j.gammaL g h k l = _
  rw [nu_eq_of_delta j.gammaL hv,eq',ed,hz,nu_rephase phase phase_central,
    ← corrected_ratio hd hI ha hf P q hm,right_invisible hd hI ha hf p q hm,
    left_ratio hd hI ha hb hf hg p]

end Onsiteability.IntervalChoice
