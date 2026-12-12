import Onsiteability.ShortSeparation

/-!
# A narrow factorization of the relative interval operator

The two full circuit tables need only represent the same defects on
the same disk. The cutoff comparison uses inverse action on every
input, including odd operators, on the shortened original arc.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ} {a b : Restriction B} {i j : IntervalChoice B}

theorem inverse_inner (hd : D.Large r) (hI : D.Long r I)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell) (g h : B)
    {X : Op} (hx : X ∈ localAlg ((a.cut.innerArc F.cell hd I).sup (a.cut.net D r F.cell))) :
    conjugate (i.interval a D r I g h)⁻¹ X =
      conjugate (a.omegaBoundary D r F s g h)⁻¹ X := by
  obtain ⟨_,hc,eq⟩ := hb g h
  have ep : LocalEven ((a.cut.ends D r I).sup (a.cut.net D r F.cell))
      (i.adjustL g h * i.adjustR g h) := by
    rw [Cut.ends,Finset.sup_union]
    exact (hf.2.2 g h).1.product
  have fix := ep.inv.fixes ((a.cut.geometric F.cell D r).separated.on_sets
    (a.cut.inner_separate F.cell hd hI)) hx
  have w : (r:ℝ)*(8*r) ≤ shortWidth r := by unfold shortWidth; nlinarith
  have t := ((a.cut.circle_step F.cell hd r).localize (I.start+shortWidth r)
    (I.start+I.length-shortWidth r) (by positivity) w hc.adj hx).2
  rw [add_sub_cancel_right,sub_add_cancel,a.cut.circle_strip,cutoff_adj,
    adjCircuit_value,adjCircuit_value,eq] at t
  rw [interval,mul_inv_rev,conjugate_mul,fix,t]

theorem short_difference (hd : D.Large r) (hI : D.Long r I)
    (ha : a.BoundaryValid D r F s) (hb : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (p : i.Factors a D r I F.cell) (q : j.Factors b D r I F.cell) (g h : B) :
    ∃ x y : U, EndpointPair (a.cut.shortRegion F.cell hd I.start)
      (a.cut.shortRegion F.cell hd (I.start+I.length)) x y ∧
      j.interval b D r I g h * (i.interval a D r I g h)⁻¹ = x*y := by
  have z := q.interval_range g h
  have u := q.on_arc hd g h
  rw [ec] at z u
  have geo := a.cut.geometric F.cell D r
  refine a.cut.factor_short F.cell hd hI (z.mul (p.interval_range g h).inv geo) (by omega)
    (u.mul (p.on_arc hd g h).inv) ?_
  intro X hx
  have m : X ∈ localAlg ((b.cut.innerArc F.cell hd I).sup (b.cut.net D r F.cell)) := by
    rw [ec]
    exact hx
  have e' : b.omegaBoundary D r F s g h = a.omegaBoundary D r F s g h := by
    rw [Restriction.omegaBoundary,Restriction.omegaBoundary,ec,ed]
  rw [conjugate_mul,inverse_inner hd hI ha p g h hx,← e',← inverse_inner hd hI hb q g h m,
    ← conjugate_mul,mul_inv_cancel,conjugate_one]

theorem even_difference (hd : D.Large r) (hI : D.Long r I)
    (ha : a.BoundaryValid D r F s) (hb : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (p : i.Factors a D r I F.cell) (q : j.Factors b D r I F.cell)
    (v : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) 1) :
    ∃ P Q : B → B → U, (∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h)) ∧
      (∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h)) ∧
      j.interval b D r I = fun g h ↦ P g h * Q g h * i.interval a D r I g h := by
  choose P Q k z using short_difference hd hI ha hb ec ed p q
  have f (g h : B) : LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h) ∧
      LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h) := by
    have s := a.cut.separate_caps F.cell hI
    have l := a.cut.short_le_cap F.cell hd I.start
    have r' := a.cut.short_le_cap F.cell hd (I.start+I.length)
    have sep := s.mono l r'
    obtain ⟨x,hx,_⟩ := (k g h).degree sep
    have y := hx.grow_pair sep s l r' (k g h) rfl
    have m := v g h
    rw [z] at m
    have u := y.unique m
    rw [u] at hx
    exact ((k g h).even_iff sep).mp hx
  exact ⟨P,Q,fun g h ↦ (f g h).1,fun g h ↦ (f g h).2,
    funext fun g ↦ funext fun h ↦ mul_inv_eq_iff_eq_mul.mp (z g h)⟩

end Onsiteability.IntervalChoice
