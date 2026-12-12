import Onsiteability.ThirdCocycle

/-!
# The quotient of any two interval representatives on the same disk

The two tables of boundary circuits are allowed to differ completely.
Only the disk operators and the cut are identified.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i j : IntervalChoice B} {a b : Restriction B}

theorem difference_factors (hd : D.Large r) (hI : D.Long r I)
    (ha : a.BoundaryValid D r F s) (hb : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (p : i.Factors a D r I F.cell) (q : j.Factors b D r I F.cell) (g h : B) :
    ∃ x y : U, EndpointPair (a.cut.capRegion D r F.cell I.start)
      (a.cut.capRegion D r F.cell (I.start+I.length)) x y ∧
      j.interval b D r I g h * (i.interval a D r I g h)⁻¹ = x*y := by
  have z := q.interval_range g h
  have u := q.on_patch hd g h
  rw [ec] at z u
  have geo := a.cut.geometric F.cell D r
  refine Cut.factor_ends hd hI (z.mul (p.interval_range g h).inv geo) (by omega)
    (Cut.trim_difference (u.mul (p.on_patch hd g h).inv) ?_)
  intro X hx
  have m := localAlg_mono (Finset.sup_mono (f := a.cut.net D r F.cell)
    (patch_base (a.cut.away_inside D r I) 0)) hx
  have m' : X ∈ localAlg ((patch b.cut.inside (b.cut.away D r I) 0).sup
      (b.cut.net D r F.cell)) := by rw [ec]; exact m
  have e : b.omegaBoundary D r F s g h = a.omegaBoundary D r F s g h := by
    rw [Restriction.omegaBoundary,Restriction.omegaBoundary,ec,ed]
  rw [inverse_away hd ha p g h (by omega) m,inverse_away hd hb q g h (by omega) m',e]

theorem difference_degree (hd : D.Large r) (hI : D.Long r I)
    (ha : a.BoundaryValid D r F s) (hb : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (p : i.Factors a D r I F.cell) (q : j.Factors b D r I F.cell) :
    ∃! χ : B → B → Bit, ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) (χ g h) := by
  have m (g h : B) := Cut.cap_degree hI (difference_factors hd hI ha hb ec ed p q g h)
  choose χ v using fun g h ↦ (m g h).exists
  refine ⟨χ,v,fun y hy ↦ ?_⟩
  funext g h
  exact (hy g h).unique (v g h)

end Onsiteability.IntervalChoice
