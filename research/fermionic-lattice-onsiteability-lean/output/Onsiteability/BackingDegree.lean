import Onsiteability.PassageThird

/-!
# Place the original homogeneous factors inside the new physical end caps

Both the full interval and its associator keep their operator values.
The added representation commutes with each old interval operator.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {r R : ℕ} {a : Restriction B} {d : Cut}
  {I : Arc} {i : IntervalChoice B} {c : B → B → B → Bit}

theorem Restriction.backing_degree (he : Central e) (hd : D.Large R) (hR : beltBound r ≤ R)
    (q : Collar (d.retain D r) D R F.cell) {V : G →* U} (hv : Onsite e (d.inside.sup q.add) V)
    (ec : a.cut = d) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hI : D.Long R I) (fi : i.Factors a D r I F.cell) (m : i.HasDegree a D r I F.cell c) :
    let b := a.backed q.result s V
    ∃ j : IntervalChoice B, j.Factors b D R I F.cell ∧
      j.interval b D R I = i.interval a D r I ∧
      gamma b.disk (j.interval b D R I) = gamma a.disk (i.interval a D r I) ∧
      ∀ g h k, ∃ u v, EndpointPair (q.result.endRegion D R F.cell I.start)
        (q.result.endRegion D R F.cell (I.start+I.length)) u v ∧
        gamma b.disk (j.interval b D R I) g h k = u*v ∧
        EndDegree (q.result.endRegion D R F.cell I.start) (u*v) (c g h k) := by
  dsimp only
  subst d
  have hr : r ≤ R := by have := (beltBound_clearance hR).2; omega
  obtain ⟨j,_,jf,_,_,_,_,eq,_,_⟩ := IntervalChoice.automatic_support hd hR hI ha hb fi
    hI.midpoint.1 hI.midpoint.2
  have com (z : G) (g k : B) : Commute (V z) (j.interval (a.retained D r a.boundary) D R I g k) :=
    (hv.1 z).commute (jf.interval_range g k).localEven (Prod.disjoint_iff.mp q.disjoint.symm)
  let b := a.backed q.result s V
  have same : j.interval b D R I = i.interval a D r I := eq
  have z : gamma b.disk (j.interval b D R I) = gamma a.disk (i.interval a D r I) := by
    funext g h k
    change gamma (padLift s a.disk V) (j.interval (a.retained D r a.boundary) D R I) _ _ _ = _
    rw [gamma_pad s a.disk V _ com,eq]
  have fj : j.Factors b D R I F.cell :=
    IntervalChoice.enlarged_factors (a := a.retained D r a.boundary) (F := F) s q V jf
  refine ⟨j,fj,same,z,fun g h k ↦ ?_⟩
  obtain ⟨u,v,P,uv⟩ := IntervalChoice.gamma_factors he (hd.lower hr) (hI.lower hr) ha hb fi g h k
  have le (x : ℝ) : a.cut.capRegion D r F.cell x ≤ q.result.endRegion D R F.cell x :=
    (a.cut.capRegion_le D r F.cell x).trans ((a.cut.endpoint_retain F.cell D hR x).trans (q.grow_end x))
  have sep := (q.result.separate_caps F.cell hI).mono
    (q.result.endRegion_le_cap D R F.cell I.start) (q.result.endRegion_le_cap D R F.cell (I.start+I.length))
  have v' := (m g h k).grow_pair (a.cut.separate_caps F.cell (hI.lower hr)) sep (le _) (le _) P uv
  rw [uv] at v'
  exact ⟨u,v,P.mono (le _) (le _),by rw [z,uv],v'⟩

end Onsiteability
