import Onsiteability.Repartition
import Onsiteability.BoundaryAssembly

/-! # Arbitrarily large uniform margins for a compatible vanishing witness -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {t : ℝ}

theorem IntervalChoice.repartition_tests (hd : D.Large R) (hR : beltBound r ≤ R)
    (hI : D.Long R I) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (he : i.EndpointSupport a D r I F.cell) (ht : buffer R ≤ t) (te : t + buffer R ≤ I.length) :
    let a' := a.retained D r a.boundary
    ∃ j : IntervalChoice B, j.split = t ∧ j.Factors a' D R I F.cell ∧ OddEndpoint.Room j R ∧
      j.EvenAssociators a' D R I F.cell ∧ j.EndpointSupport a' D R I F.cell ∧
      j.cochain = i.cochain ∧ j.interval a' D R I = i.interval a D r I ∧
      j.deltaL a' D R I = i.deltaL a D r I ∧ j.four a' D R I = i.four a D r I := by
  have hr : r ≤ R := by have := (beltBound_clearance hR).2; omega
  obtain ⟨j,ct,hj,room,_,_,l,q,v,eq,z,f⟩ := repartition hd hR hI ha hb hf ht te
  have ml := a.cut.end_widen F.cell hd hr I.start
  have mr := a.cut.end_widen F.cell hd hr (I.start + I.length)
  refine ⟨j,ct,hj,room,?_,?_,v,eq,z,f⟩
  · intro g k m
    rw [eq,l,q]
    obtain ⟨e',x,y⟩ := hg g k m
    exact ⟨e',x.mono ml,y.mono mr⟩
  · intro g k m n
    rw [z,eq]
    obtain ⟨x,y⟩ := he g k m n
    exact ⟨x.mono ml,y.mono mr⟩

theorem IntervalChoice.Valid.move (hi : i.Valid a D r I F.cell)
    (hd : D.Large R) (hR : beltBound r ≤ R) (hI : D.Long R I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ht : buffer R ≤ t) (te : t + buffer R ≤ I.length) :
    let a' := a.retained D r a.boundary
    ∃ j : IntervalChoice B, j.split = t ∧ j.Valid a' D R I F.cell ∧ OddEndpoint.Room j R ∧
      j.cochain = i.cochain ∧ j.interval a' D R I = i.interval a D r I ∧
      j.deltaL a' D R I = i.deltaL a D r I ∧ j.four a' D R I = i.four a D r I := by
  obtain ⟨j,ct,hj,room,hg,he,v,eq,z,f⟩ := repartition_tests hd hR hI ha hb hi.1 hi.2.1
    hi.2.2.1 ht te
  refine ⟨j,ct,⟨hj,hg,he,?_⟩,room,v,eq,z,f⟩
  intro g k m n
  rw [f,v]
  exact hi.2.2.2 g k m n

/-- No a priori slack in the original bound and no preferred split. -/
theorem vanishing_iff_margins :
    Vanishing s F ↔ ∃ r₀ : ℕ, ∀ R ≥ r₀, ∀ D : Disk, D.Large R → ∃ a : Restriction B,
      a.Agrees D R F s ∧ a.BoundaryValid D R F s ∧ ∀ I : Arc, D.Long R I →
        ∀ t : ℝ, buffer R ≤ t → t + buffer R ≤ I.length →
          ∃ i : IntervalChoice B, i.split = t ∧ i.Valid a D R I F.cell ∧ OddEndpoint.Room i R := by
  constructor
  · rintro ⟨r,_,H⟩
    refine ⟨beltBound r,fun R hR D hd ↦ ?_⟩
    have hr : r ≤ R := by have := (beltBound_clearance hR).2; omega
    obtain ⟨a,ha,hb,w⟩ := H D (hd.lower hr)
    refine ⟨a.retained D r a.boundary,ha.retained hr,hb.retained hd hr,
      fun I hI t ht te ↦ ?_⟩
    obtain ⟨i,hi⟩ := w I (hI.lower hr)
    obtain ⟨j,ct,hj,room,_⟩ := hi.move hd hR hI ha hb ht te
    exact ⟨j,ct,hj,room⟩
  · rintro ⟨r,H⟩
    refine ⟨r+1,by omega,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,w⟩ := H _ (Nat.le_succ r) D hd
    refine ⟨a,ha,hb,fun I hI ↦ ?_⟩
    obtain ⟨i,_,hi,_⟩ := w I hI _ hI.midpoint.1 hI.midpoint.2
    exact ⟨i,hi⟩

end Onsiteability
