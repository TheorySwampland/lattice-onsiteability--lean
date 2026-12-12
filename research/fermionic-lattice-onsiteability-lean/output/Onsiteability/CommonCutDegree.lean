import Onsiteability.BackingDegree

/-! # Invariance of the third obstruction under any change of lifts on one cut -/

noncomputable section
namespace Onsiteability
variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.common_cut_degree (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B, b.cut = a.cut →
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Factors a D r I f.cell → t.Factors b D r I f.cell →
        ∀ c d : B → B → B → Bit, i.HasDegree a D r I f.cell c → t.HasDegree b D r I f.cell d →
          ∃ χ : B → B → Bit, ∀ g h k, d g h k = c g h k * binaryBoundary χ g h k := by
  obtain ⟨S,hS,H⟩ := h.common_reference he s r
  have hr : r ≤ S := by have := (beltBound_clearance hS).2; omega
  refine ⟨passageBound S,hr.trans (passage_ge S),fun D hd a b ec ha ba hb bb ↦ ?_⟩
  have hs := hd.lower (passage_ge S)
  obtain ⟨q,_,V,_,_,hv,hq,bridge⟩ := H D hs a.cut ha.1
  obtain ⟨ha',ba',_⟩ := Restriction.backing (a := a) hs hS q hv hq rfl ha ba
  obtain ⟨hb',bb',_⟩ := Restriction.backing (a := b) hs hS q hv hq ec hb bb
  obtain ⟨C,hC⟩ := bridge a b rfl ec ha ba hb bb
  intro I hi i t fi ft c d mi mt
  have hI := hi.lower (passage_ge S)
  obtain ⟨j,fj,_,_,A⟩ :=
    Restriction.backing_degree (a := a) he hs hS q hv rfl ha ba hI fi mi
  obtain ⟨n,fn',_,_,T⟩ :=
    Restriction.backing_degree (a := b) he hs hS q hv ec hb bb hI ft mt
  let p : Passage := ⟨D,I,q.result,f.cell,S,hd,hi⟩
  let a' := a.backed q.result s V
  let b' := b.backed q.result s V
  have x : p.Input s f a' j := ⟨rfl,rfl,ha',ba',fj⟩
  have y : p.Input s f b' n := ⟨rfl,rfl,hb',bb',fn'⟩
  have k : p.Bridge a' b' C := ⟨fun g ↦ (hC g).2.1,fun g ↦ (hC g).2.2.2⟩
  obtain ⟨χ,m,_⟩ := k.relative_degree x y
  choose L R div using fun g ↦ p.division (k.circuit g)
  refine ⟨χ,fun g h l ↦ ?_⟩
  obtain ⟨u,v,P,eq,mu⟩ := A g h l
  obtain ⟨u',v',Q,ew,mv⟩ := T g h l
  have src := k.third_change x y div m g h l P eq mu
  have le (z : ℝ) : q.result.endRegion D S f.cell z ≤ p.region 31 z z :=
    (p.end_le_30 z).trans (Finset.sup_mono (p.sites_mono (by decide) le_rfl le_rfl))
  have tgt := mv.grow_pair p.end_disjoint (p.ends (by decide) (by decide))
    (le p.a) (le p.b) Q rfl
  rw [← ew] at tgt
  exact tgt.unique src

end Onsiteability
