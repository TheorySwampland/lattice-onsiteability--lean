import Onsiteability.EvenDegree
import Onsiteability.UniformAdjustment

/-! # The binary degree through changes of bound and genuine onsite extension -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {a : Restriction B} {i j : IntervalChoice B} {b : B → B → B → Bit}

theorem Cut.retain_cap (d : Cut) (D : Disk) (c : Cell) (h : beltBound r ≤ R) (t : ℝ) :
    d.capRegion D r c t ≤ (d.retain D r).capRegion D R c t :=
  (d.capRegion_le D r c t).trans ((d.endpoint_retain c D h t).trans
    ((d.retain D r).endRegion_le_cap D R c t))

theorem Collar.grow_cap {d : Cut} {c : Cell} (p : Collar d D r c) (t : ℝ) :
    d.capRegion D r c t ≤ p.result.capRegion D r c t :=
  Finset.sup_mono_fun fun x _ ↦ p.le_net x

namespace IntervalChoice

/-- The bit is computed using the regional parity of the cap.
The associator is recomputed using the actual cut interval. -/
def HasDegree (i : IntervalChoice B) (a : Restriction B) (D : Disk) (r : ℕ) (I : Arc)
    (c : Cell) (b : B → B → B → Bit) :=
  ∀ g h k, EndDegree (a.cut.capRegion D r c I.start)
    (gamma a.disk (i.interval a D r I) g h k) (b g h k)

theorem HasDegree.retain (v : i.HasDegree a D r I F.cell b)
    (he : Central e) (hd : D.Large R) (hR : beltBound r ≤ R) (hI : D.Long R I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (eq : j.interval (a.retained D r a.boundary) D R I = i.interval a D r I) :
    j.HasDegree (a.retained D r a.boundary) D R I F.cell b := by
  have hr : r ≤ R := by have := (beltBound_clearance hR).2; omega
  intro g h k
  obtain ⟨_,_,q,u⟩ := gamma_factors he (hd.lower hr) (hI.lower hr) ha hb hf g h k
  rw [eq]
  exact (v g h k).grow_pair (a.cut.separate_caps F.cell (hI.lower hr))
    ((a.cut.retain D r).separate_caps F.cell hI)
    (a.cut.retain_cap D F.cell hR _) (a.cut.retain_cap D F.cell hR _) q u

theorem HasDegree.extend (v : i.HasDegree a D r I F.cell b)
    (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (p : Collar a.cut D r F.cell) {V : G →* U} (hv : Onsite e (a.cut.inside.sup p.add) V) :
    i.HasDegree (a.enlarged s p V) D r I F.cell b := by
  have h (x : G) (g k : B) : Commute (V x) (i.interval a D r I g k) :=
    (hv.1 x).commute ((hf.interval_range g k).localEven) (Prod.disjoint_iff.mp p.disjoint.symm)
  intro g k l
  obtain ⟨_,_,q,u⟩ := gamma_factors he hd hI ha hb hf g k l
  change EndDegree (p.result.capRegion D r F.cell I.start)
    (gamma (padLift s a.disk V) (i.interval a D r I) g k l) _
  rw [gamma_pad s a.disk V _ h]
  exact (v g k l).grow_pair (a.cut.separate_caps F.cell hI)
    (p.result.separate_caps F.cell hI) (p.grow_cap _) (p.grow_cap _) q u

end IntervalChoice
end Onsiteability
