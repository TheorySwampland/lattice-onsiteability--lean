import Onsiteability.PackedFormula
import Onsiteability.DegreeExtension

/-! # Recover the same measured degree, endpoint tests and four-operator -/

noncomputable section
namespace Onsiteability.CommonDevice.Packing
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {d : Cut} {D : Disk} {r R : ℕ} {I : Arc} {f : Family G} {s : Section e}
  (p : Packing e d D r R f.cell) {a : Restriction B} (ec : a.cut = d.retain D r)
  (ha : a.Agrees D R f s) (hb : a.BoundaryValid D R f s) {i : IntervalChoice B}
  (fi : i.Factors a D R I f.cell) (ei : i.EvenAssociators a D R I f.cell)

include ec

theorem carries_cap (z : ℝ) :
    Carries p.w (a.cut.capRegion D R f.cell z)
      ((outerCut D r (Nat.card B)).capRegion D R f.cell z) := by
  rw [ec]
  exact p.carry Finset.inter_subset_left
    (Finset.inter_subset_inter p.valid.2.1 (Finset.Subset.refl (D.cap (bufferNat R) z)))

include ha hb

include fi in
theorem degree (he : Central e) (hd : D.Large R) (hi : D.Long R I) {b : B → B → B → Bit}
    (m : i.HasDegree a D R I f.cell b) :
    (i.recode p.w).HasDegree (p.pack s a) D R I f.cell b := by
  intro g h k
  rw [p.associator ec hb fi]
  obtain ⟨u,v,H,eq⟩ := IntervalChoice.gamma_factors he hd hi ha hb fi g h k
  have q := m g h k
  rw [eq] at q ⊢
  obtain ⟨_,_,loc⟩ := p.change
  exact q.pair_transport (a.cut.separate_caps f.cell hi)
    ((outerCut D r (Nat.card B)).separate_caps f.cell hi) H.1 H.2.1 (Cut.preserves_even loc.2)
    (p.carries_cap ec _ _ H.1) (p.carries_cap ec _ _ H.2.1)

include fi ei in
theorem endpoints (z : i.EndpointSupport a D R I f.cell) :
    (i.recode p.w).EndpointSupport (p.pack s a) D R I f.cell := by
  obtain ⟨l,q,_⟩ := p.formulas ec ha hb fi ei
  intro g h k m
  rw [l,q]
  dsimp only
  obtain ⟨x,y⟩ := z g h k m
  refine ⟨p.change.maps_even (p.carries_end ec _) x,?_⟩
  rw [← act_inv,← act_mul]
  exact p.change.maps_even (p.carries_end ec _) y

include fi ei in
theorem four (hd : D.Large R) (hi : D.Long R I) :
    (i.recode p.w).four (p.pack s a) D R I = i.four a D R I := by
  rw [(p.formulas ec ha hb fi ei).2.2]
  funext g h k l
  obtain ⟨z,ez⟩ := IntervalChoice.four_scalar hd hi ha hb fi ei g h k l
  rw [ez]
  exact act_comm (phase_central _ _).symm

theorem valid_choice (hd : D.Large R) (hi : D.Long R I) (v : i.Valid a D R I f.cell) :
    (i.recode p.w).Valid (p.pack s a) D R I f.cell := by
  refine ⟨p.factors ec hb v.1,p.even ec hb v.1 v.2.1,p.endpoints ec ha hb v.1 v.2.1 v.2.2.1,?_⟩
  intro g h k l
  rw [p.four ec ha hb v.1 v.2.1 hd hi]
  exact v.2.2.2 g h k l

end Onsiteability.CommonDevice.Packing
