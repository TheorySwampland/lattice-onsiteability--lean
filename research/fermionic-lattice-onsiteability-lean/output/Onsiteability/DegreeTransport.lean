import Onsiteability.EndpointDegree

/-! # Transport an actual endpoint degree to the wider cap -/

noncomputable section
namespace Onsiteability

variable {D : Disk} {I : Arc} {d : Cut} {c : Cell} {r j : ℕ}
  {u v : U} {b : Bit}

theorem Cut.capRegion_le (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : ℝ) :
    d.capRegion D r c x ≤ d.endpoint D r c x :=
  Finset.sup_mono (cap_mono (by omega : bufferNat r ≤ 2*bufferNat r))

theorem Cut.separate_caps (d : Cut) (c : Cell) (h : D.Long r I) :
    Disjoint (d.capRegion D r c I.start) (d.capRegion D r c (I.start+I.length)) :=
  (d.separate_endpoints c h).mono (d.capRegion_le D r c _) (d.capRegion_le D r c _)

theorem Cut.cap_degree (hI : D.Long r I)
    (e : ∃ x y : U, EndpointPair (d.capRegion D r c I.start)
      (d.capRegion D r c (I.start+I.length)) x y ∧ u = x*y) :
    ∃! b : Bit, EndDegree (d.capRegion D r c I.start) u b := by
  obtain ⟨x,y,p,rfl⟩ := e
  exact p.degree (d.separate_caps c hI)

theorem Bidirectional.cap_member (p : Bidirectional (d.net D r c) d.inside j v)
    (hd : D.Large r) (m : j ≤ 11*(r*r)) {t : ℝ}
    (h : u.val ∈ localAlg (d.capRegion D r c t)) :
    (Onsiteability.act v u).val ∈ localAlg (d.endpoint D r c t) := by
  have step := bufferNat_step r
  have w := Cut.patch_cap (d := d) (a := t)
    (by omega : bufferNat r + 8*j ≤ 2*bufferNat r) hd.cap_room
  exact localAlg_mono (Finset.sup_mono w)
    (p.forward.patch (d.geometric c D r) p.localEven Finset.inter_subset_left _ h)

theorem EndDegree.wider (h : EndDegree (d.capRegion D r c I.start) u b)
    (hd : D.Large r) (hI : D.Long r I)
    (e : ∃ x y : U, EndpointPair (d.capRegion D r c I.start)
      (d.capRegion D r c (I.start+I.length)) x y ∧ u = x*y)
    (p : Bidirectional (d.net D r c) d.inside j v) (m : j ≤ 11*(r*r)) :
    EndDegree (d.endpoint D r c I.start) (act v u) b := by
  obtain ⟨x,y,q,rfl⟩ := e
  exact h.pair_transport (d.separate_caps c hI) (d.separate_endpoints c hI) q.1 q.2.1
    (Cut.preserves_even p.localEven.2) (p.cap_member hd m q.1) (p.cap_member hd m q.2.1)

theorem EndDegree.inclusion (h : EndDegree (d.capRegion D r c I.start) u b)
    (hd : D.Large r) (hI : D.Long r I)
    (e : ∃ x y : U, EndpointPair (d.capRegion D r c I.start)
      (d.capRegion D r c (I.start+I.length)) x y ∧ u = x*y) :
    EndDegree (d.endpoint D r c I.start) u b := by
  have z := h.wider hd hI e (Bidirectional.identity (d.geometric c D r)) (Nat.zero_le _)
  rw [one_act] at z
  exact z

end Onsiteability
