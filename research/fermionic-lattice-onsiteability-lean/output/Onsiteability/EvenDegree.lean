import Onsiteability.DegreeChange

/-! # The even test and the relative two-cocycle -/

noncomputable section
namespace Onsiteability

theorem EndpointPair.even_iff {R S : Region} {x y : U} (h : EndpointPair R S x y)
    (s : Disjoint R S) : EndDegree R (x*y) 1 ↔ LocalEven R x ∧ LocalEven S y := by
  rw [EndDegree.left_iff s h.2.1]
  constructor
  · intro e
    rcases h.2.2 with ⟨p,q⟩ | ⟨p,_⟩
    · exact ⟨⟨h.1,p⟩,h.2.1,q⟩
    · exact (odd_ne_one ((EndDegree.odd_factor h.1 p).unique e)).elim
  · exact fun z ↦ EndDegree.even z.1

theorem EndDegree.grow_pair {A B R S : Region} {x y u : U} {b : Bit}
    (h : EndDegree A u b) (s : Disjoint A B) (t : Disjoint R S)
    (p : A ≤ R) (q : B ≤ S) (a : EndpointPair A B x y) (e : u = x*y) :
    EndDegree R u b := by
  subst u
  have f := h.pair_transport s t a.1 a.2.1
    (Cut.preserves_even (LocalEven.one ⊥).2)
    (by rw [one_act]; exact localAlg_mono p a.1)
    (by rw [one_act]; exact localAlg_mono q a.2.1)
  rw [one_act] at f
  exact f

namespace Cut
theorem endRegion_le_cap (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : ℝ) :
    d.endRegion D r c x ≤ d.capRegion D r c x :=
  Finset.sup_mono (f := d.net D r c) (cap_mono (bufferNat_le r))
end Cut

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ} {a b : Restriction B}
  {i j : IntervalChoice B} {χ : B → B → Bit} {c : Cell}

theorem EvenAssociators.zero (p : i.EvenAssociators a D r I c) (hI : D.Long r I)
    (g h k : B) :
    EndDegree (a.cut.capRegion D r c I.start) (gamma a.disk (i.interval a D r I) g h k) 1 := by
  obtain ⟨e,u,v⟩ := p g h k
  have x := u.mono (a.cut.endRegion_le_cap D r c _)
  have y := v.mono (a.cut.endRegion_le_cap D r c _)
  rw [e,EndDegree.left_iff (a.cut.separate_caps c hI) y.1]
  exact EndDegree.even x

/-- Different boundary tables and endpoint adjustments on the same disk.
Both endpoint associators are even, so the relative degree is closed. -/
theorem difference_closed (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ha' : b.Agrees D r F s) (hb' : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors b D r I F.cell)
    (p : i.EvenAssociators a D r I F.cell) (q : j.EvenAssociators b D r I F.cell) :
    ∃! χ : B → B → Bit, OddEndpoint.Closed χ ∧
      ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
        (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) (χ g h) := by
  obtain ⟨w,t,uniq⟩ := difference_degree hd hI hb hb' ec ed hf hj
  refine ⟨w,⟨binary_closed_iff.mpr ?_,t⟩,fun _ k ↦ uniq _ k.2⟩
  intro g h k
  have u := compare_degree he hd hI ha hb ha' hb' ec ed hf hj t
    (d := fun _ _ _ ↦ 1) (p.zero hI) (d' := fun _ _ _ ↦ 1) (q.zero hI) g h k
  simpa only [one_mul] using u.symm

end IntervalChoice
end Onsiteability
