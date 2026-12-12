import Onsiteability.EvenAfterAttachment

/-! # Exact phase comparison once the new slots and paths have been chosen -/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ} {a : Restriction B}
  {i j : IntervalChoice B} {C : B → B → Circuit} {χ : B → B → Bit}
  {A : Finset Site} {V : G →* U}

theorem compare_after (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hb' : (a.withTable C).BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors (a.withTable C) D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (hg' : j.EvenAssociators (a.withTable C) D r I F.cell)
    (hx : i.EndpointSupport a D r I F.cell) (room : Room i r)
    (hχ : Closed χ) (v : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval (a.withTable C) D r I g h * (i.interval a D r I g h)⁻¹) (χ g h))
    (hs : A ⊆ a.cut.belt D r) {p : Collar a.cut D r F.cell} (hp : p.add = partialNet B A)
    (hv : Onsite e (a.cut.inside.sup p.add) V) (hq : ∀ g, DiskQCA p.add a.cut.inside r (V g))
    (ht : ∀ u ∈ A, SpinTwist V (mode 1 u) (label B 1 u)) (P : SlotPath a.cut D r I A i.split) :
    ∃ z : B → B → B → Phase, ∀ g h k l, j.four (a.withTable C) D r I g h k l =
      phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  let b := a.withTable C
  have ha₂ : b.Agrees D r F s := ha
  have h₁ := a.enlarged_agrees s p V ha hv hq
  have h₂ := a.enlarged_boundary s p V ha hb hv
  have h₃ := b.enlarged_agrees s p V ha₂ hv hq
  have h₄ := b.enlarged_boundary s p V ha₂ hb' hv
  obtain ⟨k,_,_,kf,kg,_,eq,_,phase_eq,_⟩ :=
    adjust s he ha hb hs p hp hv ht hf hg hx room P hχ i.cochain
  obtain ⟨jf,jg,pj⟩ := IntervalChoice.enlarged_phase ha₂ hj hg' p hv
  have e' := even_after hd hI hb hb' hf hj v hs hp (k := k) (V := V) P eq
  obtain ⟨z,hz⟩ := IntervalChoice.even_comparison hd hI h₁ h₂ h₃ h₄ rfl rfl kf jf kg jg e'
  refine ⟨z,fun g h u l ↦ ?_⟩
  have w := hz g h u l
  rw [pj,phase_eq] at w
  exact w

end Onsiteability.OddEndpoint
