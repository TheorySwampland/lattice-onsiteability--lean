import Onsiteability.LiftedFormula

/-! # Transport the two endpoint factors before evaluating their separate parities -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}
variable {I : Arc} {i : IntervalChoice B} {u : Restriction B}
variable {S : Region} {c : B → B → B → Bit}

theorem IntervalChoice.HasDegree.raised (a : i.HasDegree u D r I f.cell c)
    (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (hu : u.Agrees D r f s) (hb : u.BoundaryValid D r f s) (hi : i.Factors u D r I f.cell)
    (d : Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T) (q : Onsite e T Z)
    (hw : Cut.Preserves w) (dis : Disjoint R S)
    (left : Carries w (u.cut.capRegion D r f.cell I.start) R)
    (right : Carries w (u.cut.capRegion D r f.cell (I.start+I.length)) S)
    (g h k : B) :
    EndDegree R (gamma (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I)) g h k)
      (c g h k) := by
  obtain ⟨x,y,v,t⟩ := IntervalChoice.gamma_factors he hd hI hu hb hi g h k
  have e := a g h k
  rw [t] at e
  rw [hi.raised_gamma d q,t]
  exact e.pair_transport (u.cut.separate_caps f.cell hI) dis v.1 v.2.1 hw
    (left _ v.1) (right _ v.2.1)

theorem Bidirectional.carries_patch (a : Bidirectional m b.inside j w) (g : Geometric m)
    {S : Finset Site} (hs : S ⊆ b.inside) (h : ∀ x ∈ S, n x ≤ m x)
    (p : (patch b.inside S j).sup m ≤ R) : Carries w (S.sup n) R := by
  intro X hx
  exact localAlg_mono p (a.forward.patch g a.localEven hs X
    (localAlg_mono (Finset.sup_mono_fun h) hx))

end Onsiteability
