import Onsiteability.PassagePhase

/-!
# Signed comparison given an exact circuit for the change of lifts

The cutoff is taken at the wider comparison scale. The values of both
intervals and both four-operators on the right are the original ones.
-/

noncomputable section
namespace Onsiteability
open OddEndpoint Pentagon

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G} {a b : Restriction B} {i t : IntervalChoice B}
  {D : Disk} {r R : ℕ} {I : Arc} {C : B → Circuit}

theorem IntervalChoice.circuit_phase (he : Central e) (hd : D.Large (passageBound R))
    (hR : regularBound B r ≤ R) (hi : D.Long (passageBound R) I) (ec : b.cut = a.cut)
    (ha : a.Agrees D r f s) (ba : a.BoundaryValid D r f s)
    (hb : b.Agrees D r f s) (bb : b.BoundaryValid D r f s)
    (fi : i.Factors a D r I f.cell) (ei : i.EvenAssociators a D r I f.cell)
    (ft : t.Factors b D r I f.cell) (et : t.EvenAssociators b D r I f.cell)
    (vc : ∀ g, ValidCircuit (a.cut.net D r f.cell) (a.cut.belt D r) 0 r (C g))
    (change : ∀ g, b.disk g = value (C g) * a.disk g) :
    let p : Passage := ⟨D,I,a.cut.retain D r,f.cell,R,hd,hi⟩
    ∃! χ : B → B → Bit, Closed χ ∧
      (∀ g k, EndDegree (p.region 30 p.a p.a)
        (t.interval b D r I g k * (lifted a.disk (i.interval a D r I) (p.part C) g k)⁻¹) (χ g k)) ∧
      ∃ z : B → B → B → Phase, ∀ g h k l, t.four b D r I g h k l =
        phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  dsimp only
  let p : Passage := ⟨D,I,a.cut.retain D r,f.cell,R,hd,hi⟩
  obtain ⟨u,v,w⟩ := regularBound_spec B r
  have hr : r ≤ R := (Nat.le_add_right r 6).trans (u.trans hR)
  let a' := a.retained D r a.boundary
  let b' := b.retained D r b.boundary
  have eq : b'.cut = a'.cut := congrArg (fun d : Cut ↦ d.retain D r) ec
  have hs : innerBand D r ⊆ a'.cut.belt D R := Cut.inner_subset (d := a.cut) ha.1 (u.trans hR)
  have vc' (g : B) : ValidCircuit (a'.cut.net D R f.cell) (a'.cut.belt D R) 0 R (C g) := by
    change ValidCircuit ((a.cut.retain D r).net D R f.cell) (a.cut.belt D R) 0 R (C g)
    rw [a.cut.retain_net D f.cell hr]
    exact ((vc g).widen hr).enlarge (Finset.coe_subset.mpr (Cut.belt_mono hr))
  obtain ⟨m,cm,hm,_,_,me,_,om,_,fm⟩ := automatic_support p.hd (v.trans hR) p.hi ha ba fi
    p.hi.midpoint.1 p.hi.midpoint.2
  obtain ⟨n,cn,hn,room,hx,ne,_,on',_,fn'⟩ := automatic_support p.hd (v.trans hR) p.hi hb bb ft
    p.hi.midpoint.1 p.hi.midpoint.2
  obtain ⟨P⟩ := slot_path (p.hd.lower hr) (v.trans hR) hs p.hi
    (by rw [cn]; exact p.hi.midpoint.1 : buffer R ≤ n.split) (by rw [cn]; exact p.hi.midpoint.2)
  obtain ⟨χ,⟨hχ,deg,z,hz⟩,_⟩ := compare_ready he hd hi eq (ha.retained hr) (ba.retained p.hd hr)
    (hb.retained hr) (bb.retained p.hd hr) hm (me ei) hn (ne et) cm cn hx room vc' change hs
      (a.cut.retain_empty D r) (w.trans hR) P
  have read (g k : B) : EndDegree (p.region 30 p.a p.a)
      (t.interval b D r I g k * (lifted a.disk (i.interval a D r I) (p.part C) g k)⁻¹) (χ g k) := by
    rw [← om,← on']
    exact deg g k
  refine ⟨χ,⟨hχ,read,z,?_⟩,fun y hy ↦ ?_⟩
  · rw [← fm,← fn']
    exact hz
  · funext g k
    exact (hy.2.1 g k).unique (read g k)

end Onsiteability
