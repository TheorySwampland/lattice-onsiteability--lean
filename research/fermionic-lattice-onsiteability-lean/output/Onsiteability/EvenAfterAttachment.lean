import Onsiteability.ParallelTables

/-! # Cancel the relative degree by a single pair on the new net -/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ} {a : Restriction B}
  {i j : IntervalChoice B} {C : B → B → Circuit} {χ : B → B → Bit}
  {A : Finset Site} {V : G →* U}

theorem even_after (hd : D.Large r) (hI : D.Long r I)
    (hb : a.BoundaryValid D r F s) (hb' : (a.withTable C).BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors (a.withTable C) D r I F.cell)
    (v : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval (a.withTable C) D r I g h * (i.interval a D r I g h)⁻¹) (χ g h))
    (hs : A ⊆ a.cut.belt D r) {p : Collar a.cut D r F.cell}
    (hp : p.add = partialNet B A) {k : IntervalChoice B}
    (P : SlotPath a.cut D r I A i.split)
    (eq : ∀ g h, k.interval (a.enlarged s p V) D r I g h =
      i.interval a D r I g h * cord χ (mode 1 P.i) (mode 1 P.k) g h) (g h : B) :
    EndDegree (p.result.capRegion D r F.cell I.start)
      (j.interval ((a.withTable C).enlarged s p V) D r I g h *
        (k.interval (a.enlarged s p V) D r I g h)⁻¹) 1 := by
  obtain ⟨x,y,u,t⟩ := IntervalChoice.difference_factors hd hI hb hb' rfl rfl hf hj g h
  have sep := p.result.separate_caps F.cell hI
  have z := (v g h).grow_pair (a.cut.separate_caps F.cell hI) sep (p.grow_cap _) (p.grow_cap _) u t
  have m (w : Site) (hw : w ∈ A) : mode 1 w ∈ (a.cut.inside.sup p.add).1 :=
    (SlotPath.all_le hp hs hw).1 (by simp [slot])
  have l : mode 1 P.i ∈ (p.result.capRegion D r F.cell I.start).1 :=
    (p.result.endRegion_le_cap D r F.cell _).1
      ((SlotPath.end_le hp hs P.start.1 P.start.2).1 (by simp [slot]))
  have q : mode 1 P.k ∈ (p.result.capRegion D r F.cell (I.start+I.length)).1 :=
    (p.result.endRegion_le_cap D r F.cell _).1
      ((SlotPath.end_le hp hs P.finish.1 P.finish.2).1 (by simp [slot]))
  have loc := power_local (pair_local (R := a.cut.inside.sup p.add)
    (m _ P.start.1) (m _ P.finish.1)) (χ g h)
  rw [eq]
  exact z.cancel_cord (cord_degree sep l q (χ g h))
    ((hf.interval_range g h).localEven.commute loc (Prod.disjoint_iff.mp p.disjoint))

end Onsiteability.OddEndpoint
