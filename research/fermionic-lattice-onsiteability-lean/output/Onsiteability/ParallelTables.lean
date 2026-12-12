import Onsiteability.GaugeComparison
import Onsiteability.ThirdCriterion

/-!
# Two tables of boundary representatives on one and the same disk

All disk and interval actions include the same new representation.
Neither the input circuits nor the chosen two-cochains are identified.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {a b : Restriction B} {i : IntervalChoice B}

def Restriction.withTable (a : Restriction B) (C : B → B → Circuit) : Restriction B :=
  ⟨a.cut,a.disk,C⟩

omit [Group B] in
theorem Restriction.same_disk (ec : b.cut = a.cut) (ed : b.disk = a.disk) :
    ∃ C, b = a.withTable C := by
  cases a
  cases b
  simp only at ec ed
  subst_vars
  exact ⟨_,rfl⟩

theorem IntervalChoice.enlarged_phase (ha : a.Agrees D r F s)
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (p : Collar a.cut D r F.cell) {V : G →* U} (hv : Onsite e (a.cut.inside.sup p.add) V) :
    let a' := a.enlarged s p V
    i.Factors a' D r I F.cell ∧ i.EvenAssociators a' D r I F.cell ∧
      i.four a' D r I = i.four a D r I := by
  let R := a.cut.inside.sup (a.cut.net D r F.cell)
  have h₁ (g k) : LocalEven R (i.leftPart g k) := (hf.left_range g k).localEven
  have h₂ (g k) : LocalEven R (i.interval a D r I g k) := (hf.interval_range g k).localEven
  have h₃ (g k l) : LocalEven R (i.gammaL g k l) :=
    (hg g k l).2.1.mono (Finset.sup_mono Finset.inter_subset_left)
  obtain ⟨eq,_,_,v⟩ := interval_pad s p.disjoint hv
    (fun g ↦ (ha.2 g).1.1.localEven) h₂ h₁ h₃
  refine ⟨enlarged_factors s p V hf,fun g h k ↦ ?_,v⟩
  obtain ⟨e,x,y⟩ := hg g h k
  refine ⟨?_,x.mono (p.grow_end _),y.mono (p.grow_end _)⟩
  change gamma (padLift s a.disk V) (i.interval a D r I) g h k = _
  rw [eq,e]

theorem EndDegree.cancel_cord {R : Region} {u v w : U} {χ : Bit}
    (h : EndDegree R (u*v⁻¹) χ) (p : EndDegree R w χ) (e : Commute v w) :
    EndDegree R (u*(v*w)⁻¹) 1 := by
  rw [e.eq,mul_inv_rev,← mul_assoc]
  have z := h.mul p.inv
  rw [mul_inv_cancel] at z
  exact z

end Onsiteability
