import Onsiteability.RetainedDisk

/-!
# One stabilized disk and the boundary circuits of all its pair defects

The starting assumptions are agreement and the full index test on the
original registers. The retained disk uses exactly those old operators.
It is then enlarged by a genuine reference action. No interval choices
or conclusions about the terminal obstruction are assumed or obtained.
-/

noncomputable section
namespace Onsiteability.Restriction

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {D : Disk} {a : Restriction B} {F : Family G} {r R : ℕ}

theorem prepared (hd : D.Large R) (h₀ : r+6 ≤ R) (h₁ : beltBound r ≤ R)
    (h₂ : 2*Nat.card B ≤ R) (ha : a.Agrees D r F s) (hi : After.Initial a D r F s) :
    ∃ b : Restriction B, b.cut = a.cut.retain D r ∧ b.disk = a.disk ∧ b.Agrees D R F s ∧
      (∀ g k, b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k) ∧
      After.Initial b D R F s ∧ ∃ p : Collar b.cut D R F.cell,
        p.add = RegularNet.partialNet B (innerBand D r) ∧
        ∀ g k, (b.boundary g k).length = 4 ∧
          ValidCircuit (p.result.net D R F.cell) (p.result.belt D R) 0 R (b.boundary g k) ∧
          value (b.boundary g k) = b.omegaBoundary D R F s g k := by
  have hr : r ≤ R := by omega
  obtain ⟨cs,hcs⟩ := ha.defect_circuits (hd.lower hr) hi
  let b := a.retained D r cs
  have hb : b.Agrees D R F s := ha.retained hr
  have sub : innerBand D r ⊆ b.cut.belt D R := Cut.inner_subset (d := a.cut) ha.1 h₀
  let p := RegularNet.collar B F.cell hb.1 sub (a.cut.retain_empty D r) h₂
  have he (g k : B) : b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k :=
    retained_omega hr _ _
  have hc (g k : B) :
      ValidCircuit (p.result.net D R F.cell) (p.result.belt D R) 0 R (b.boundary g k) := by
    have e : p.result.net D R F.cell =
        a.cut.net D r F.cell ⊔ RegularNet.partialNet B (innerBand D r) := by
      rw [Collar.result,p.net_eq]
      exact congrArg (· ⊔ RegularNet.partialNet B (innerBand D r))
        (a.cut.retain_net D F.cell hr)
    rw [e]
    exact ((hcs g k).2.1.widen h₁).enlarge (Finset.coe_subset.mpr (Cut.belt_mono h₀))
  have eq (g k : B) : value (b.boundary g k) = b.omegaBoundary D R F s g k :=
    (hcs g k).2.2.trans (he g k).symm
  refine ⟨b,rfl,rfl,hb,he,fun g k ↦ ?_,p,rfl,fun g k ↦ ⟨(hcs g k).1,hc g k,eq g k⟩⟩
  have loc := retained_support (cs := cs) hi hr g k
  refine ⟨loc,(p.index loc).mp ?_⟩
  rw [← eq]
  exact Cut.belt_index hd (hc g k)

end Onsiteability.Restriction
