import Onsiteability.PhysicalComparison

/-!
# Four layers for all relative lifts on a given cut

The bound precedes the disk and both systems of lifts. All circuits
use the same fresh band and represent the given operator, phase included.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {F : Family G}

theorem Admissible.change_circuits (h : Admissible e F) (s : Section e) (r : ℕ) :
    ∃ R ≥ r, ∀ D : Disk, D.Large R → ∀ a b : Restriction B,
      a.Agrees D r F s → a.BoundaryValid D r F s →
      b.Agrees D r F s → b.BoundaryValid D r F s → b.cut = a.cut →
      let d := a.cut.retain D r
      (∀ g, LocalEven ((d.belt D R).sup (d.net D R F.cell)) (a.change b g) ∧
        d.IndexOne D R F.cell (a.change b g)) ∧
      ∃ C : B → Circuit, ∀ g, (C g).length = 4 ∧
        ValidCircuit (a.cut.net D r F.cell ⊔ RegularNet.partialNet B (innerBand D R))
          (a.cut.belt D (R+6)) 0 (beltBound R) (C g) ∧
        value (C g) = b.disk g * (a.disk g)⁻¹ := by
  obtain ⟨m,hr,H⟩ := h.physical_cut s r
  let R := m+16*(m*m)
  have le : m ≤ R := Nat.le_add_right _ _
  have sub := hr.trans le
  refine ⟨R,sub,fun D hd a b ha hb ha' hb' ec ↦ ?_⟩
  obtain ⟨W,hw⟩ := H D a.cut ha.1
  have v := Restriction.physical_comparison hd hr (le_refl R) ha hb ha' hb' ec hw
  let d := a.cut.retain D r
  have f : d.Valid D R := Cut.retain_valid ha.1 sub
  have step : 3*(m*m) ≤ 6*(R+1)^2 := by nlinarith
  have S : d.belt D R ⊆ d.inside := Finset.inter_subset_left
  have t (g : B) := Cut.normal_form B hd f (v g).1 step
    ((v g).2.1.forward.shrink S) ((v g).2.1.backward.shrink S) (v g).2.2
  choose C hc using t
  refine ⟨fun g ↦ ⟨(v g).1,(v g).2.2⟩,C,fun g ↦ ?_⟩
  have k := hc g
  rw [show d.net D R F.cell = a.cut.net D r F.cell from a.cut.retain_net D F.cell sub] at k
  exact k

end Onsiteability
