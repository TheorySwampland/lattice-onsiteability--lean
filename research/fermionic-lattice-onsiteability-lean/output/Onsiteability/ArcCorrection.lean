import Onsiteability.Arcwise
import Onsiteability.ComputedCriterion

/-!
# Arcwise corrected measurements suffice on a fixed cut

The representative gates implement the very defect of the supplied
lifts. Both the complete interval and its left half come from the
same factors used to compute the four-operator.
-/

noncomputable section
namespace Onsiteability
open OddEndpoint RegularNet

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G}

theorem vanishing_iff_arc_correction (he : Central e) (h : Admissible e f) :
    Vanishing s f ↔
    ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ d : Cut, ∀ I : Arc, D.Long r I →
      ∃ a : Restriction B, a.cut = d ∧ a.Agrees D r f s ∧
        (∀ g k, ValidCircuit (a.cut.net D r f.cell) (a.cut.belt D r) 0 r (a.boundary g k) ∧
          value (a.boundary g k) = a.omegaBoundary D r f s g k) ∧
        ∃ i : IntervalChoice B, i.Factors a D r I f.cell ∧ i.EvenAssociators a D r I f.cell ∧
          ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase, ∀ g h k l,
            i.four a D r I g h k l * phase (correction s χ g h k l) = phase (d3 z g h k l) := by
  constructor
  · intro v
    obtain ⟨r,hr,H⟩ := (vanishing_iff_computed_correction he).mp v
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,ba,k⟩ := H D hd
    exact ⟨a.cut,fun I hi ↦ ⟨a,rfl,ha,ba,k I hi⟩⟩
  · rintro ⟨r,hr,H⟩
    apply (vanishing_iff_arcwise he h).mpr
    let R := regularBound B r
    have le : r ≤ R := (Nat.le_add_right r 6).trans (regularBound_spec B r).1
    refine ⟨R,hr.trans_le le,fun D hd ↦ ?_⟩
    obtain ⟨d,k⟩ := H D (hd.lower le)
    obtain ⟨I₀,h₀⟩ := (hd.lower le).long_arc
    obtain ⟨_,ea,ha,_⟩ := k I₀ h₀
    have dv : d.Valid D r := ea ▸ ha.1
    obtain ⟨p⟩ := Band.exists_band s he f.cell dv (le_refl R)
    refine ⟨p.q.result,fun I hi ↦ ?_⟩
    obtain ⟨a,ec,u,t,i,fi,ei,χ,hχ,z,w⟩ := k I (hi.lower le)
    have b := (Restriction.boundary_iff (hd.lower le)).mpr t
    obtain ⟨v,v',_⟩ := p.preserves hd ec u b
    obtain ⟨j,fj,_⟩ := p.correct he hd ec u b hi fi ei hχ w
    exact ⟨p.extend s a,rfl,v,v',j,fj⟩

end Onsiteability
