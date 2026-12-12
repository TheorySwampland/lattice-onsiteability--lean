import Onsiteability.CommonCutPhase
import Onsiteability.PhaseTransfer
import Onsiteability.CorrectionCriterion

/-! # Moving a vanishing test to every even reading on the same cut -/

noncomputable section
namespace Onsiteability
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {f : Family G} {s : Section e}

theorem Admissible.transfer_cut (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B, b.cut = a.cut →
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Valid a D r I f.cell → t.Factors b D r I f.cell → t.EvenAssociators b D r I f.cell →
        ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase,
          ∀ g h k l, t.four b D r I g h k l * phase (correction s χ g h k l) =
            phase (d3 z g h k l) := by
  obtain ⟨N,le,H⟩ := h.common_cut_phase he s r
  refine ⟨N,le,fun D hd a b ec ha ba hb bb I hI i t hi ft et ↦ ?_⟩
  obtain ⟨χ,hχ,z,w⟩ := H D hd a b ec ha ba hb bb I hI i t hi.1 hi.2.1 ft et
  refine ⟨χ,hχ,fun x y u ↦ z x y u * i.cochain x y u,fun g h k l ↦ ?_⟩
  rw [w,hi.2.2.2 g h k l,d3_product,map_mul,mul_assoc,mul_assoc,
    ← map_mul,correction_two,map_one,mul_one]

/-- The first condition on the cut supplies a single system of lifts
and boundary tables with even representatives on every long arc. It
prevents vacuity of the universal test in the second condition. -/
theorem vanishing_iff_common_cut (he : Central e) (h : Admissible e f) :
    Vanishing s f ↔ ∃ r : ℕ, 0 < r ∧ ∃ N ≥ r, ∀ D : Disk, D.Large N → ∃ d : Cut,
      (∃ a : Restriction B, a.cut = d ∧ a.Agrees D r f s ∧ a.BoundaryValid D r f s ∧
        ∀ I : Arc, D.Long N I → ∃ i : IntervalChoice B,
          i.Factors a D r I f.cell ∧ i.EvenAssociators a D r I f.cell) ∧
      (∀ b : Restriction B, b.cut = d → b.Agrees D r f s → b.BoundaryValid D r f s →
        ∀ I : Arc, D.Long N I → ∀ t : IntervalChoice B, t.Factors b D r I f.cell →
          t.EvenAssociators b D r I f.cell → ∃ χ : B → B → Bit, Closed χ ∧
            ∃ z : B → B → B → Phase, ∀ g h k l,
              t.four b D r I g h k l * phase (correction s χ g h k l) = phase (d3 z g h k l)) := by
  constructor
  · rintro ⟨r,hr,H⟩
    obtain ⟨N,le,m⟩ := h.transfer_cut he s r
    refine ⟨r,hr,N,le,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,ba,k⟩ := H D (hd.lower le)
    refine ⟨a.cut,⟨a,rfl,ha,ba,fun I hI ↦ ?_⟩,fun b ec hb bb I hI t ft et ↦ ?_⟩
    · obtain ⟨i,hi⟩ := k I (hI.lower le)
      exact ⟨i,hi.1,hi.2.1⟩
    · obtain ⟨i,hi⟩ := k I (hI.lower le)
      exact m D hd a b ec ha ba hb bb I hI i t hi ft et
  · rintro ⟨r,hr,N,le,H⟩
    apply (vanishing_iff_correction he).mpr
    let R := max N (beltBound r)
    have u : N ≤ R := le_max_left _ _
    refine ⟨R,hr.trans_le (le.trans u),fun D hd ↦ ?_⟩
    obtain ⟨_,⟨a,ec,ha,ba,k⟩,m⟩ := H D (hd.lower u)
    refine ⟨a.retained D r a.boundary,ha.retained (le.trans u),ba.retained hd (le.trans u),
      fun I hI ↦ ?_⟩
    obtain ⟨i,fi,ei⟩ := k I (hI.lower u)
    obtain ⟨χ,hχ,z,w⟩ := m a ec ha ba I (hI.lower u) i fi ei
    obtain ⟨j,_,fj,_,x,ej,_,_,_,eq⟩ := IntervalChoice.automatic_support hd
      (le_max_right N (beltBound r)) hI ha ba fi hI.midpoint.1 hI.midpoint.2
    refine ⟨j,fj,ej ei,x,χ,hχ,z,?_⟩
    rw [eq]
    exact w

end Onsiteability
