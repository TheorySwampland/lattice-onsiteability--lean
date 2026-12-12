import Onsiteability.DiskComparison
import Onsiteability.PhaseTransfer

/-! # What a compatible vanishing witness forces on any measured disk and arc -/

noncomputable section
namespace Onsiteability
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G}

/-- The first cochain measures an associator degree. The second can
be chosen closed and controls the four-operator once the supplied
interval has even associator factors. They are separately quantified. -/
theorem Vanishing.measurements (v : Vanishing s f) (he : Central e) (h : Admissible e f) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ N ≥ r, ∀ D : Disk, D.Large N →
      ∀ b : Restriction B, b.Agrees D r f s → b.BoundaryValid D r f s →
        ∀ I : Arc, D.Long N I → ∀ t : IntervalChoice B, t.Factors b D r I f.cell →
          (∃ ρ : B → B → Bit, t.HasDegree b D r I f.cell (binaryBoundary ρ)) ∧
          (t.EvenAssociators b D r I f.cell →
            ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase, ∀ g h k l,
              t.four b D r I g h k l * phase (correction s χ g h k l) =
                phase (d3 z g h k l)) := by
  obtain ⟨r₀,V⟩ := vanishing_iff_margins.mp v
  refine ⟨r₀,fun r hr ↦ ?_⟩
  obtain ⟨M,m,P⟩ := h.disk_degree he s r
  obtain ⟨T,n,Q⟩ := h.disk_phase he s r
  have u : M ≤ max M T := le_max_left _ _
  have w : T ≤ max M T := le_max_right _ _
  have le := m.trans u
  refine ⟨max M T,le,fun D hd b hb bb I hi t ft ↦ ?_⟩
  obtain ⟨a,ha,ba,k⟩ := V r hr D (hd.lower le)
  have iR := hi.lower le
  obtain ⟨i,_,fi,_⟩ := k I iR _ iR.midpoint.1 iR.midpoint.2
  constructor
  · obtain ⟨d,⟨p,_⟩,_⟩ := IntervalChoice.third_cocycle he (hd.lower le) iR hb bb ft
    obtain ⟨ρ,z⟩ := P D (hd.lower u) a b ha ba hb bb I (hi.lower u) i t fi.1 ft
      (fun _ _ _ ↦ 1) d (fi.2.1.zero iR) p
    refine ⟨ρ,fun g h l ↦ ?_⟩
    have e := p g h l
    rw [z,one_mul] at e
    exact e
  · intro et
    obtain ⟨χ,hχ,z,q⟩ := Q D (hd.lower w) a b ha ba hb bb I (hi.lower w) i t fi.1 fi.2.1 ft et
    refine ⟨χ,hχ,fun x y u ↦ z x y u * i.cochain x y u,fun g h k l ↦ ?_⟩
    rw [q,fi.2.2.2 g h k l,d3_product,map_mul,mul_assoc,mul_assoc,
      ← map_mul,correction_two,map_one,mul_one]

end Onsiteability
