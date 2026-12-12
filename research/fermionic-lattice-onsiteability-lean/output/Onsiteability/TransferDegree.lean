import Onsiteability.CommonCutDegree
import Onsiteability.ThirdCocycle

/-! # Reading an arbitrary third obstruction against one even choice -/

noncomputable section
namespace Onsiteability
variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.transfer_degree (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B, b.cut = a.cut →
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Factors a D r I f.cell → i.EvenAssociators a D r I f.cell → t.Factors b D r I f.cell →
        ∃ χ : B → B → Bit, t.HasDegree b D r I f.cell (binaryBoundary χ) := by
  obtain ⟨N,le,H⟩ := h.common_cut_degree he s r
  refine ⟨N,le,fun D hd a b ec ha ba hb bb I hI i t fi ei ft ↦ ?_⟩
  obtain ⟨d,⟨m,_⟩,_⟩ := IntervalChoice.third_cocycle he (hd.lower le) (hI.lower le) hb bb ft
  obtain ⟨χ,u⟩ := H D hd a b ec ha ba hb bb I hI i t fi ft (fun _ _ _ ↦ 1) d
    (ei.zero (hI.lower le)) m
  refine ⟨χ,fun g h k ↦ ?_⟩
  have v := m g h k
  rw [u,one_mul] at v
  exact v

end Onsiteability
