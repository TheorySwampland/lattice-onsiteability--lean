import Onsiteability.CircuitPhase

/-!
# Different disk lifts and different boundary tables on a common cut

The scale precedes the disk and the lifts. No circuit for a disk lift,
nor a circuit for the relative change, is requested of the caller.
-/

noncomputable section
namespace Onsiteability
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.common_cut_phase (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B, b.cut = a.cut →
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Factors a D r I f.cell → i.EvenAssociators a D r I f.cell →
        t.Factors b D r I f.cell → t.EvenAssociators b D r I f.cell →
        ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase,
          ∀ g h k l, t.four b D r I g h k l =
            phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  obtain ⟨S,hS,H⟩ := h.common_comparison he s r
  let R := regularBound B S
  have le : S ≤ passageBound R :=
    (Nat.le_add_right S 6).trans ((regularBound_spec B S).1.trans (passage_ge R))
  refine ⟨passageBound R,hS.trans le,fun D hd a b ec ha ba hb bb ↦ ?_⟩
  obtain ⟨q,_,V,_,_,keep,bridge⟩ := H D (hd.lower le) a.cut ha.1
  obtain ⟨ha',ba',_,left⟩ := keep a rfl ha ba
  obtain ⟨hb',bb',_,right⟩ := keep b ec hb bb
  obtain ⟨C,hC⟩ := bridge a b rfl ec ha ba hb bb
  intro I hi i t fi ei ft et
  obtain ⟨j,fj,ej,_,vi,_⟩ := left I (hi.lower le) i fi ei
  obtain ⟨k,fk,ek,_,vt,_⟩ := right I (hi.lower le) t ft et
  obtain ⟨χ,⟨hχ,_,z,eq⟩,_⟩ := IntervalChoice.circuit_phase (C := C) (R := R)
    (a := a.backed q.result s V) (b := b.backed q.result s V)
    he hd le_rfl hi rfl ha' ba' hb' bb' fj ej fk ek (fun g ↦ (hC g).2.1)
      (fun g ↦ (hC g).2.2.2)
  refine ⟨χ,hχ,z,?_⟩
  rw [← vi,← vt]
  exact eq

end Onsiteability
