import Onsiteability.OuterChoice
import Onsiteability.CommonCutDegree
import Onsiteability.CommonCutPhase

/-!
# The disk comparison with no common-cut hypothesis

Both original inside sets, peripheral devices and tables may differ.
Each statement compares the measurements of the two given intervals.
-/

noncomputable section
namespace Onsiteability
open CommonDevice OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.disk_degree (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B,
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Factors a D r I f.cell → t.Factors b D r I f.cell →
        ∀ c d : B → B → B → Bit, i.HasDegree a D r I f.cell c → t.HasDegree b D r I f.cell d →
          ∃ χ : B → B → Bit, ∀ g h k, d g h k = c g h k * binaryBoundary χ g h k := by
  let R := outerBound r (Nat.card B)
  obtain ⟨N,n,H⟩ := h.common_cut_degree he s R
  refine ⟨N,(outer_le (le_refl R)).trans n,fun D hd a b ha ba hb bb ↦ ?_⟩
  obtain ⟨p,x,y,_,u⟩ := Restriction.outer_choice he h (hd.lower n) le_rfl ha ba
  obtain ⟨q,z,v,_,w⟩ := Restriction.outer_choice he h (hd.lower n) le_rfl hb bb
  intro I hi i t fi ft c d mi mt
  obtain ⟨j,fj,_,_,_,mj,_⟩ := u I (hi.lower n) i fi
  obtain ⟨k,fk,_,_,_,mk,_⟩ := w I (hi.lower n) t ft
  exact H D hd (p.pack s (a.retained D r a.boundary)) (q.pack s (b.retained D r b.boundary))
    rfl x y z v I hi j k fj fk c d (mj c mi) (mk d mt)

theorem Admissible.disk_phase (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ N ≥ r, ∀ D : Disk, D.Large N → ∀ a b : Restriction B,
      a.Agrees D r f s → a.BoundaryValid D r f s →
      b.Agrees D r f s → b.BoundaryValid D r f s →
      ∀ I : Arc, D.Long N I → ∀ i t : IntervalChoice B,
        i.Factors a D r I f.cell → i.EvenAssociators a D r I f.cell →
        t.Factors b D r I f.cell → t.EvenAssociators b D r I f.cell →
        ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase,
          ∀ g h k l, t.four b D r I g h k l =
            phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  let R := outerBound r (Nat.card B)
  obtain ⟨N,n,H⟩ := h.common_cut_phase he s R
  refine ⟨N,(outer_le (le_refl R)).trans n,fun D hd a b ha ba hb bb ↦ ?_⟩
  obtain ⟨p,x,y,_,u⟩ := Restriction.outer_choice he h (hd.lower n) le_rfl ha ba
  obtain ⟨q,z,v,_,w⟩ := Restriction.outer_choice he h (hd.lower n) le_rfl hb bb
  intro I hi i t fi ei ft et
  obtain ⟨j,fj,_,_,_,_,mj,_⟩ := u I (hi.lower n) i fi
  obtain ⟨k,fk,_,_,_,_,mk,_⟩ := w I (hi.lower n) t ft
  obtain ⟨ej,_,vj⟩ := mj ei
  obtain ⟨ek,_,vk⟩ := mk et
  rw [← vj,← vk]
  exact H D hd (p.pack s (a.retained D r a.boundary)) (q.pack s (b.retained D r b.boundary))
    rfl x y z v I hi j k fj ej fk ek

end Onsiteability
