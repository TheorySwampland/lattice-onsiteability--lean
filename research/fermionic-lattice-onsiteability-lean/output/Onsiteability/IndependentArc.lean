import Onsiteability.CompleteDisk
import Onsiteability.ArcCorrection

/-!
# No common choices between different arcs are needed as input

For the reverse direction we construct compatible data, including a
single disk system and a single boundary table preceding all arcs.
These statements concern only the disk-level parity convention.
-/

noncomputable section
namespace Onsiteability
open CommonDevice OddEndpoint
variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {f : Family G} {s : Section e}

theorem vanishing_iff_independent_arc (he : Central e) (h : Admissible e f) :
    Vanishing s f ↔ ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∀ I : Arc, D.Long r I →
      ∃ a : Restriction B, a.Agrees D r f s ∧ a.BoundaryValid D r f s ∧
        ∃ i : IntervalChoice B, i.Valid a D r I f.cell := by
  constructor
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd I hi ↦ ?_⟩
    obtain ⟨a,ha,ba,k⟩ := H D hd
    exact ⟨a,ha,ba,k I hi⟩
  · rintro ⟨r,hr,H⟩
    obtain ⟨_,l,_,u,_,v,T,w,K⟩ := h.complete_disk he s r
    have le : r ≤ T := (outer_le (le_refl (outerBound r (Nat.card B)))).trans
      (((l.trans u).trans v).trans w)
    refine ⟨T,hr.trans_le le,fun D hd ↦ ?_⟩
    obtain ⟨_,_,W⟩ := K D hd
    have k := H D (hd.lower le)
    obtain ⟨I₀,v₀⟩ := (hd.lower le).long_arc
    obtain ⟨b,hb,bb,_⟩ := k I₀ v₀
    obtain ⟨_,_,_,_,x,y,_,z⟩ := W b hb bb
    refine ⟨_,x,y,fun I hi ↦ ?_⟩
    obtain ⟨a,ha,ba,i,fi⟩ := k I (hi.lower le)
    obtain ⟨j,fj,_⟩ := z I hi a ha ba i fi
    exact ⟨j,fj⟩

theorem vanishing_iff_independent_correction (he : Central e) (h : Admissible e f) :
    Vanishing s f ↔
    ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∀ I : Arc, D.Long r I →
      ∃ a : Restriction B, a.Agrees D r f s ∧
        (∀ g k, ValidCircuit (a.cut.net D r f.cell) (a.cut.belt D r) 0 r (a.boundary g k) ∧
          value (a.boundary g k) = a.omegaBoundary D r f s g k) ∧
        ∃ i : IntervalChoice B, i.Factors a D r I f.cell ∧ i.EvenAssociators a D r I f.cell ∧
          ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase, ∀ g h k l,
            i.four a D r I g h k l * phase (correction s χ g h k l) = phase (d3 z g h k l) := by
  constructor
  · intro w
    obtain ⟨r,hr,H⟩ := (vanishing_iff_computed_correction he).mp w
    refine ⟨r,hr,fun D hd I hi ↦ ?_⟩
    obtain ⟨a,ha,ba,k⟩ := H D hd
    exact ⟨a,ha,ba,k I hi⟩
  · rintro ⟨r,hr,H⟩
    apply (vanishing_iff_arc_correction he h).mpr
    let R := outerBound r (Nat.card B)
    have le : r ≤ R := outer_le le_rfl
    refine ⟨R,hr.trans_le le,fun D hd ↦ ⟨outerCut D r (Nat.card B),fun I hi ↦ ?_⟩⟩
    obtain ⟨a,ha,m,i,fi,ei,χ,hχ,z,w⟩ := H D (hd.lower le) I (hi.lower le)
    have ba := (Restriction.boundary_iff (hd.lower le)).mpr m
    obtain ⟨p,x,y,_,k⟩ := Restriction.outer_choice he h hd le_rfl ha ba
    obtain ⟨j,fj,_,_,_,_,e',_⟩ := k I hi i fi
    obtain ⟨ej,_,v⟩ := e' ei
    refine ⟨p.pack s (a.retained D r a.boundary),rfl,x,(Restriction.boundary_iff hd).mp y,
      j,fj,ej,χ,hχ,z,?_⟩
    rw [v]
    exact w

end Onsiteability
