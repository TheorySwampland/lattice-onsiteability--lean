import Onsiteability.CompleteCut

/-!
# From separate arc witnesses to a single compatible disk witness

Only the geometric cut and its register assignment are fixed before
the arc on the right. Choose the target table on one particular long
arc, then complete that same table on every other arc.
-/

noncomputable section
namespace Onsiteability

theorem Disk.Large.long_arc {D : Disk} {r : ℕ} (h : D.Large r) : ∃ I : Arc, D.Long r I := by
  refine ⟨⟨0,4 * buffer r⟩,le_rfl,?_⟩
  change 4 * buffer r + 4 * buffer r ≤ D.circumference
  linarith [h.long,buffer_pos r]

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G}

theorem vanishing_iff_arcwise (he : Central e) (h : Admissible e f) :
    Vanishing s f ↔ ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ d : Cut,
      ∀ I : Arc, D.Long r I → ∃ a : Restriction B, a.cut = d ∧
        a.Agrees D r f s ∧ a.BoundaryValid D r f s ∧
          ∃ i : IntervalChoice B, i.Valid a D r I f.cell := by
  constructor
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,ba,k⟩ := H D hd
    exact ⟨a.cut,fun I hi ↦ ⟨a,rfl,ha,ba,k I hi⟩⟩
  · rintro ⟨r,hr,H⟩
    obtain ⟨L,l,R,u,S,v,T,w,K⟩ := h.complete_cut he s r
    have le := ((l.trans u).trans v).trans w
    refine ⟨T,hr.trans_le le,fun D hd ↦ ?_⟩
    obtain ⟨d,m⟩ := H D (hd.lower le)
    obtain ⟨I₀,v₀⟩ := (hd.lower le).long_arc
    obtain ⟨b,eb,hb,bb,_⟩ := m I₀ v₀
    have dv : d.Valid D r := eb ▸ hb.1
    obtain ⟨p,q,W⟩ := K D hd d dv
    obtain ⟨_,_,_,x,y,_,z⟩ := W b eb hb bb
    refine ⟨_,x,y,fun I hi ↦ ?_⟩
    obtain ⟨a,ea,ha,ba,i,fi⟩ := m I (hi.lower le)
    obtain ⟨j,fj,_⟩ := z I hi a ea ha ba i fi
    exact ⟨j,fj⟩

end Onsiteability
