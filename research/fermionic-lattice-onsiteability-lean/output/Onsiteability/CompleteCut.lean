import Onsiteability.CommonEven
import Onsiteability.CommonCutCriterion

/-!
# Complete an arbitrary boundary table on the same cut

The two product actions are fixed by the disk and the cut. The target
keeps every gate in its boundary table. A source for a single arc need
only be supplied after all of these choices.
-/

noncomputable section
namespace Onsiteability
open RegularNet

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.complete_cut (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ L ≥ r, ∃ R ≥ L, ∃ S ≥ R, ∃ T ≥ S, ∀ D : Disk, D.Large T → ∀ d : Cut, d.Valid D r →
      ∃ p : Band e (d.retain D r) D L R f.cell, ∃ q : Band e (p.q.result.retain D R) D S T f.cell,
        ∀ b : Restriction B, b.cut = d → b.Agrees D r f s → b.BoundaryValid D r f s →
          let b' := q.extend s (b.backed (p.q.result.retain D R) s p.total)
          b'.cut.inside = b.cut.inside ∧ b'.boundary = b.boundary ∧
          (∀ g, b'.disk g = b.disk g * onsiteProduct b.cut.inside.toList p.site (lift s g) *
            onsiteProduct b.cut.inside.toList q.site (lift s g)) ∧
          b'.Agrees D T f s ∧ b'.BoundaryValid D T f s ∧
          (∀ g k, b'.omegaBoundary D T f s g k = b.omegaBoundary D r f s g k) ∧
          ∀ I : Arc, D.Long T I →
            ∀ a : Restriction B, a.cut = d → a.Agrees D r f s → a.BoundaryValid D r f s →
              ∀ i : IntervalChoice B, i.Valid a D r I f.cell →
                ∃ j : IntervalChoice B, j.Valid b' D T I f.cell ∧ j.split = I.length/2 := by
  obtain ⟨L,l,R,u,S,v,H⟩ := h.common_even he s r
  obtain ⟨N,n,K⟩ := h.transfer_cut he s S
  let T := max N (regularBound B S)
  have w : N ≤ T := le_max_left _ _
  have le := n.trans w
  refine ⟨L,l,R,u,S,v,T,le,fun D hd d hv ↦ ?_⟩
  have dS := hd.lower le
  obtain ⟨p,U⟩ := H D dS d hv
  have hv' : (p.q.result.retain D R).Valid D S := Cut.retain_valid p.q.valid v
  obtain ⟨q⟩ := Band.exists_band s he f.cell hv' (le_max_right N (regularBound B S))
  refine ⟨p,q,fun b eb hb bb ↦ ?_⟩
  dsimp only
  let b₁ := b.backed (p.q.result.retain D R) s p.total
  obtain ⟨h₁,c₁,z₁,k₁⟩ := U b eb hb bb
  obtain ⟨h₂,c₂,z₂⟩ := q.preserves (a := b₁) hd rfl h₁ c₁
  refine ⟨?_,rfl,?_,h₂,c₂,fun g k ↦ (z₂ g k).trans (z₁ g k),?_⟩
  · change d.inside = b.cut.inside
    rw [eb]
  · intro g
    rw [q.disk,eb]
    change b.disk g * p.total (lift s g) * _ = _
    rw [p.product]
    rfl
  · intro I hi a ea ha ba i fi
    have iS := hi.lower le
    let a₁ := a.backed (p.q.result.retain D R) s p.total
    obtain ⟨h₀,c₀,_,k₀⟩ := U a ea ha ba
    obtain ⟨x,fx⟩ := (k₀ I iS).1 i fi
    obtain ⟨y,fy,ey,_⟩ := (k₁ I iS).2 a ea ha ba i fi.1 fi.2.1
    obtain ⟨χ,hχ,z,m⟩ := K D (hd.lower w) a₁ b₁ rfl h₀ c₀ h₁ c₁ I (hi.lower w) x y fx fy ey
    obtain ⟨j,fj,cj,_⟩ := q.correct (a := b₁) he hd rfl h₁ c₁ hi fy ey hχ m
    exact ⟨j,fj,cj⟩

end Onsiteability
