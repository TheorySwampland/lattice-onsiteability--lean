import Onsiteability.OuterChoice
import Onsiteability.CompleteCut

/-!
# Complete the given disk table from actual arc witnesses on arbitrary cuts

The final cut and the last two regular products depend on the disk.
The packing of the supplied target is fixed before the arc, while the
source, including its geometric cut, may vary with the arc.
-/

noncomputable section
namespace Onsiteability
open CommonDevice RegularNet

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.complete_disk (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    let M := outerBound r (Nat.card B)
    ∃ L ≥ M, ∃ R ≥ L, ∃ S ≥ R, ∃ T ≥ S, ∀ D : Disk, D.Large T →
      let d := outerCut D r (Nat.card B)
      ∃ p : Band e (d.retain D M) D L R f.cell, ∃ q : Band e (p.q.result.retain D R) D S T f.cell,
        ∀ b : Restriction B, b.Agrees D r f s → b.BoundaryValid D r f s →
          ∃ u : Packing e b.cut D r M f.cell,
            let b₁ := u.pack s (b.retained D r b.boundary)
            let b' := q.extend s (b₁.backed (p.q.result.retain D R) s p.total)
            b'.cut.inside = D.outer r ∧
            (∀ g k, b'.boundary g k = recodeCircuit u.w (b.boundary g k)) ∧
            (∀ g, b'.disk g = act u.w (b.disk g * u.total (lift s g)) *
              p.total (lift s g) * q.total (lift s g)) ∧
            b'.Agrees D T f s ∧ b'.BoundaryValid D T f s ∧
            (∀ g k, b'.omegaBoundary D T f s g k = act u.w (b.omegaBoundary D r f s g k)) ∧
            ∀ I : Arc, D.Long T I →
              ∀ a : Restriction B, a.Agrees D r f s → a.BoundaryValid D r f s →
                ∀ i : IntervalChoice B, i.Valid a D r I f.cell →
                  ∃ j : IntervalChoice B, j.Valid b' D T I f.cell ∧ j.split = I.length/2 := by
  let M := outerBound r (Nat.card B)
  obtain ⟨L,l,R,v,S,y,T,z,H⟩ := h.complete_cut he s M
  have le := ((l.trans v).trans y).trans z
  refine ⟨L,l,R,v,S,y,T,z,fun D hd ↦ ?_⟩
  obtain ⟨p,q,K⟩ := H D hd (outerCut D r (Nat.card B)) (CommonDevice.valid le_rfl)
  refine ⟨p,q,fun b hb bb ↦ ?_⟩
  have dm := hd.lower le
  obtain ⟨u,h₁,c₁,o₁,_⟩ := Restriction.outer_choice he h dm le_rfl hb bb
  obtain ⟨_,_,_,h₂,c₂,o₂,k⟩ := K (u.pack s (b.retained D r b.boundary)) rfl h₁ c₁
  refine ⟨u,rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,h₂,c₂,fun g h ↦ (o₂ g h).trans (o₁ g h),?_⟩
  intro I hi a ha ba i fi
  obtain ⟨u',h₀,c₀,_,t⟩ := Restriction.outer_choice he h dm le_rfl ha ba
  obtain ⟨j,_,_,_,_,_,_,fj⟩ := t I (hi.lower le) i fi.1
  exact k I hi (u'.pack s (a.retained D r a.boundary)) rfl h₀ c₀ j (fj fi)

end Onsiteability
