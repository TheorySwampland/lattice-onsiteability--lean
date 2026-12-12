import Onsiteability.TransferDegree
import Onsiteability.RetainedChoice
import Onsiteability.BandAdjustment

/-!
# One fixed disk extension making the target associators even

The extension works for every lift and boundary table on the given
cut. It retains any valid reading on its own lift. Existence of an even
reading on a different lift then gives an even reading on the target.
-/

noncomputable section
namespace Onsiteability
open RegularNet

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {f : Family G}

theorem Admissible.common_even (h : Admissible e f) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ L ≥ r, ∃ R ≥ L, ∃ S ≥ R, ∀ D : Disk, D.Large S → ∀ d : Cut, d.Valid D r →
      ∃ p : Band e (d.retain D r) D L R f.cell,
        ∀ b : Restriction B, b.cut = d → b.Agrees D r f s → b.BoundaryValid D r f s →
          let b' := b.backed (p.q.result.retain D R) s p.total
          b'.Agrees D S f s ∧ b'.BoundaryValid D S f s ∧
          (∀ g k, b'.omegaBoundary D S f s g k = b.omegaBoundary D r f s g k) ∧
          ∀ I : Arc, D.Long S I →
            (∀ i : IntervalChoice B, i.Valid b D r I f.cell →
              ∃ j : IntervalChoice B, j.Valid b' D S I f.cell) ∧
            ∀ a : Restriction B, a.cut = d → a.Agrees D r f s → a.BoundaryValid D r f s →
              ∀ i : IntervalChoice B, i.Factors a D r I f.cell → i.EvenAssociators a D r I f.cell →
                ∃ j : IntervalChoice B, j.Factors b' D S I f.cell ∧
                  j.EvenAssociators b' D S I f.cell ∧ j.EndpointSupport b' D S I f.cell := by
  let L := beltBound r
  have l : r ≤ L := by have w : 2*r+6 ≤ L := (beltBound_clearance le_rfl).2; omega
  obtain ⟨N,n,H⟩ := h.transfer_degree he s L
  let R := max N (regularBound B L)
  have w : N ≤ R := le_max_left _ _
  have u := n.trans w
  let S := beltBound R
  have v : R ≤ S := by have w : 2*R+6 ≤ S := (beltBound_clearance le_rfl).2; omega
  refine ⟨L,l,R,u,S,v,fun D hd d hv ↦ ?_⟩
  obtain ⟨p⟩ := Band.exists_band s he f.cell (Cut.retain_valid hv l)
    (le_max_right N (regularBound B L))
  refine ⟨p,fun b eb hb bb ↦ ?_⟩
  dsimp only
  let b₁ := b.retained D r b.boundary
  let b₂ := p.extend s b₁
  have e₁ : b₁.cut = d.retain D r := congrArg (fun c : Cut ↦ c.retain D r) eb
  have dR := hd.lower v
  have dL := dR.lower u
  obtain ⟨h₁,c₁,z₁,k₁⟩ := Restriction.retained_choice dL le_rfl hb bb
  obtain ⟨h₂,c₂,z₂⟩ := p.preserves dR e₁ h₁ c₁
  obtain ⟨h₃,c₃,z₃,k₃⟩ := Restriction.retained_choice hd le_rfl h₂ c₂
  refine ⟨h₃,c₃,fun g k ↦ (z₃ g k).trans ((z₂ g k).trans (z₁ g k)),fun I hi ↦ ?_⟩
  have iR := hi.lower v
  have iL := iR.lower u
  constructor
  · intro i fi
    obtain ⟨j,fj⟩ := (k₁ I iL).2 i fi
    obtain ⟨t,ft⟩ := p.valid dR e₁ h₁ c₁ iR fj
    exact (k₃ I hi).2 t ft
  · intro a ea ha ba i fi ei
    let a₁ := a.retained D r a.boundary
    have e₂ : a₁.cut = d.retain D r := congrArg (fun c : Cut ↦ c.retain D r) ea
    have a₀ : a₁.Agrees D L f s := ha.retained l
    have ba₀ : a₁.BoundaryValid D L f s := ba.retained dL l
    obtain ⟨j,_,fj,_,_,ej,_⟩ := IntervalChoice.automatic_support dL le_rfl iL ha ba fi
      iL.midpoint.1 iL.midpoint.2
    obtain ⟨t,ft,_⟩ := (k₁ I iL).1
    obtain ⟨χ,m⟩ := H D (dR.lower w) a₁ b₁ (e₁.trans e₂.symm) a₀ ba₀ h₁ c₁
      I (iR.lower w) j t fj (ej ei) ft
    obtain ⟨x,fx,y⟩ := p.zero he dR e₁ h₁ c₁ iR ft m
    obtain ⟨z,fz,ez,q,_⟩ := IntervalChoice.even_from_zero (a := b₂) he hd le_rfl hi h₂ c₂ fx y
    exact ⟨z,fz,ez,q⟩

end Onsiteability
