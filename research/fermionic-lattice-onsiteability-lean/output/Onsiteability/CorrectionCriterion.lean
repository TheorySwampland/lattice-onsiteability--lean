import Onsiteability.UniformAdjustment

/-!
# A corrected phase test equivalent to the given vanishing predicate

The binary cocycle supplements one system of interval data. There is
no independent four-phase variable. The reverse implication turns it
into an actual witness of the original vanishing predicate.
-/

noncomputable section
namespace Onsiteability
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {F : Family G}

theorem vanishing_iff_correction (he : Central e) :
    Vanishing s F ↔
    ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r F s ∧ a.BoundaryValid D r F s ∧
      ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B,
        i.Factors a D r I F.cell ∧ i.EvenAssociators a D r I F.cell ∧
        i.EndpointSupport a D r I F.cell ∧
        ∃ χ : B → B → Bit, Closed χ ∧ ∃ w : B → B → B → Phase, ∀ g h k l,
          i.four a D r I g h k l * phase (correction s χ g h k l) = phase (d3 w g h k l) := by
  constructor
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,k⟩ := H D hd
    refine ⟨a,ha,hb,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,hx,hν⟩ := k I hI
    refine ⟨i,hf,hg,hx,fun _ _ ↦ 1,fun _ _ _ ↦ rfl,i.cochain,fun g h k l ↦ ?_⟩
    simpa only [correction,crossing_one_left,crossing_one_right,one_mul,map_one,mul_one]
      using hν g h k l
  · rintro ⟨r,hr,H⟩
    have v := (regularBound_spec B r).1
    have u : r ≤ regularBound B r := by omega
    refine ⟨regularBound B r,by omega,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,k⟩ := H D (hd.lower u)
    obtain ⟨b,_,_,_,h₁,h₂,m⟩ := uniform_adjust he hd le_rfl ha hb
    refine ⟨b,h₁,h₂,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,hx,χ,hχ,w,hw⟩ := k I (hI.lower u)
    obtain ⟨j,_,_,_,_,_,_,valid⟩ :=
      m I hI i hf hg hx _ hI.midpoint.1 hI.midpoint.2 χ hχ w
    exact ⟨j,valid.mpr hw⟩

end Onsiteability
