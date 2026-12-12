import Onsiteability.AutomaticSupport
import Onsiteability.CorrectionCriterion

/-!
# Removing derived tests from an existence proof

All operator equations refer to a single disk, a single table of
circuits and the selected interval on that disk. A proof using this
criterion produces every clause of the original vanishing predicate.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G}

theorem vanishing_iff_computed :
    Vanishing s F ↔
    ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r F s ∧
      (∀ g h, ValidCircuit (a.cut.net D r F.cell) (a.cut.belt D r) 0 r (a.boundary g h) ∧
        value (a.boundary g h) = a.omegaBoundary D r F s g h) ∧
      ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Factors a D r I F.cell ∧
        i.EvenAssociators a D r I F.cell ∧ i.Coboundary a D r I := by
  constructor
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,k⟩ := H D hd
    refine ⟨a,ha,(Restriction.boundary_iff hd).mp hb,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,_,hν⟩ := k I hI
    exact ⟨i,hf,hg,hν⟩
  · rintro ⟨r,hr,H⟩
    have v := (beltBound_clearance (r := r) le_rfl).2
    have u : r ≤ beltBound r := by omega
    refine ⟨beltBound r,by omega,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,bc,k⟩ := H D (hd.lower u)
    have hb := (Restriction.boundary_iff (hd.lower u)).mpr bc
    refine ⟨a.retained D r a.boundary,ha.retained u,hb.retained hd u,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,hν⟩ := k I (hI.lower u)
    obtain ⟨j,_,hj,_,hx,ge,co,_,_,eq⟩ := IntervalChoice.automatic_support hd le_rfl hI ha hb hf
      hI.midpoint.1 hI.midpoint.2
    refine ⟨j,hj,ge hg,hx,fun g h k l ↦ ?_⟩
    rw [eq,co]
    exact hν g h k l

open OddEndpoint in
theorem vanishing_iff_computed_correction [Finite B] (he : Central e) :
    Vanishing s F ↔
    ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r F s ∧
      (∀ g h, ValidCircuit (a.cut.net D r F.cell) (a.cut.belt D r) 0 r (a.boundary g h) ∧
        value (a.boundary g h) = a.omegaBoundary D r F s g h) ∧
      ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Factors a D r I F.cell ∧
        i.EvenAssociators a D r I F.cell ∧
        ∃ χ : B → B → Bit, Closed χ ∧ ∃ w : B → B → B → Phase, ∀ g h k l,
          i.four a D r I g h k l * phase (correction s χ g h k l) = phase (d3 w g h k l) := by
  rw [vanishing_iff_correction he]
  constructor
  · rintro ⟨r,hr,H⟩
    refine ⟨r,hr,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,hb,k⟩ := H D hd
    refine ⟨a,ha,(Restriction.boundary_iff hd).mp hb,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,_,v⟩ := k I hI
    exact ⟨i,hf,hg,v⟩
  · rintro ⟨r,hr,H⟩
    have v := (beltBound_clearance (r := r) le_rfl).2
    have u : r ≤ beltBound r := by omega
    refine ⟨beltBound r,by omega,fun D hd ↦ ?_⟩
    obtain ⟨a,ha,bc,k⟩ := H D (hd.lower u)
    have hb := (Restriction.boundary_iff (hd.lower u)).mpr bc
    refine ⟨a.retained D r a.boundary,ha.retained u,hb.retained hd u,fun I hI ↦ ?_⟩
    obtain ⟨i,hf,hg,χ,hχ,w,hw⟩ := k I (hI.lower u)
    obtain ⟨j,_,hj,_,hx,ge,_,_,_,eq⟩ := IntervalChoice.automatic_support hd le_rfl hI ha hb hf
      hI.midpoint.1 hI.midpoint.2
    refine ⟨j,hj,ge hg,hx,χ,hχ,w,?_⟩
    rw [eq]
    exact hw

end Onsiteability
