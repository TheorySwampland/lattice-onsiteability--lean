import Onsiteability.After
import Onsiteability.SectionIndependence

/-!
# Section independence when the new modes come after the defect

First change the physical lifts. Including the new honest representation
later then changes the enlarged lifts by exactly the total parity cochain.
This last equality would not follow for an identity spectator in general.
-/

noncomputable section
namespace Onsiteability.After

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} (t : Section e)
  {D : Disk} {r : ℕ} {a : Restriction B} {F : Family G} {allow : Bool}
  {p : Collar a.cut D r F.cell} {v : Site → G →* U}

theorem kernel_sup {R S : Region} (hd : Disjoint R S) {V : G →* U}
    (hv : Onsite e S V) (b : Bit) :
    kernelRep (R ⊔ S) b = kernelRep R b * V (e.inl b) := by
  change parityPower (regionParity (R ⊔ S)) b = parityPower (regionParity R) b * _
  rw [regionParity_sup hd,← hv.2,parityPower_pair]

theorem extend_section (he : Central e) (hv : ∀ x ∈ a.cut.inside, Onsite e (p.add x) (v x)) :
    extended t (a.relift s t D r F.cell) p v =
    (extended s a p v).relift s t D r F.cell := by
  obtain ⟨V,hV,hp,_⟩ := onsite_product_disk p.geometric hv r
  have heq (g : B) : shiftedLifts s t (a.cut.inside.sup (a.cut.net D r F.cell)) a.disk g *
        onsiteProduct a.cut.inside.toList v (lift t g) =
      shiftedLifts s t (p.result.inside.sup (p.result.net D r F.cell))
        (fun b ↦ a.disk b * onsiteProduct a.cut.inside.toList v (lift s b)) g := by
    rw [shiftedLifts,shiftedLifts,← hp,← hp,offset_right s t he,map_mul,
      p.totalRegion,kernel_sup p.disjoint hV,interchange
        ((kernelRep_local _ _).commute (hV.1 _) (Prod.disjoint_iff.mp p.disjoint))]
  exact congrArg (fun u ↦ Restriction.mk p.result u a.boundary) (funext heq)

theorem Vanishing.relift (h : Vanishing allow s F) (he : Central e) (hF : Admissible e F) :
    Vanishing allow t F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,h₀,ha,hi,p,v,ht⟩ := h D hD
  have hb := (ht.col ha hi).1
  refine ⟨a.relift s t D r F.cell,h₀,ha.relift t he hF,fun g k ↦ ?_,p,v,ht.1,fun g k ↦ ?_,fun I hI ↦ ?_⟩
  · rw [ha.same_defect t he]
    exact hi g k
  · rw [ha.same_defect t he]
    exact ht.2.1 g k
  · obtain ⟨i,hi⟩ := ht.2.2 I hI
    refine ⟨i,?_⟩
    rw [extend_section t he ht.1]
    exact hi.relift t hb

theorem section_independent (s : Section e) (he : Central e) (hF : Admissible e F) :
    Vanishing allow s F ↔ Vanishing allow t F :=
  ⟨fun h ↦ h.relift t he hF, fun h ↦ h.relift s he hF⟩

end Onsiteability.After
