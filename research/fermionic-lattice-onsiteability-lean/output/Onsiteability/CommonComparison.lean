import Onsiteability.ChangeExtension

/-!
# One enlargement supporting every lift comparison on a fixed disk cut

The disk, cut and original bounds can be arbitrary. A single product
of reference actions works for all systems of lifts. Each individual
four-operator is retained, with no claim here that the two four-operators
for different disk lifts are in the same class.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {F : Family G}

theorem Admissible.common_reference (h : Admissible e F) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ S ≥ beltBound r, ∀ D : Disk, D.Large S → ∀ d : Cut, d.Valid D r →
      ∃ (p : Collar (d.retain D r) D S F.cell) (v : Site → G →* U) (V : G →* U),
      (∀ i, Onsite e (p.add i) (v i) ∧ Reference e (p.add i) (v i)) ∧
      (∀ g, V g = onsiteProduct d.inside.toList v g) ∧
      Onsite e (d.inside.sup p.add) V ∧ (∀ g, DiskQCA p.add d.inside S (V g)) ∧
      ∀ a b : Restriction B, a.cut = d → b.cut = d →
        a.Agrees D r F s → a.BoundaryValid D r F s →
        b.Agrees D r F s → b.BoundaryValid D r F s →
        ∃ C : B → Circuit, ∀ g, (C g).length = 4 ∧
          ValidCircuit (p.result.net D S F.cell) (p.result.belt D S) 0 S (C g) ∧
          value (C g) = b.disk g * (a.disk g)⁻¹ ∧
          (b.backed p.result s V).disk g = value (C g) * (a.backed p.result s V).disk g := by
  obtain ⟨R,hr,H⟩ := h.change_circuits s r
  let S := regularBound B R
  obtain ⟨u,w,z⟩ := regularBound_spec B R
  have le : R ≤ S := (Nat.le_add_right R 6).trans u
  have m : beltBound r ≤ S := le_trans (by unfold beltBound; gcongr) w
  refine ⟨S,m,fun D hd d hvalid ↦ ?_⟩
  have hv := Cut.retain_valid hvalid (hr.trans le)
  have sub : innerBand D R ⊆ (d.retain D r).belt D S :=
    Cut.inner_subset (Cut.retain_valid hvalid hr) u
  let p := RegularNet.collar B F.cell hv sub (d.retain_slots D hr) z
  obtain ⟨v,sv⟩ := RegularNet.partial_reference s he (innerBand D R)
  have e' : ∀ i, Onsite e (p.add i) (v i) ∧ Reference e (p.add i) (v i) := sv
  obtain ⟨V,hV,ev,hq⟩ :=
    onsite_product_disk (A := d.inside) p.geometric (fun i _ ↦ (e' i).1) S
  refine ⟨p,v,V,e',ev,hV,hq,?_⟩
  intro a b ea eb ha ba hb bb
  obtain ⟨C,hC⟩ := (H D (hd.lower le) a b ha ba hb bb (eb.trans ea.symm)).2
  refine ⟨C,fun g ↦ ?_⟩
  obtain ⟨len,vc,eq⟩ := hC g
  refine ⟨len,?_,eq,?_⟩
  · rw [ea] at vc
    have t : p.result.net D S F.cell = d.net D r F.cell ⊔ RegularNet.partialNet B (innerBand D R) := by
      rw [Collar.result,p.net_eq,d.retain_net D F.cell (hr.trans le)]
      rfl
    rw [t]
    exact (vc.widen w).enlarge (Finset.coe_subset.mpr (Cut.belt_mono u))
  · change b.disk g * V (lift s g) = value (C g) * (a.disk g * V (lift s g))
    rw [eq,← mul_assoc,inv_mul_cancel_right]

theorem Admissible.common_comparison (h : Admissible e F) (he : Central e)
    (s : Section e) (r : ℕ) :
    ∃ S ≥ r, ∀ D : Disk, D.Large S → ∀ d : Cut, d.Valid D r →
      ∃ (p : Collar (d.retain D r) D S F.cell) (v : Site → G →* U) (V : G →* U),
      (∀ i, Onsite e (p.add i) (v i) ∧ Reference e (p.add i) (v i)) ∧
      (∀ g, V g = onsiteProduct d.inside.toList v g) ∧
      (∀ a : Restriction B, a.cut = d → a.Agrees D r F s → a.BoundaryValid D r F s →
        let b := a.backed p.result s V
        b.Agrees D S F s ∧ b.BoundaryValid D S F s ∧
        (∀ g k, b.omegaBoundary D S F s g k = a.omegaBoundary D r F s g k) ∧
        ∀ I : Arc, D.Long S I → ∀ i : IntervalChoice B, i.Factors a D r I F.cell →
          i.EvenAssociators a D r I F.cell →
          ∃ j : IntervalChoice B, j.Factors b D S I F.cell ∧ j.EvenAssociators b D S I F.cell ∧
            j.interval b D S I = i.interval a D r I ∧ j.four b D S I = i.four a D r I ∧
            j.cochain = i.cochain ∧ j.split = I.length/2 ∧ OddEndpoint.Room j S) ∧
      ∀ a b : Restriction B, a.cut = d → b.cut = d →
        a.Agrees D r F s → a.BoundaryValid D r F s →
        b.Agrees D r F s → b.BoundaryValid D r F s →
        ∃ C : B → Circuit, ∀ g, (C g).length = 4 ∧
          ValidCircuit (p.result.net D S F.cell) (p.result.belt D S) 0 S (C g) ∧
          value (C g) = b.disk g * (a.disk g)⁻¹ ∧
          (b.backed p.result s V).disk g = value (C g) * (a.backed p.result s V).disk g := by
  obtain ⟨S,m,H⟩ := h.common_reference he s r
  have le : r ≤ S := by have := (beltBound_clearance m).2; omega
  refine ⟨S,le,fun D hd d hvalid ↦ ?_⟩
  obtain ⟨p,v,V,e',ev,hV,hq,c⟩ := H D hd d hvalid
  exact ⟨p,v,V,e',ev,fun _ ec ha hb ↦ Restriction.backing hd m p hV hq ec ha hb,c⟩

end Onsiteability
