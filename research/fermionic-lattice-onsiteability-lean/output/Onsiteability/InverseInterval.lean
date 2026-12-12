import Onsiteability.ArcAway

/-! # The actual interval inverse agrees with the full defect in the interior -/

noncomputable section
namespace Onsiteability

variable {n : Site → Region} {S A : Finset Site} {j k : ℕ} {X : Op} {u : U}

theorem Bidirectional.then_patch (p : Bidirectional n A k u) (g : Geometric n)
    (hx : X ∈ localAlg ((patch A S j).sup n)) :
    conjugate u X ∈ localAlg ((patch A S (j+k)).sup n) :=
  localAlg_mono (Finset.sup_mono patch_twice) (p.forward.patch g p.localEven patch_inside _ hx)

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem inverse_away (hd : D.Large r)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (g h : B) (b : j+r*r ≤ 4*(r*r))
    (hx : X ∈ localAlg ((patch a.cut.inside (a.cut.away D r I) j).sup
      (a.cut.net D r F.cell))) :
    conjugate (i.interval a D r I g h)⁻¹ X =
      conjugate (a.omegaBoundary D r F s g h)⁻¹ X := by
  have geo := a.cut.geometric F.cell D r
  obtain ⟨sub,dis⟩ := a.cut.away_cone F.cell hd I
  obtain ⟨_,hc,eq⟩ := hb g h
  have ep : LocalEven ((a.cut.ends D r I).sup (a.cut.net D r F.cell))
      (i.adjustL g h * i.adjustR g h) := by
    rw [Cut.ends,Finset.sup_union]
    exact (hf.2.2 g h).1.product
  have sep := dis.mono_right (patch_mono (by omega : j ≤ 4*(r*r)))
  have fix := ep.inv.fixes (geo.separated.on_sets sep) hx
  have t := (hc.adj.patch geo.separated Finset.inter_subset_left
    (fun y hy ↦ sub y (patch_mono b hy)) hx).2
  rw [cutoff_adj,adjCircuit_value,adjCircuit_value,eq] at t
  rw [interval,mul_inv_rev,conjugate_mul,fix,t]

theorem inverse_step (hd : D.Large r)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (g h : B) (b : j+r*r ≤ 4*(r*r))
    (hx : X ∈ localAlg ((patch a.cut.inside (a.cut.away D r I) j).sup
      (a.cut.net D r F.cell))) :
    conjugate (i.interval a D r I g h)⁻¹ X =
      conjugate (a.omegaBoundary D r F s g h)⁻¹ X ∧
    conjugate (a.omegaBoundary D r F s g h)⁻¹ X ∈
      localAlg ((patch a.cut.inside (a.cut.away D r I) (j+r*r)).sup
        (a.cut.net D r F.cell)) := by
  refine ⟨inverse_away hd hb hf g h b hx,?_⟩
  have geo := a.cut.geometric F.cell D r
  obtain ⟨_,hc,eq⟩ := hb g h
  rw [← eq]
  exact (diskQCA_of_circuit (A := a.cut.inside) geo
    (hc.enlarge (Finset.coe_subset.mpr Finset.inter_subset_left))).both.inv.then_patch geo hx

end IntervalChoice
end Onsiteability
