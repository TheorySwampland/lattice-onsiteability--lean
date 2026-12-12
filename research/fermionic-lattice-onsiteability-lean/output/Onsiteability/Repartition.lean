import Onsiteability.MoveCut

/-!
# Repartition an existing interval and preserve its actual discrepancy

This construction reuses both old endpoint adjustments, even if they
are individually odd. The prescribed interval is exactly unchanged.
-/

noncomputable section
namespace Onsiteability

theorem EndpointPair.mono {R S R' S' : Region} {u v : U} (p : EndpointPair R S u v)
    (hr : R ≤ R') (hs : S ≤ S') : EndpointPair R' S' u v :=
  ⟨localAlg_mono hr p.1,localAlg_mono hs p.2.1,p.2.2⟩

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {c : Cell} {t : ℝ}

omit [Group B] in
theorem Factors.concat (hf : i.Factors a D r I c) (hd : D.Large r) (g k : B) :
    ValidCircuit (a.cut.net D r c) (a.cut.expanded D r I.start I.length) 0 (2*r)
      (i.first g k ++ i.last g k) := by
  obtain ⟨_,hp,hq,_⟩ := hf.2.2 g k
  have p := buffer_pos r
  have l : a.cut.expanded D r I.start i.split ⊆ a.cut.expanded D r I.start I.length := by
    rw [← a.cut.circle_expanded c hd,← a.cut.circle_expanded c hd]
    exact (a.cut.circle c hd).slice_mono le_rfl (by linarith [hf.2.1])
  have b : a.cut.expanded D r (I.start+i.split) (I.length-i.split) ⊆
      a.cut.expanded D r I.start I.length := by
    rw [← a.cut.circle_expanded c hd,← a.cut.circle_expanded c hd]
    exact (a.cut.circle c hd).slice_mono (by linarith [hf.1]) (by linarith)
  have u := (hp.enlarge (Finset.coe_subset.mpr l)).widen (show r ≤ 2*r by omega)
  have v := (hq.enlarge (Finset.coe_subset.mpr b)).widen (show r ≤ 2*r by omega)
  refine ⟨?_,fun x hx ↦ (List.mem_append.mp hx).elim (u.2 x) (v.2 x)⟩
  rw [List.length_append]
  have := hp.1
  have := hq.1
  omega

/-- A new division with two spare layers, for any admissible new cut. -/
theorem repartition (hd : D.Large R) (hR : beltBound r ≤ R) (hI : D.Long R I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (ht : buffer R ≤ t) (te : t + buffer R ≤ I.length) :
    let a' := a.retained D r a.boundary
    ∃ j : IntervalChoice B, j.split = t ∧ j.Factors a' D R I F.cell ∧ OddEndpoint.Room j R ∧
      j.adjustL = i.adjustL ∧ j.adjustR = i.adjustR ∧ j.gammaL = i.gammaL ∧
      j.gammaR = i.gammaR ∧ j.cochain = i.cochain ∧
      j.interval a' D R I = i.interval a D r I ∧ j.deltaL a' D R I = i.deltaL a D r I ∧
      j.four a' D R I = i.four a D r I := by
  obtain ⟨w,le⟩ := beltBound_clearance hR
  have hr : r ≤ R := by omega
  have he : 2*r ≤ R := by omega
  have b := buffer_mono hr
  let a' := a.retained D r a.boundary
  choose P Q v hp hq up uq using fun g k ↦ Cut.split_again hd hr w
    (b.trans ht) (by linarith : t + buffer r ≤ I.length) (hf.concat (hd.lower hr) g k)
  let j := {i with split := t, first := P, last := Q}
  have eq : j.interval a' D R I = i.interval a D r I :=
    retained_interval (i := i) hr (fun g k ↦ (hb g k).2.1)
  have prod (g k : B) : i.interval a D r I g k = value (P g k) * value (Q g k) := by
    rw [(hf.2.2 g k).2.2.2,leftPart,← value_append]
    exact v g k
  have ef : j.Factors a' D R I F.cell := by
    refine ⟨ht,te,fun g k ↦ ⟨((hf.2.2 g k).1).mono (a.cut.end_widen _ hd hr _)
      (a.cut.end_widen _ hd hr _),?_,?_,?_⟩⟩
    · change ValidCircuit ((a.cut.retain D r).net D R F.cell)
        ((a.cut.retain D r).expanded D R I.start t) 0 R (P g k)
      rw [a.cut.retain_net D F.cell hr]
      exact (up g k).widen he
    · change ValidCircuit ((a.cut.retain D r).net D R F.cell)
        ((a.cut.retain D r).expanded D R (I.start+t) (I.length-t)) 0 R (Q g k)
      rw [a.cut.retain_net D F.cell hr]
      exact (uq g k).widen he
    · rw [eq]
      exact prod g k
  have z := delta_refactor (hd.lower hr) (hI.lower hr) ha hb hf
    (u := j.leftPart) (v := fun g k ↦ value (Q g k)) (fun g k ↦ (hp g k).local_value)
    (fun g k ↦ (hq g k).local_value) prod
  refine ⟨j,rfl,ef,?_,rfl,rfl,rfl,rfl,rfl,eq,?_,?_⟩
  · intro g k
    change (P g k).length + 2 ≤ R ∧ (Q g k).length + 2 ≤ R
    have x := (hp g k).1
    have y := (hq g k).1
    omega
  · unfold deltaL
    rw [eq]
    exact z.symm
  · unfold four
    rw [eq]
    exact (nu_eq_of_delta i.gammaL z).symm

end IntervalChoice
end Onsiteability
