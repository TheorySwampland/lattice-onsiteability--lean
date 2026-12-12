import Onsiteability.RealizeDegree

/-!
# From zero endpoint degree to even factors in the stated caps

The associative factors are chosen on the old caps of width one buffer.
After retaining the disk at a larger bound, those factors fit in the
actual endpoint regions. The cutoff cochain is unchanged.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r R : ℕ} {I : Arc} {a : Restriction B}
  {i : IntervalChoice B}

theorem even_from_zero (he : Central e) (hd : D.Large R) (hR : beltBound r ≤ R)
    (hI : D.Long R I) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hi : i.HasDegree a D r I F.cell (fun _ _ _ ↦ 1)) :
    let a' := a.retained D r a.boundary
    ∃ j : IntervalChoice B, j.Factors a' D R I F.cell ∧ j.EvenAssociators a' D R I F.cell ∧
      j.EndpointSupport a' D R I F.cell ∧ j.interval a' D R I = i.interval a D r I ∧
      j.deltaL a' D R I = i.deltaL a D r I ∧ j.split = I.length/2 ∧ OddEndpoint.Room j R := by
  have le := (beltBound_clearance hR).2
  have hr : r ≤ R := by omega
  let a' := a.retained D r a.boundary
  obtain ⟨m,ct,hm,room,hx,_,_,eq,z,_⟩ := automatic_support hd hR hI ha hb hf
    hI.midpoint.1 hI.midpoint.2
  choose L Q hL hQ using gamma_factors he (hd.lower hr) (hI.lower hr) ha hb hf
  let j := {m with gammaL := L, gammaR := Q}
  refine ⟨j,hm,?_,hx,eq,z,ct,room⟩
  intro g h k
  have w := hi g h k
  rw [hQ g h k] at w
  obtain ⟨u,v⟩ := ((hL g h k).even_iff (a.cut.separate_caps F.cell (hI.lower hr))).mp w
  have le' (x : ℝ) : a.cut.capRegion D r F.cell x ≤ a'.cut.endRegion D R F.cell x :=
    (a.cut.capRegion_le D r F.cell x).trans (a.cut.endpoint_retain F.cell D hR x)
  refine ⟨?_,u.mono (le' _),v.mono (le' _)⟩
  change gamma a.disk (m.interval a' D R I) g h k = L g h k * Q g h k
  rw [eq]
  exact hQ g h k

end Onsiteability.IntervalChoice
