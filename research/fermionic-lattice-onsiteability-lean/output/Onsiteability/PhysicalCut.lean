import Onsiteability.FlowCharacter
import Onsiteability.DoublePatch
import Onsiteability.RetainedDisk
import Onsiteability.Patch

/-!
# One physical reference circuit for comparing arbitrary disk lifts

The input rule is an actual periodic circuit. Its cutoff strictly in
the physical core is a useful reference for conjugation. No conclusion
about the index of the reference defects is needed.
-/

noncomputable section
namespace Onsiteability
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {r m : ℕ} {D : Disk} {d : Cut} {a : Restriction B}

theorem Admissible.physical_cut (h : Admissible e F) (s : Section e) (r : ℕ) :
    ∃ m ≥ r, ∀ D : Disk, ∀ d : Cut, d.Valid D r →
      ∃ W : B → Circuit, ∀ g, ValidCircuit (d.net D r F.cell) d.inside 0 m (W g) ∧
        ∀ X ∈ localAlg ((D.core m).sup F.cell.net),
          PlaneValue F (lift s g) X (conjugate (value (W g)) X) := by
  have patch := h.patch
  obtain ⟨n,t,h⟩ := h
  let k := max r t
  have rk : r ≤ k := le_max_left _ _
  have tk : t ≤ k := le_max_right _ _
  refine ⟨margin k,by unfold margin; omega,fun D d hd ↦ ?_⟩
  obtain ⟨u,hu⟩ := FitsDisk.large D k
  obtain ⟨z,hz⟩ := within_box (D.core (margin k))
  have one (g : B) :
      ∃ C : Circuit, ValidCircuit (d.net D r F.cell) d.inside 0 (margin k) C ∧
        ∀ X ∈ localAlg ((D.core (margin k)).sup F.cell.net),
          PlaneValue F (lift s g) X (conjugate (value C) X) := by
    obtain ⟨N,_,hp⟩ := patch (lift s g) z
    obtain ⟨L,lp,ll,lq⟩ := compatible_large F.cell.positive (max N (max n u))
    have hL := hu L (by omega)
    have hv := ((h L ⟨lp,by omega,lq⟩).1 (lift s g)).2.widen tk
    have sub : D.core k ⊆ d.inside := (Disk.core_antitone rk).trans hd.1
    have hc := cutoff_plane_valid hL
      (show D.core k ⊆ D.sites 0 from D.mono (by simp)) hv
    have inc : ∀ x ∈ D.core k, F.cell.net x ≤ d.net D r F.cell x := fun _ _ ↦ le_sup_left
    refine ⟨_,(hc.grow inc).enlarge (Finset.coe_subset.mpr sub),fun X hx ↦ ?_⟩
    rw [← cutoff_on_disk F.cell.separated hL
      (show D.sites (-(2*k:ℝ)) ⊆ D.core k from D.mono (by linarith)) hv hx]
    exact (hp L ⟨lp,by omega,lq⟩ X (localAlg_mono (Finset.sup_mono hz) hx)).2
  choose W hW using one
  exact ⟨W,hW⟩

theorem Cut.cover_wider (hd : d.Valid D r) (c : Cell) (hr : r ≤ m) :
    d.inside.sup (d.net D r c) ≤
      (d.belt D m).sup (d.net D r c) ⊔ (D.core m).sup c.net := by
  have w := Cut.cover (Cut.retain_valid hd hr) c
  rw [Cut.rim,d.retain_net D c hr] at w
  exact w

/-- The residual is on the input side of the physical cutoff. -/
theorem Restriction.Agrees.residual (h : a.Agrees D r F s) (hr : r ≤ m)
    {W : Circuit} {g : B} (hw : ValidCircuit (a.cut.net D r F.cell) a.cut.inside 0 m W)
    (hp : ∀ X ∈ localAlg ((D.core m).sup F.cell.net),
      PlaneValue F (lift s g) X (conjugate (value W) X)) :
    LocalEven ((a.cut.belt D m).sup (a.cut.net D r F.cell)) ((value W)⁻¹ * a.disk g) := by
  apply (hw.local_value.inv.mul (h.2 g).1.1.localEven).trim (Cut.cover_wider h.1 _ hr)
  intro X hx
  have e := PlaneValue.unique ((h.2 g).2 X
    (localAlg_mono (Finset.sup_mono (Disk.core_antitone hr)) hx)) (hp X hx)
  rw [conjugate_mul,e,← conjugate_mul,inv_mul_cancel,conjugate_one]

end Onsiteability
