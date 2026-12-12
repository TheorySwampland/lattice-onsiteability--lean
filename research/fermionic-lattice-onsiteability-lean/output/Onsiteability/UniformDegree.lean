import Onsiteability.EvenFromZero

/-!
# All coboundary changes on the same enlarged disk

The degree of the full associator changes by the binary coboundary
of the supplied two-cochain. No table of new boundary representatives
is needed. The redivision and attachment use the original table.
-/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r R : ℕ} {a : Restriction B}

theorem uniform_degree (he : Central e) (hd : D.Large R) (hR : regularBound B r ≤ R)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) :
    ∃ b : Restriction B, b.cut.inside = a.cut.inside ∧ b.boundary = a.boundary ∧
      (∀ g k, b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k) ∧
      b.Agrees D R F s ∧ b.BoundaryValid D R F s ∧
      ∀ I : Arc, D.Long R I → ∀ i : IntervalChoice B, i.Factors a D r I F.cell →
        ∀ d : B → B → B → Bit, i.HasDegree a D r I F.cell d →
        ∀ t : ℝ, buffer R ≤ t → t + buffer R ≤ I.length →
        ∀ χ : B → B → Bit, ∃ j : IntervalChoice B, j.Factors b D R I F.cell ∧ j.split = t ∧
          j.HasDegree b D R I F.cell (fun g h k ↦ d g h k * binaryBoundary χ g h k) := by
  obtain ⟨u,v,z⟩ := regularBound_spec B r
  have w := v.trans hR
  have hr : r ≤ R := (Nat.le_add_right r 6).trans (u.trans hR)
  let a' := a.retained D r a.boundary
  have ha' : a'.Agrees D R F s := ha.retained hr
  have hb' := hb.retained hd hr
  have hs : innerBand D r ⊆ a'.cut.belt D R := Cut.inner_subset (d := a.cut) ha.1 (u.trans hR)
  obtain ⟨p,V,hp,hv,hq,_⟩ :=
    RegularNet.action s he F.cell ha'.1 hs (a.cut.retain_empty D r) (z.trans hR)
  refine ⟨a'.enlarged s p V,rfl,rfl,fun g k ↦ (a'.enlarged_omega s p V ha' hv g k).trans
    (Restriction.retained_omega hr g k),a'.enlarged_agrees s p V ha' hv hq,
    a'.enlarged_boundary s p V ha' hb' hv,?_⟩
  intro I hI i hf d hdeg t ht te χ
  obtain ⟨j,ct,hj,room,_,_,_,eq,_,_⟩ :=
    IntervalChoice.automatic_support hd w hI ha hb hf ht te
  obtain ⟨P⟩ := slot_path (hd.lower hr) w hs hI (ct.symm ▸ ht : buffer R ≤ j.split)
    (by rw [ct]; exact te)
  have hj' := hdeg.retain he hd w hI ha hb hf eq
  obtain ⟨k,hk,ck,hk'⟩ := realize_degree he hd hI ha' hb' hj hj' hs hp hv hq room P χ
  exact ⟨k,hk,ck.trans ct,hk'⟩

end Onsiteability.OddEndpoint
