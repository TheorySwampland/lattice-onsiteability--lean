import Onsiteability.SlotGeometry
import Onsiteability.RegularChoice

/-!
# Uniform odd-endpoint comparison on every large disk

Every arc and every binary two-cocycle use one enlarged disk.
The source factors can have the full original depth. The internal
cut is moved before adding the Majorana paths.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r R : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem uniform_adjust (he : Central e) (hd : D.Large R)
    (hR : regularBound B r ≤ R) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) :
    ∃ b : Restriction B, b.cut.inside = a.cut.inside ∧ b.boundary = a.boundary ∧
      (∀ g k, b.omegaBoundary D R F s g k = a.omegaBoundary D r F s g k) ∧
      b.Agrees D R F s ∧ b.BoundaryValid D R F s ∧
      ∀ I : Arc, D.Long R I → ∀ i : IntervalChoice B, i.Factors a D r I F.cell →
        i.EvenAssociators a D r I F.cell → i.EndpointSupport a D r I F.cell →
        ∀ t : ℝ, buffer R ≤ t → t + buffer R ≤ I.length →
        ∀ χ : B → B → Bit, Closed χ → ∀ w : B → B → B → Phase,
          ∃ j : IntervalChoice B, j.split = t ∧ j.cochain = w ∧ j.Factors b D R I F.cell ∧
            j.EvenAssociators b D R I F.cell ∧ j.EndpointSupport b D R I F.cell ∧
            (∀ g h k l, j.four b D R I g h k l =
              i.four a D r I g h k l * phase (correction s χ g h k l)) ∧
            (j.Valid b D R I F.cell ↔ ∀ g h k l,
              i.four a D r I g h k l * phase (correction s χ g h k l) =
                phase (d3 w g h k l)) := by
  obtain ⟨u,v,z⟩ := regularBound_spec B r
  have w := v.trans hR
  have hr : r ≤ R := (Nat.le_add_right r 6).trans (u.trans hR)
  let a' := a.retained D r a.boundary
  have ha' : a'.Agrees D R F s := ha.retained hr
  have hs : innerBand D r ⊆ a'.cut.belt D R := Cut.inner_subset (d := a.cut) ha.1 (u.trans hR)
  obtain ⟨b,be,bc,bv,aa,bb,_,all⟩ := regular_choice s he ha' (hb.retained hd hr) hs
    (a.cut.retain_empty D r) (z.trans hR)
  refine ⟨b,be,bc,fun g k ↦ (bv g k).trans (Restriction.retained_omega hr g k),aa,bb,?_⟩
  intro I hI i hf hg hx t ht te χ hχ f
  obtain ⟨j,ct,hj,room,gj,ej,_,_,_,same⟩ :=
    IntervalChoice.repartition_tests hd w hI ha hb hf hg hx ht te
  obtain ⟨P⟩ := slot_path (hd.lower hr) w hs hI (ct.symm ▸ ht : buffer R ≤ j.split)
    (by rw [ct]; exact te)
  obtain ⟨k,ck,fk,hk,gk,ek,_,_,vk,valid⟩ := all I j hj gj ej room P χ hχ f
  rw [same] at vk valid
  exact ⟨k,ck.trans ct,fk,hk,gk,ek,vk,valid⟩

end Onsiteability.OddEndpoint
