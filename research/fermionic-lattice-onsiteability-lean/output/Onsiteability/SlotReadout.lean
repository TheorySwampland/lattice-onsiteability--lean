import Onsiteability.RegularColumns

/-! # The actual sign law on the joint readout of the second slot -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture SignWord

variable {G B J : Type} [Group G] [Group B] [Fintype B] [Fintype J]
  {e : Extension G B} {s : Section e} {L : ℕ} {Q : G →* U} {q : Site → G →* U}

/-- Retain the physical projections on the label parts of tag two. -/
structure SlotReadout (s : Section e) (L : ℕ) (Q : G →* U) (J : Type) [Fintype J] where
  joint : Resolution ((torus L).sup (Pack.labelNet (Nat.card B))) J
  read : J → Site → B
  test : ∀ j k i, i ∈ torus L → read j i ≠ read k i →
    ∃ Z ∈ localAlg (Pack.labelNet (Nat.card B) i), IsEven Z ∧ joint.P j * Z = joint.P j ∧ Z * joint.P k = 0
  move : ∀ g j, ∃ k, (∀ i ∈ torus L, read k i = e.rightHom g * read j i) ∧
    joint.P k * ((Q g).val * joint.P j) = (Q g).val * joint.P j
  spin : ∀ g j i, i ∈ torus L → Rotates (joint.P j) (Q (lift s g)) (majorana (RegularNet.mode 2 i))
    (coeff (omega s) g (read j i))

theorem label_le (B : Type) (x : Site) :
    Pack.labelNet (Nat.card B) x ≤ RegularNet.slot B 2 x := ⟨Finset.empty_subset _,le_rfl⟩

theorem labels_le (B : Type) (L : ℕ) :
    (torus L).sup (Pack.labelNet (Nat.card B)) ≤ (torus L).sup (RegularNet.slot B 2) :=
  Finset.sup_mono_fun (fun i _ ↦ label_le B i)

theorem HasColumns.readout (h : HasColumns s q) (hq : RegularCopy e q)
    (prod : ∀ g, Q g = onsiteProduct (torus L).toList q g) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (SlotReadout s L Q J) := by
  choose p u using h
  obtain ⟨J,i,y,read,a,t⟩ := joint_readout p (torus L) (Pack.label_geometry _).separated
  have act (x) (hx : x ∈ torus L) (g : G) {X : Op} (m : X ∈ localAlg (RegularNet.slot B 2 x)) :
      conjugate (Q g) X = conjugate (q x g) X := by
    rw [prod]
    exact onsiteProduct_exact (RegularNet.geometric _ _).separated (fun j _ ↦ (hq.1 j).1)
      (Finset.nodup_toList _) (Finset.mem_toList.mpr hx) g m
  refine ⟨J,i,⟨⟨y,read,fun j k _ m ↦ Pack.label_test y p read a j k m,?_,?_⟩⟩⟩
  · intro g j
    apply t (fun x ↦ e.rightHom g * read j x)
    intro x hx
    apply Pack.push_label (a j x hx)
    rw [act x hx g (localAlg_mono (label_le _ _) ((p x).mem _))]
    exact (u x).1 g _
  intro g j x hx
  apply Pack.push_mode (Pack.label_comm y j _) (a j x hx)
  have m : RegularNet.mode 2 x ∈ (RegularNet.slot B 2 x).1 := Finset.mem_singleton_self _
  rw [← map_inv,act x hx _ (majorana_mem m),map_inv]
  exact (u x).2 _ m g _

end Onsiteability.Face
