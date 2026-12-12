import Onsiteability.LabelMove
import Onsiteability.RegularNet

/-!
# One product of onsite regular factors for every block of a fixed volume

The joint readout contains a classical label for each anchor. Several
independent Majoranas can use the same label. The theorem supplies the
representation, label readout, transitions, sign law, and invariant ray.
-/

noncomputable section
namespace Onsiteability.Pack
open Density.Texture SignWord

variable {G B J : Type} [Group G] [Group B] [Fintype B] [Fintype J] {e : Extension G B}
  (s : Section e) {N : ℕ} (b : Blocking N) (m : ℕ)

/-- Partial readout and the physical laws on the extra factor alone. -/
def ExtraAction (W : G →* U) (p : Resolution (b.anchor.sup (labelNet (Nat.card B))) J)
    (read : J → Site → B) : Prop :=
  (∀ j k i, i ∈ b.anchor → read j i ≠ read k i → ∃ Z ∈ localAlg (labelNet (Nat.card B) i),
    IsEven Z ∧ p.P j * Z = p.P j ∧ Z * p.P k = 0) ∧
  (∀ g j, ∃ k, (∀ i ∈ b.anchor, read k i = e.rightHom g * read j i) ∧
    p.P k * ((W g).val * p.P j) = (W g).val * p.P j) ∧
  (∀ g j i, i ∈ b.anchor → ∀ x ∈ (extra b m (Nat.card B) i).1,
    Rotates (p.P j) (W (lift s g)) (majorana x) (coeff (omega s) g (read j i)))

theorem supply (he : Central e) :
    let d := Nat.card B
    ∃ (v : Site → G →* U) (W : G →* U) (J : Type) (_ : Fintype J)
      (p : Resolution (b.anchor.sup (labelNet d)) J) (read : J → Site → B),
      (∀ i, Onsite e (extra b m d i) (v i) ∧ Reference e (extra b m d i) (v i)) ∧
      Onsite e (b.anchor.sup (extra b m d)) W ∧
      (∀ g, W g = b.product v g) ∧ ExtraAction s b m W p read := by
  classical
  intro d
  choose v q hv hr hl using fun i ↦ site_action s he (b.extra i) m i
  obtain ⟨W,hW,hp⟩ := assemble_finset (S := b.anchor) (R := extra b m d)
    (fun i _ j _ ↦ (extra_geometry b m d).separated i j) (fun i _ ↦ hv i)
  obtain ⟨J,inst,p,read,ht,hsel⟩ := joint_readout (n := labelNet d) q b.anchor
    (label_geometry _).separated
  have hloc (i : Site) (hi : i ∈ b.anchor) (g : G) {X : Op} (hx : X ∈ localAlg (extra b m d i)) :
      conjugate (W g) X = conjugate (v i g) X := by
    rw [hp]
    exact onsiteProduct_exact (extra_geometry b m d).separated (fun j _ ↦ hv j)
      (Finset.nodup_toList b.anchor) (Finset.mem_toList.mpr hi) g hx
  refine ⟨v,W,J,inst,p,read,fun i ↦ ⟨hv i,hr i⟩,hW,hp,
    fun j k i hi h ↦ label_test p q read ht j k hi h,fun g j ↦ ?_,fun g j i hi x hx ↦ ?_⟩
  · apply hsel (fun i ↦ e.rightHom g * read j i)
    intro i hi
    apply push_label (ht j i hi)
    rw [hloc i hi g (localAlg_mono (label_le b m d i) ((q i).mem _))]
    exact (hl i).1 _ _
  · apply push_mode (label_comm p j x) (ht j i hi)
    rw [← map_inv,hloc i hi _ (majorana_mem hx),map_inv]
    exact (hl i).2 x hx g (read j i)

end Onsiteability.Pack
