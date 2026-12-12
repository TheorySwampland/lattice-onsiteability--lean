import Onsiteability.Adjoint
import Onsiteability.DiskCone
import Onsiteability.Product
import Onsiteability.Grading

/-!
# Cutting at whole blocks

For a blocking of a large torus, keep precisely the blocks wholly inside a disk.
This leaves room for the light cone in the shrunken disk. The truncated conjugate
is a genuine representation with exactly the parity of the retained sites.
-/

noncomputable section
namespace Onsiteability
namespace Blocking

variable {L r : ℕ} (b : Blocking L) {G B : Type} [Group G] [Group B]
  {e : Extension G B} {net : Site → Region}

/-- Maximum physical diameter, without reference to the auxiliary devices. -/
def SmallBlocks (r : ℕ) : Prop := ∀ x ∈ b.anchor, Small L r (b.block x)

/-- Representatives of the whole blocks retained in the disk. -/
def kept (D : Disk) : List Site :=
  b.anchor.toList.filter (fun x ↦ decide (b.block x ⊆ D.sites 0))

/-- Union of the retained blocks. -/
def inside (D : Disk) : Finset Site := (b.kept D).toFinset.biUnion b.block

theorem mem_kept {D : Disk} {x : Site} :
    x ∈ b.kept D ↔ x ∈ b.anchor ∧ b.block x ⊆ D.sites 0 := by
  simp [kept]

theorem kept_nodup (D : Disk) : (b.kept D).Nodup := (Finset.nodup_toList _).filter _

theorem inside_subset (D : Disk) : b.inside D ⊆ D.sites 0 := by
  exact Finset.biUnion_subset.mpr fun _ hx ↦ (b.mem_kept.mp (List.mem_toFinset.mp hx)).2

theorem block_subset_torus {x : Site} (hx : x ∈ b.anchor) : b.block x ⊆ torus L :=
  fun y hy ↦ b.covers ▸ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩ :
    y ∈ b.anchor.biUnion b.block)

theorem whole_block {D : Disk} {x : Site} (hx : x ∈ b.anchor) :
    b.block x ⊆ b.inside D ↔ b.block x ⊆ D.sites 0 := by
  refine ⟨fun h ↦ h.trans (b.inside_subset D), fun h y hy ↦ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr (b.mem_kept.mpr ⟨hx,h⟩), hy⟩

theorem inside_contains {D : Disk} (hd : FitsDisk D L r) (hb : b.SmallBlocks r) :
    D.sites (-(2*r : ℝ)) ⊆ b.inside D := by
  intro x hx
  have hx0 := D.mono (show -(2*r : ℝ) ≤ 0 by simp) hx
  have hxt : x ∈ b.anchor.biUnion b.block := b.covers.symm ▸ hd.subset hx0
  obtain ⟨z, hz, hzx⟩ := Finset.mem_biUnion.mp hxt
  refine (b.whole_block hz).mpr ?_ hzx
  intro y hy
  have hn := hd.close hx0 (b.block_subset_torus hz hy) (hb z hz x hzx y hy)
  exact D.mono (by linarith) (Disk.expand (D := D) (t := -(2*r : ℝ)) hx hn)

/-- One layer of block-supported gates. -/
def layer (u : Site → G →* U) (g : G) : Layer :=
  b.anchor.toList.map fun x ↦ (⟨b.block x, u x g⟩ : Gate)

theorem layer_value (u : Site → G →* U) (g : G) : layerValue (b.layer u g) = b.product u g := by
  rw [layerValue, layer, List.map_map]
  rfl

theorem layer_valid {u : Site → G →* U} (hb : b.SmallBlocks r)
    (hu : ∀ x ∈ b.anchor, Onsite e ((b.block x).sup net) (u x)) (g : G) :
    ValidLayer net (torus L) L r (b.layer u g) := by
  constructor
  · rw [layer, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
      fun {i j} hi hj ↦ b.separate i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj)
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hx' := Finset.mem_toList.mp hx
    exact ⟨⟨x, b.rooted x hx'⟩, Finset.coe_subset.mpr (b.block_subset_torus hx'),
      hb _ hx', (hu x hx').1 g⟩

theorem retained_value (D : Disk) (u : Site → G →* U) (g : G) :
    layerValue ((b.layer u g).filter (fun a ↦ decide (a.support ⊆ b.inside D))) =
      onsiteProduct (b.kept D) u g := by
  rw [layer, List.filter_map, layerValue, List.map_map]
  have hf : b.anchor.toList.filter (fun x ↦ decide (b.block x ⊆ b.inside D)) = b.kept D := by
    apply List.filter_congr
    intro x hx
    simp only [b.whole_block (Finset.mem_toList.mp hx)]
  change onsiteProduct (b.anchor.toList.filter (fun x ↦ decide (b.block x ⊆ b.inside D))) u g = _
  rw [hf]

theorem retained_rep (D : Disk) (hs : Separated net) {u : Site → G →* U}
    (hu : ∀ x ∈ b.anchor, Onsite e ((b.block x).sup net) (u x)) :
    ∃ v : G →* U, Onsite e ((b.inside D).sup net) v ∧
      ∀ g, v g = onsiteProduct (b.kept D) u g := by
  rw [inside, Finset.sup_biUnion]
  apply assemble _ (b.kept_nodup D)
  · exact fun x hx ↦ hu x (b.mem_kept.mp hx).1
  · exact (List.nodup_iff_pairwise_ne.mp (b.kept_nodup D)).imp_of_mem fun {x y} hx hy hxy ↦
      Prod.disjoint_iff.mpr (hs.on_sets
        (b.separate x (b.mem_kept.mp hx).1 y (b.mem_kept.mp hy).1 hxy))

/-- Genuine disk representation obtained by cutting the conjugating circuit.
This works on whatever physical net the exact torus conjugacy is given on. -/
theorem dressed_rep (D : Disk) (hs : Separated net) {u : Site → G →* U}
    (hu : ∀ x ∈ b.anchor, Onsite e ((b.block x).sup net) (u x))
    {W : Circuit} (hw : ValidCircuit net (torus L) L r W) :
    ∃ V : G →* U, V (parity e) = regionParity ((b.inside D).sup net) ∧
      ∀ g, V g = value (cutoff (b.inside D) (dressed W (b.layer u g))) := by
  obtain ⟨v, hv, he⟩ := b.retained_rep D hs hu
  let w := value (cutoff (b.inside D) W)
  have hw' : LocalEven ((b.inside D).sup net) w := (cutoff_valid hw (b.inside D)).local_value
  refine ⟨(MulAut.conj w⁻¹).toMonoidHom.comp v, ?_, ?_⟩
  · change w⁻¹ * v (parity e) * (w⁻¹)⁻¹ = _
    rw [hv.2, inv_inv, mul_assoc, hw'.commutes_parity.eq, inv_mul_cancel_left]
  · intro g
    change w⁻¹ * v g * (w⁻¹)⁻¹ = _
    rw [inv_inv, he, cutoff_dressed, dressed_value, retained_value]

end Blocking
end Onsiteability
