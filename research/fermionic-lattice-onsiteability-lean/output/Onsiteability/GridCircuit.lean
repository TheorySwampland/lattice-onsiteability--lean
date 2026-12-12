import Onsiteability.ParallelCircuit

/-! # All products of face defects have exact depth four on the physical grid strip -/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {N n D r k j : ℕ} {pn : 0 < n} {f : Family G}
  {v R : Site → G →* U} {Y : Grid N → G → U}

theorem balanced_slots [Finite B] (s : Section e) (he : Central e) (c : Cell) (D : ℕ) :
    ∃ b : Site → G →* U, ∀ x,
      Onsite e (RegularNet.slot B 2 x) (b x) ∧ Reference e (RegularNet.slot B 2 x) (b x) ∧
      Disjoint (enlarged c D x) (RegularNet.slot B 2 x) := by
  choose b l q _ using RegularNet.single s he 2
  exact ⟨b,fun x ↦ ⟨l x,q x,balanced_fresh _ _ _ _ _⟩⟩

theorem TileData.parallel_fault (h : TileData e f D j r k pn v R Y)
    (hn : threshold (bufferNat (r+1)) ≤ n) (g l : Grid N → G) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced f.cell D B) (strip n N (r+1)) (2*n*N) (frameBound r) C ∧
      value C = across (fun i ↦ fault (Y i) (g i) (l i)) := by
  let S := fun i : Grid N ↦ (frame n (r+1)).image (placeAt n i)
  have m (i) : S i ⊆ tile n i :=
    Finset.image_mono _ (show frame n (r+1) ⊆ square n from Finset.sdiff_subset)
  have d (i : Grid N) (_ : i ∈ Finset.univ) (l : Grid N) (_ : l ∈ Finset.univ) (e : i ≠ l) :
      Disjoint (S i) (S l) := (tiled_apart pn e).mono (m i) (m l)
  exact Parallel.circuit (balanced_geo _ _ _).separated (frame_ge r) d
    (u := fun i ↦ fault (Y i) (g i) (l i)) (fun i _ ↦
      frame_circuit _ _ _ pn hn i ((h.2.2 i).2.2.2.1 (g i) (l i)))

theorem TileData.four_faults (h : TileData e f D j r k pn v R Y)
    (hn : threshold (bufferNat (r+1)) ≤ n) (g : G) (l : Grid N → G) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced f.cell D B) (strip n N (r+1)) (2*n*N) (frameBound r) C ∧
      value C = faults Y g l := h.parallel_fault hn (fun _ ↦ g) l

theorem TileData.four_uniform (h : TileData e f D j r k pn v R Y)
    (hn : threshold (bufferNat (r+1)) ≤ n) (g l : G) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced f.cell D B) (strip n N (r+1)) (2*n*N) (frameBound r) C ∧
      value C = fault (faces Y) g l := by
  rw [h.faces_fault]
  exact h.four_faults hn g (fun _ ↦ l)

end Onsiteability.Face
