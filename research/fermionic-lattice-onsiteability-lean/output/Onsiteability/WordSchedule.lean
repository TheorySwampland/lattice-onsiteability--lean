import Onsiteability.CellSchedule

/-! # A coherent circuit for the label-dependent signed Majorana correction -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture SignWord Texture

variable {B I : Type} [Fintype I] {net : Site → Region} {c : Cell}
  {N n d a l D : ℕ} [NeZero N] [NeZero d] {u t : Bits B}
  {P : Readout B I net (2*n*(d*N)) (2*n) (d*N) l}

theorem Reader.pair_schedule (h : Reader (balanced c D B) P) (pn : 0 < n)
    (q : Bounds a u t) (p : 2 ≤ N) (hp : colorsPeriod n l (reach a d) ∣ 2*n*(d*N)) :
    Executes P (cost n l (reach a d))
      (fun j ↦ adjust n d u t (onGrid (d*N) (P.label j))) := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  let s := l+2*n*reach a d
  let L := 2*n*(d*N)
  have pos : 0 < L := Nat.mul_pos (by positivity) (NeZero.pos _)
  let f := gate (X N) (Y N) (blockMode n d)
  let A := fun i : Edge (Square N) ↦ cellWindow n d l a i.2
  let k := fun i : Edge (Square N) ↦ key s i.1 (shift (2*n) (cellCenter d i.2))
  have m (i) : A i ⊆ torus L := window_subset pos _ _
  have b (i) : LocalEven ((A i).sup (balanced c D B)) (f i) := pair_cell pn i
  have v (i) : Gate.Valid ⟨A i,f i⟩ net (torus L) L (layers s) := by
    obtain ⟨e,y,g⟩ := window_valid pos s (shift (2*n) (cellCenter d i.2))
    exact ⟨e,y,g,(b i).mono (Finset.sup_mono_fun fun _ hx ↦ h.1 _ (m i hx))⟩
  have e (j) : adjust n d u t (onGrid (d*N) (P.label j)) =
      Texture.unit (X N) (Y N) (blockMode n d) (edgeValues d (P.label j) u t) := by
    unfold adjust word
    rw [extended_onGrid (P.periodic j)]
  simp only [e]
  obtain ⟨x,y,_⟩ := axes p
  refine schedule_word (colors s) k (fun _ ↦ key_mem ..) (colors_card _) A v
    ((pair_sep pn).apart hp) (gate_relations (mode_injective pn (NeZero.pos d)) x y)
    P.toResolution (fun j ↦ edgeValues d (P.label j) u t)
    (fun i j ↦ h.2 j _ ((b i).mono (Finset.sup_mono (m i)))) ?_
  intro list i
  apply detectable (a := reach a d) (x := cellCenter d i.2) P
  intro j k w
  exact correction_window q (P.periodic j) (P.periodic k) f list i w.shrink

end Onsiteability.Face
