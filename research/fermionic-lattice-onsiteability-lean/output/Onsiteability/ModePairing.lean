import Onsiteability.PairedCell

/-! # One translation carries both axes at every affected block -/

noncomputable section
namespace Onsiteability.Face.Reset
open Relabel Texture Density

variable {n d M N r D : ℕ} [NeZero d] [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {w : U} {B : Type} {c : Cell}

def BlockPair (c : Cell) (D : ℕ) (B : Type) (n d : ℕ) (i : Square M) (j : Square N) (w : U) :=
  ∀ l : Grid d, Paired c D B n (blockEquiv d M (i,l)) (blockEquiv d N (j,l)) w

theorem BlockPair.slot (h : BlockPair c D B n d i j w) :
    Moves w (regularDevice B) 2 (blockSite n d i) (blockSite n d j) := by
  rw [mode_place,mode_place]
  exact (h _ _ (by simp [mem_box]; omega)).2.2

theorem BlockPair.mode (h : BlockPair c D B n d i j w) :
    act w (majorana (blockMode n d i)) = majorana (blockMode n d j) := by
  apply Subtype.ext
  rw [act_val]
  change conjugate w (majoranaOp (blockSite n d i,2,0)) = majoranaOp (blockSite n d j,2,0)
  rw [majoranaOp,majoranaOp,map_add,map_star,h.slot.creator (j := 0) Nat.zero_lt_one]

omit [NeZero d] in
theorem Cells.block (h : Cells c D B n d i j r w) {z : Site} (hz : z ∈ box r) :
    BlockPair c D B n d (i + reduce M z) (j + reduce N z) w := h z hz

theorem Cells.gates (h : Cells c D B n d i j (r+1) w) :
    Translated (edgeIndex M) (edgeIndex N) i j r w
      (gate (X M) (Y M) (blockMode n d)) (gate (X N) (Y N) (blockMode n d)) := by
  intro z hz b
  have p := (h.block (box_mono (Nat.le_succ r) hz)).mode
  have q (a : Site) (l : a ∈ box 1) :
      act w (majorana (blockMode n d (i + reduce M z - reduce M a))) =
        majorana (blockMode n d (j + reduce N z - reduce N a)) := by
    have k : -a ∈ box 1 := by simpa only [mem_box,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg] using l
    simpa only [map_add,map_neg,← add_assoc,sub_eq_add_neg] using (h.block (box_add hz k)).mode
  change act w (gate _ _ _ (b,i + reduce M z)) = gate _ _ _ (b,j + reduce N z)
  rw [gate,gate,pairGate,pairGate,act_mul,p]
  cases b
  · exact congrArg (_ * ·) (q ey (by simp [ey,mem_box]))
  · exact congrArg (_ * ·) (q ex (by simp [ex,mem_box]))

end Onsiteability.Face.Reset
