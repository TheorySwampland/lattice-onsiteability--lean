import Onsiteability.CoarseGrid

/-! # Evaluate the blocked local functions on the same periodic configuration -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture
open Onsiteability.Texture

variable {L G : Type} [Group G] [MulAction G L] {d n : ℕ}

def onGrid (n : ℕ) (x : Config L) (i : Grid n) := x (gridPoint i)

def cellValue (d : ℕ) (x : Config L) (u : Bits L) (v : Square n) :=
  evaluate (translate (shift d (rep v)) x) u

def edgeValues (d : ℕ) (x : Config L) (u v : Bits L) (i : Edge (Square n)) :=
  cellValue d x (if i.1 then u else v) i.2

theorem cell_pull (d : ℕ) (x : Config L) (u : Bits L) (g : G) (i : Square n) :
    cellValue d x (pull g u) i = cellValue d (g • x) u i := rfl

theorem shifted_periodic {x : Config L} (h : Periodic n x) (p : Point) :
    Periodic n (translate p x) := by
  constructor
  · funext i
    simp only [translate]
    rw [← add_assoc,add_comm p,add_assoc]
    exact congrFun h.1 (p+i)
  · funext i
    simp only [translate]
    rw [← add_assoc,add_comm p,add_assoc]
    exact congrFun h.2 (p+i)

theorem smul_periodic {x : Config L} (h : Periodic n x) (g : G) : Periodic n (g • x) :=
  ⟨congrArg (fun y : Config L ↦ g • y) h.1,congrArg (fun y : Config L ↦ g • y) h.2⟩

variable [NeZero n]

theorem cell_step {x : Config L} (h : Periodic (d*n) x) (p : Site) (u : Bits L) (i : Square n) :
    cellValue d x ((move (L := L) (A := F₂) p ^ d - 1) u) i =
      step (reduce n p) (cellValue d x u) i := by
  have a : translate (d • p) (translate (shift d (rep i)) x) =
      translate (shift d (rep (i + reduce n p))) x := by
    obtain ⟨k,t⟩ := rep_offset i p
    have e : d • p = shift d p := by ext <;> simp [shift]
    funext j
    simp only [translate,t,shift_add,← shift_mul,e]
    rw [add_right_comm _ (shift (d*n) k),period_shift h k,add_assoc]
  rw [cellValue,move_pow,end_sub,end_id,map_sub,evaluate_move,a]
  rfl

theorem sample_div {x : Config L} (h : Periodic (d*n) x) (u v : Bits L) (i : Square n) :
    cellValue d x (div (move ex ^ d) (move ey ^ d) u v) i =
      incidence (X n) (Y n) (edgeValues d x u v) i := by
  change cellValue d x ((move (L := L) (A := F₂) ex ^ d - 1) u) i +
      cellValue d x ((move (L := L) (A := F₂) ey ^ d - 1) v) i = _
  rw [cell_step h,cell_step h]
  change (cellValue d x u (i + X n) - cellValue d x u i) +
      (cellValue d x v (i + Y n) - cellValue d x v i) =
    (cellValue d x v i + cellValue d x v (i + Y n)) +
      (cellValue d x u i + cellValue d x u (i + X n))
  rw [sub_eq_add_neg,sub_eq_add_neg,neg_bit,neg_bit]
  ac_rfl

theorem cell_square (d : ℕ) (x : Config L) (u : Bits L) (i : Square n) :
    cellValue d x (square (move ex) (move ey) d u) i =
      ∑ l : Grid d, evaluate (translate (gridPoint (blockEquiv d n (i,l))) x) u := by
  let z := shift d (rep i)
  have e := blocked_grid 1 d (translate z x) u
  have k (t : Site) : shift 1 t = t := by simp [shift]
  simp only [blocked,pow_one,k] at e
  refine e.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [block_location]
  have p : translate (gridPoint l) (translate z x) = translate (z + gridPoint l) x := by
    funext t
    simp [translate,add_assoc]
  rw [p]

theorem cell_degree {B : Type} [Group B] (V : VertexRule B) (g : B)
    {x : Config B} (h : Periodic (d*n) x) (i : Square n) :
    cellValue d x (square (move ex) (move ey) d (inputBits V g)) i =
      (degreeSum d (applyDegree V g (g • onGrid (d*n) x)) i).toAdd := by
  rw [cell_square,degreeSum,toAdd_prod]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_input,quartet_grid h,applyDegree,around_smul]
  rfl

end Onsiteability.Face
