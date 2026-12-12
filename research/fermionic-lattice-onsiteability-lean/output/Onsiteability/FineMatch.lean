import Onsiteability.MatchAt

/-! # Reading all inner faces from matching coarse neighborhoods -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture Density.Texture

variable {M N a d r t : ℕ} [NeZero M] [NeZero N] [NeZero d] {B : Type}
  {i : Square M} {j : Square N} {x : Square M → Grid d → B} {y : Square N → Grid d → B}

local instance (d N : ℕ) [NeZero d] [NeZero N] : NeZero (d*N) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩

omit [NeZero d] in
theorem coordinate (pd : 0 < d) (x : ℤ) :
    ∃ i : Fin d, ∃ z : ℤ, x = d*z + i.val := by
  have p : 0 < (d:ℤ) := by exact_mod_cast pd
  have h := Int.emod_lt_of_pos x p
  have k := Int.emod_nonneg x p.ne'
  refine ⟨⟨(x%d).toNat,by omega⟩,x/d,?_⟩
  dsimp only
  have := Int.emod_add_mul_ediv x d
  omega

theorem fine_offset {z : Site} (hz : z ∈ box a) :
    ∃ k ∈ box (a+1), ∃ l : Grid d, z = shift d k + gridPoint l := by
  have pd := NeZero.pos d
  obtain ⟨i,x,h⟩ := coordinate pd z.1
  obtain ⟨j,y,k⟩ := coordinate pd z.2
  let l : Grid d := (i,j)
  have e : z = shift d (x,y) + gridPoint l := Prod.ext h k
  have m : z ∈ box (d*a) := box_mono (Nat.le_mul_of_pos_left a pd) hz
  have u : gridPoint l ∈ box (d*1) := by
    simp only [l,mem_box,gridPoint,Int.natAbs_natCast,mul_one]
    exact ⟨i.isLt.le,j.isLt.le⟩
  exact ⟨_,scale_bound pd m u (eq_sub_of_add_eq e.symm),l,e⟩

def plain (x : Square M → Grid d → B) := extendGrid (board x)

theorem plain_at (x : Square M → Grid d → B) (i : Square M) (z : Site) (l : Grid d) :
    plain x (shift d (rep i) + (shift d z + gridPoint l)) = x (i+reduce M z) l := by
  rw [plain,← coarse_offset (extendGrid_periodic (board x)) i z]
  change coarse d (extendGrid (board x)) (rep (i+reduce M z)) l = _
  rw [coarse_grid,onGrid_extended,board_at]

def Fine (a : ℕ) (i : Square M) (x : Square M → Grid d → B)
    (j : Square N) (y : Square N → Grid d → B) :=
  ∀ z ∈ box a, plain x (shift d (rep i) + z) = plain y (shift d (rep j) + z)

theorem fine (h : MatchAt (a+1) i x j y) : Fine a i x j y := by
  intro z hz
  obtain ⟨k,t,l,rfl⟩ := fine_offset (d := d) hz
  rw [plain_at,plain_at,h _ t]

theorem Fine.smul [Group B] (h : Fine a i x j y) (g : B) :
    Fine a i (g • x) j (g • y) :=
  fun z hz ↦ congrArg (fun b ↦ g*b) (h z hz)

theorem Fine.corner (h : Fine (a+d) i x j y) (l : Grid d) :
    around (blockEquiv d M (i,l)) (board x) = around (blockEquiv d N (j,l)) (board y) := by
  have k {z : Site} (hz : z ∈ box 1) :
      plain x (gridPoint (blockEquiv d M (i,l))+z) =
        plain y (gridPoint (blockEquiv d N (j,l))+z) := by
    rw [block_location,block_location,add_assoc,add_assoc]
    apply h
    rw [mem_box] at hz ⊢
    simp only [gridPoint,Prod.fst_add,Prod.snd_add]
    omega
  have p {M : ℕ} [NeZero M] (x : Square M → Grid d → B) (i : Square M) :
      quartet (translate (gridPoint (blockEquiv d M (i,l))) (plain x)) =
        around (blockEquiv d M (i,l)) (board x) := by
    rw [plain,quartet_grid (extendGrid_periodic _)]
    exact congrArg (around _) (onGrid_extended _)
  rw [← p,← p]
  simp only [quartet,translate]
  rw [k (z := 0) (by simp [mem_box]),k (z := ex) (by simp [ex,mem_box]),
    k (z := ey) (by simp [ey,mem_box]),k (z := ex+ey) (by simp [ex,ey,mem_box])]

end Onsiteability.Face.Reset
