import Onsiteability.FineMatch

/-! # Comparing edge fields and the incidence bits of a block -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture Density.Texture

variable {M N a d r t : ℕ} [NeZero M] [NeZero N] [NeZero d] {B : Type}
  {i : Square M} {j : Square N} {x : Square M → Grid d → B} {y : Square N → Grid d → B}

local instance (d N : ℕ) [NeZero d] [NeZero N] : NeZero (d*N) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩

variable {u v : Bits B}

def bits (u v : Bits B) (x : Square M → Grid d → B) : Edges (Square M) :=
  edgeValues d (plain x) u v

theorem Fine.edge (h : Fine (a+d) i x j y) (p : Bounds a u v) (b : Bool)
    {z : Site} (hz : z ∈ box 1) :
    bits u v x (b,i+reduce M z) = bits u v y (b,j+reduce N z) := by
  have m : Depends a (if b then u else v) := by split <;> first | exact p.1 | exact p.2
  apply m
  intro k hk
  change plain x (shift d (rep (i+reduce M z)) + k) = plain y (shift d (rep (j+reduce N z)) + k)
  rw [plain,plain,coarse_offset (extendGrid_periodic (board x)) i,
    coarse_offset (extendGrid_periodic (board y)) j]
  apply h
  rw [add_comm (shift d z)]
  simpa only [mul_one] using translated_mem_box (q := d) hk hz

theorem Fine.bit (h : Fine (a+d) i x j y) (p : Bounds a u v) (b : Bool) :
    bits u v x (b,i) = bits u v y (b,j) := by
  simpa using h.edge p b (z := 0) (by simp [mem_box])

theorem Fine.incident (h : Fine (a+d) i x j y) (p : Bounds a u v) :
    incidenceAt d u v (board x) i = incidenceAt d u v (board y) j := by
  change incidence (X M) (Y M) (bits u v x) i = incidence (X N) (Y N) (bits u v y) j
  simp only [incidence,E,Texture.N,X,Y]
  rw [h.bit p,h.bit p,h.edge p false (z := ey) (by simp [ey,mem_box]),
    h.edge p true (z := ex) (by simp [ex,mem_box])]

theorem Fine.adjacent (h : Fine (a+d) i x j y) (l : Grid d) (b : Side) :
    board x (b.next (blockEquiv d M (i,l))) = board y (b.next (blockEquiv d N (j,l))) := by
  have e := h.corner l
  simp only [around,Prod.mk.injEq] at e
  cases b
  · exact e.2.1
  · exact e.2.2.1

theorem same_bits (p : Bounds a u v) (h : MatchAt (r+(a+d+1)) i x j y) :
    SameEdges i j r (bits u v x) (bits u v y) := by
  rintro _ _ ⟨z,hz,b,rfl,rfl⟩
  exact (fine (h.slide hz)).bit p b

theorem far_bits {y' : Square N → Grid d → B} (p : Bounds a u v)
    (h : SingleChange j y y') (m : a+d+1 ≤ r) :
    EdgeSame j r (bits u v y) (bits u v y') := by
  rintro ⟨b,k⟩ hk
  exact (fine ((h.far hk).shrink m)).bit p b

end Onsiteability.Face.Reset
