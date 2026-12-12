import Onsiteability.BlockAction
import Onsiteability.TextureCircuit

/-!
# An actual Majorana in each physical vertex block

Use the regular slot at the first constituent vertex. The even gate
word works on these existing modes. No commutation with the old vertex
factor at that same vertex is used.
-/

noncomputable section
namespace Onsiteability.Face
open Texture

def zones (c : Cell) (D n b r j m d : ℕ) (B : Type) {N : ℕ} [NeZero N] :=
  groupAt (n := N) d (vertexNet c D n b r j m B)

def blockSite (n d : ℕ) {N : ℕ} (i : Square N) :=
  wrap (2*n*d*N) (shift (2*n*d) (rep i) + ((n:ℤ),(0:ℤ)))

def blockMode (n d : ℕ) {N : ℕ} (i : Square N) := RegularNet.mode 2 (blockSite n d i)

variable {n d N b r j m : ℕ} [NeZero N] {c : Cell} {D : ℕ} {B : Type}

theorem mode_placed (c : Cell) (D n d N : ℕ) [NeZero N] (B : Type) :
    Placed (balanced c D B) (2*n*d) n (blockMode n d (N := N)) := by
  intro i
  have e : ((n:ℤ),(0:ℤ)) ∈ box n := by simp [mem_box]
  have h : blockSite n d i ∈ window (2*n*d*N) n (shift (2*n*d) (rep i)) :=
    Finset.mem_image.mpr ⟨_,e,rfl⟩
  have a : RegularNet.slot B 2 (blockSite n d i) ≤
      (window (2*n*d*N) n (shift (2*n*d) (rep i))).sup (balanced c D B) :=
    (show _ ≤ balanced c D B (blockSite n d i) from le_sup_right).trans
      (Finset.le_sup (f := balanced c D B) h)
  exact a.1 (Finset.mem_singleton_self _)

theorem zone_disjoint (pn : 0 < n) (pd : 0 < d) (i l : Square N) (h : i ≠ l) :
    Disjoint (zones c D n b r j m d B i) (zones c D n b r j m d B l) := by
  have p := Nat.mul_pos pd (NeZero.pos N)
  exact block_disjoint (fun a z ↦ vertex_disjoint (balanced_geo _ _ _).separated pn p _
    a (Finset.mem_univ _) z (Finset.mem_univ _)) i l h

theorem mode_in_zone (pd : 0 < d) (size : vertexSize b r j m ≤ n) (i : Square N) :
    blockMode n d i ∈ (zones c D n b r j m d B i).1 := by
  let z : Grid d := (⟨0,pd⟩,⟨0,pd⟩)
  let l := blockEquiv d N (i,z)
  let a := edgeLoss b (radius r j m)
  have p : 0 < a := by
    have e := radius_pos r j m
    unfold a edgeLoss edgeMargin
    omega
  have e : blockSite n d i = placeAt n l ((n:ℤ),(0:ℤ)) := by
    have y : gridPoint l = shift d (rep i) := by
      unfold l
      rw [block_location]
      ext <;> simp [gridPoint,z]
    rw [blockSite,placeAt,Relabel.move,y,← shift_mul,mul_assoc (2*n) d N,add_comm]
  have v : blockSite n d i ∈ corner n a l := by
    rw [e]
    exact corner_of_offset (vertex_lengths size).2.2.1 (by dsimp; unfold a at p; omega)
  have h : RegularNet.slot B 2 (blockSite n d i) ≤ zones c D n b r j m d B i := by
    refine le_trans (show _ ≤ balanced c D B (blockSite n d i) from le_sup_right) ?_
    exact (Finset.le_sup (f := balanced c D B) v).trans
      (block_mono (vertexNet c D n b r j m B) i z)
  exact h.1 (Finset.mem_singleton_self _)

theorem mode_injective (pn : 0 < n) (pd : 0 < d) :
    Function.Injective (blockMode n d (N := N)) := by
  intro i l e
  have k : blockSite n d i = blockSite n d l := congrArg Prod.fst e
  have t := congrArg (fun x ↦ wrap (2*n*d*N) (x + -((n:ℤ),(0:ℤ)))) k
  simp only [blockSite,wrap_add_wrap,add_neg_cancel_right] at t
  exact anchor_injective (by positivity : 0 < 2*n*d) t

end Onsiteability.Face
