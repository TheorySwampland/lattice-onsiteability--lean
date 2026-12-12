import Onsiteability.PackNetwork
import Onsiteability.PeriodicGrid

/-!
# Assign one new mode to each coarse cell

Several coarse cells may be in a single old block. Encode the offset
from the coarse anchor to the block representative by its index in a
fixed finite box. This gives pairwise distinct mode addresses with a
volume-independent bound, including across the torus seam.
-/

noncomputable section
namespace Onsiteability.Pack
open Texture

variable {N r n d : ℕ}

theorem near_offset {x y : Site} (hy : y ∈ torus N) (h : Near N r y (wrap N x)) :
    ∃ u : ↥(box r), y = wrap N (x + u.val) := by
  obtain ⟨k,hk⟩ := h
  let z := y - (wrap N x + shift N k)
  have hz : z ∈ box r := mem_box.mpr hk
  refine ⟨⟨z,hz⟩,?_⟩
  change y = wrap N (x + z)
  rw [← wrap_add_wrap N x z,show wrap N x + z = y + shift N (-k) from by
      have he : shift N (-k) = -shift N k := by simp [shift]
      rw [he]; unfold z; abel,
    wrap_add_period,wrap_of_mem hy]

variable [NeZero n] {b : Blocking (d*n)}

theorem window_rep (z : Site) :
    window (d*n) r (shift d (rep (reduce n z))) = window (d*n) r (shift d z) := by
  have h0 : rep (0 : Square n) = 0 := Prod.ext (by simp [rep]) (by simp [rep])
  simpa only [zero_add,h0] using window_shift (n := n) (q := d) (r := r) 0 z

theorem assign (hd : 0 < d) (hb : b.Bounded r) (t : ℕ) :
    ∃ (α : Square n → Site) (f : Square n → Address),
      Function.Injective f ∧ (∀ i, α i ∈ b.anchor) ∧
      (∀ z : Site, α (reduce n z) ∈ window (d*n) r (shift d z)) ∧
      ∀ i, f i ∈ (extra b (box r).card t (α i)).1 := by
  have hloc (i : Square n) : ∃ a ∈ b.anchor, ∃ u : ↥(box r),
      a = wrap (d*n) (shift d (rep i) + u.val) := by
    have hp := wrap_mem (Nat.mul_pos hd (NeZero.pos n)) (shift d (rep i))
    rw [← b.covers] at hp
    obtain ⟨a,ha,hz⟩ := Finset.mem_biUnion.mp hp
    have hh := b.rooted a ha
    exact ⟨a,ha,near_offset (b.block_subset_torus ha hh) ((hb a ha).1 a hh _ hz)⟩
  choose α ha u hu using hloc
  let idx := Fintype.equivFinOfCardEq (Fintype.card_coe (box r))
  let f (i : Square n) := mode (b.extra (α i)) (α i) (idx (u i)).val
  refine ⟨α,f,?_,ha,fun z ↦ ?_,fun i ↦ ?_⟩
  · intro i j he
    have hα : α i = α j := congrArg (fun x : Address ↦ x.1) he
    have hn : (b.extra (α i)).modes + (idx (u i)).val =
        (b.extra (α j)).modes + (idx (u j)).val := congrArg (fun x : Address ↦ x.2.2) he
    rw [hα] at hn
    have hs := idx.injective (Fin.ext (Nat.add_left_cancel hn))
    rw [hu i,hu j,hs] at hα
    have h' := congrArg (fun x ↦ wrap (d*n) (x + -(u j).val)) hα
    simp only [wrap_add_wrap,add_neg_cancel_right] at h'
    exact anchor_injective hd h'
  · rw [← window_rep (n := n),hu]
    exact Finset.mem_image_of_mem _ (u _).property
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (idx (u i)).isLt,rfl⟩

theorem placed (t : ℕ) (c : Cell) {α : Square n → Site} {f : Square n → Address}
    (ha : ∀ i, α i ∈ b.anchor) (hw : ∀ z : Site, α (reduce n z) ∈ window (d*n) r (shift d z))
    (hf : ∀ i, f i ∈ (extra b (box r).card t (α i)).1) :
    Placed (rawNet b (box r).card t c) d r f := by
  intro i
  have hm := hw (rep i)
  rw [reduce_rep] at hm
  have hl := Finset.le_sup_of_le hm (new_le b (box r).card t c (ha i))
  exact hl.1 (hf i)

end Onsiteability.Pack
