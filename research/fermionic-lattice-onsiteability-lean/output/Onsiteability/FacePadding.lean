import Onsiteability.CircuitPlacement

/-!
# One regular balancing slot per site for all face defects

The slots use tag two. Both the original action and the reference
can be tensored with the same honest representation on these factors.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

def balanced (c : Cell) (D : ℕ) (B : Type) := enlarged c D ⊔ RegularNet.slot B 2

theorem balanced_geo (c : Cell) (D : ℕ) (B : Type) : Geometric (balanced c D B) :=
  (geo c D).join (RegularNet.geometric B 2)

theorem balanced_fresh (c : Cell) (D : ℕ) (B : Type) (x y : Site) :
    Disjoint (enlarged c D x) (RegularNet.slot B 2 y) := by
  rw [RegularNet.asDevice,enlarged,Pi.sup_apply,disjoint_sup_left]
  exact ⟨Device.disjoint _ _ (Or.inr (by decide)),Device.disjoint _ _ (Or.inr (by decide))⟩

variable {n r N : ℕ}

def framePad (B : Type) (r : ℕ) (pn : 0 < n) (i : Grid N) :=
  (belt n (r+1) (RegularNet.geometric B 2) pn).relocated (RegularNet.geometric B 2).separated
    (p := placeAt n i) (fun _ a _ b eq ↦ unique_offset
      (Finset.mem_sdiff.mp a).1 (Finset.mem_sdiff.mp b).1 eq)

theorem joined_at (c : Cell) (D : ℕ) (B : Type) (r : ℕ) (pn : 0 < n) (i : Grid N) (x : Site) :
    (rimAt c D r pn i).joined (framePad B r pn i) x =
      if x ∈ frame n (r+1) then balanced c D B (placeAt n i x) else ⊥ := by
  by_cases h : x ∈ frame n (r+1) <;>
    simp [rimAt,framePad,CircleNet.joined,CircleNet.relocated,belt,h,balanced]

theorem frame_padding (c : Cell) (D : ℕ) (B : Type) (pn : 0 < n)
    (hn : threshold (bufferNat (r+1)) ≤ n) (i : Grid N) :
    (rimAt c D r pn i).Padding (framePad B r pn i) (6*width r) (frameBound r) := by
  let t := framePad B r pn i
  let s := rimAt c D r pn i
  have same : t.active = frame n (r+1) := rfl
  have modes (x) (hx : x ∈ t.active) : (t.n x).1.Nonempty := by
    rw [same] at hx
    simp [t,framePad,belt,CircleNet.relocated,hx,RegularNet.slot]
  refine ⟨Finset.Subset.refl _,rfl,rfl,?_,?_,
    frame_mode hn same rfl rfl modes,frame_small hn same rfl rfl⟩
  · unfold rimAt framePad
    erw [CircleNet.relocated_whole,CircleNet.relocated_whole]
    exact Finset.disjoint_sup_left.mpr fun x _ ↦ Finset.disjoint_sup_right.mpr fun y _ ↦
      balanced_fresh c D B x y
  intro x y e
  rw [joined_at,joined_at]
  split
  · next hx =>
    split
    · next hy =>
      exact (balanced_geo c D B).separated _ _ fun b ↦ e (unique_offset
        (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 b)
    · exact disjoint_bot_right
  · exact disjoint_bot_left

theorem frame_circuit (c : Cell) (D : ℕ) (B : Type) (pn : 0 < n)
    (hn : threshold (bufferNat (r+1)) ≤ n) (i : Grid N) {u : U}
    (h : (rimAt c D r pn i).Reads u (6*width r) 1) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced c D B) ((frame n (r+1)).image (placeAt n i)) (2*n*N)
        (frameBound r) C ∧ value C = u := by
  obtain ⟨C,m,v,b⟩ := frame_form hn rfl (frame_padding c D B pn hn i) h
  refine ⟨pushCircuit (placeAt n i) C,by rw [push_length,m],?_,by rw [push_value,b]⟩
  apply v.place
  · exact fun _ a _ d e ↦ unique_offset (Finset.mem_sdiff.mp a).1 (Finset.mem_sdiff.mp d).1 e
  · intro x hx
    rw [joined_at,ite_eq_left (show x ∈ frame n (r+1) from hx)]
  exact fun _ _ e ↦ e.moved _ _

end Onsiteability.Face
