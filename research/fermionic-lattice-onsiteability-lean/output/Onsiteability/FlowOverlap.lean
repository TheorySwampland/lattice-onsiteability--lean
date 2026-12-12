import Onsiteability.FlowTable
import Onsiteability.IndexTensor

/-! # Orientation and exact stability of the rational flow under a spectator net -/

noncomputable section
namespace Onsiteability.CircleNet

variable {s z : CircleNet} {w a t b : ℝ} {u : U}

theorem Range.overlap (h : s.Range u w) (hu : u.val ∈ localAlg s.whole)
    (hw : 0 ≤ w) (ah : a+2*w ≤ t) (bh : t+2*w ≤ b) (ab : b+6*w ≤ a+s.period) :
    overlapIndex s.whole (s.arc a t) (s.arc t b) u ^ 2 = (s.flow u⁻¹ w t : ℝ) :=
  Cut.overlap_index_sq hu (h.inv.window_left hw ah bh ab) (h.inv.window_right hw ah bh ab)
    (s.halves hw t) (half_disjoint (by linarith : 2*w ≤ s.period) t)

theorem Range.oriented (h : s.Range u w) (hu : u.val ∈ localAlg s.whole)
    (hw : 0 ≤ w) (p : 16*w ≤ s.period) (t : ℝ) :
    overlapIndex s.whole (s.left w t) (s.right w t) u ^ 2 = (s.flow u w t : ℝ)⁻¹ := by
  unfold left right
  rw [h.overlap hu hw (by linarith) (by linarith) (by linarith),h.flow_inv hw p,Rat.cast_inv]

def rest (R S : Region) : Region := (R.1 \ S.1,R.2 \ S.2)

theorem split_rest (R S : Region) : R ⊓ S ⊔ rest R S = R := by
  ext <;> simp [rest]

theorem rest_le {R S : Region} (h : R ≤ S) (T : Region) : rest R T ≤ rest S T :=
  ⟨Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _),
   Finset.sdiff_subset_sdiff h.2 (Finset.Subset.refl _)⟩

theorem rest_disjoint (R S : Region) : Disjoint S (rest R S) :=
  Prod.disjoint_iff.mpr ⟨Finset.sdiff_disjoint.symm,Finset.sdiff_disjoint.symm⟩

theorem Range.same_flow (h : s.Range u w) (k : z.Range u w) (hu : LocalEven s.whole u)
    (hw : 0 ≤ w) (p : 16*w ≤ s.period) (q : 16*w ≤ z.period)
    (le : s.whole ≤ z.whole) (t : ℝ)
    (a : z.left w t ⊓ s.whole = s.left w t) (b : z.right w t ⊓ s.whole = s.right w t) :
    z.flow u w t = s.flow u w t := by
  have m := overlapIndex_padding (rest_disjoint z.whole s.whole)
    (s.sub (t-2*w) t) (s.sub t (t+2*w)) (rest_le (z.sub (t-2*w) t) s.whole)
    (rest_le (z.sub t (t+2*w)) s.whole) hu
  have x := split_rest (z.left w t) s.whole
  have y := split_rest (z.right w t) s.whole
  have g := split_rest z.whole s.whole
  rw [inf_eq_right.mpr le] at g
  rw [a] at x
  rw [b] at y
  unfold left at x
  unfold right at y
  rw [g,x,y] at m
  have e := k.oriented (localAlg_mono le hu.1) hw q t
  have n : overlapIndex z.whole (z.left w t) (z.right w t) u =
      overlapIndex s.whole (s.left w t) (s.right w t) u := m
  rw [n,h.oriented hu.1 hw p,inv_inj] at e
  exact_mod_cast e.symm

end Onsiteability.CircleNet
