import Onsiteability.BeltNormal
import Onsiteability.CutComposition

/-!
# The squared index in real circular coordinates

Composition uses the right endpoint of an interval. After applying v,
the free middle shrinks by y on each side. The u-cut is therefore at
t-y. Constancy transports that ratio back to t on the same circle.
-/

noncomputable section
namespace Onsiteability.CircleNet

def flow (s : CircleNet) (u : U) (w t : ℝ) : ℚ :=
  Cut.ratio u (s.left w t) (s.band w t) (s.outsideL w t) (s.halfL w t)

theorem flow_pos (s : CircleNet) (u : U) (w t : ℝ) : 0 < s.flow u w t :=
  Cut.ratio_pos ..

variable {s : CircleNet} {u v : U} {x y w : ℝ}

theorem Expands.compose (h : s.Expands u x) (k : s.Expands v y) (hy : 0 ≤ y) :
    s.Expands (u*v) (x+y) := by
  intro a b p X hx
  rw [conjugate_mul,show a-(x+y) = a-y-x by ring,show b+(x+y) = b+y+x by ring]
  exact h _ _ (by linarith) _ (k a b p X hx)

theorem Range.compose (h : s.Range u x) (k : s.Range v y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    s.Range (u*v) (x+y) := by
  refine ⟨h.preserves.mul k.preserves,h.forward.compose k.forward hy,?_⟩
  rw [mul_inv_rev,add_comm]
  exact k.backward.compose h.backward hx

theorem Range.band_image (h : s.Range u x) (hy : 0 ≤ y) (t : ℝ) :
    Carries u (s.band y t) (s.band (x+y) t) := by
  have e := h.forward (t-y) (t+y) (by linarith)
  rw [show t-y-x = t-(x+y) by ring,show t+y+x = t+(x+y) by ring] at e
  exact e

theorem Range.product_at (h : s.Range u x) (k : s.Range v y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : 8*(x+y) ≤ s.period) (t : ℝ) :
    s.flow (u*v) (x+y) t = s.flow u x (t-y) * s.flow v y t := by
  let a := t-2*(x+y)
  have e : a+2*(x+y) = t := by unfold a; ring
  have h₁ := h.segment hx (by linarith : a+y+2*x ≤ t-y) (by linarith)
  have h₂ := k.segment hy (by linarith : a+2*y ≤ t) (by linarith)
  have h₃ := (h.compose k hx hy).segment (by positivity) e.le (by linarith)
  rw [show a+y+x = a+(x+y) by ring,show t-y-x = t-(x+y) by ring] at h₁
  have i : s.band x (a+y) ≤ s.band (x+y) a := s.mono (by linarith) (by linarith)
  have j : s.band x (t-y) ≤ s.band (x+y) t := s.mono (by linarith) (by linarith)
  have v' : Disjoint (s.halfL x (t-y)) (s.halfL y t) := s.disjoint le_rfl (by linarith)
  have eq : s.halfL (x+y) t = s.halfL x (t-y) ⊔ s.halfL y t := by
    unfold halfL
    rw [s.split (by linarith) (by linarith),show t-y-x = t-(x+y) by ring]
  exact Cut.Segment.composite_ratio h₁ h₂ h₃ i j (h.band_image hy a) (h.band_image hy t) v' eq

theorem Range.product (h : s.Range u x) (k : s.Range v y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : 8*(x+y) ≤ s.period) (t : ℝ) :
    s.flow (u*v) (x+y) t = s.flow u x t * s.flow v y t := by
  rw [h.product_at k hx hy p]
  have a := h.constant hx (by linarith : t-2*(x+y)+2*x ≤ t-y) (by linarith)
  have b := h.constant hx (by linarith : t-2*(x+y)+2*x ≤ t) (by linarith)
  exact congrArg (· * s.flow v y t) (a.symm.trans b)

end Onsiteability.CircleNet
