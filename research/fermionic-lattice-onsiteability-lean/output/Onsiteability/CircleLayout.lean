import Onsiteability.CirclePadding

/-! # Producing the physical cut layout at any real coordinate -/

noncomputable section
namespace Onsiteability.CircleNet
open Cut

variable (s p : CircleNet) (w t : ℝ)

def layout : BandLayout where
  K := s.arc (t-5*w) t
  J := s.arc t (t+5*w)
  I := s.band w t
  V := s.halfL w t
  W := s.halfR w t
  L := s.left w t
  R := s.right w t
  O := s.outsideL w t
  P := s.outsideR w t
  A := p.halfL w t
  B := p.halfR w t
  carrier := p.slice (t-w) (t+w)

def Tests (u : U) : Prop :=
  ∀ t, IndexOneAt s.whole (s.arc (t-5*w) t) (s.arc t (t+5*w)) u

variable {s p w t} {u : U} {r : ℕ}

theorem Padding.full (h : s.Padding p w r) (w₀ : 0 ≤ w) (t : ℝ) :
    (s.layout p w t).full = ((s.layout p w t).carrier).sup (s.joined p) := by
  change s.band w t ⊔ p.halfL w t ⊔ p.halfR w t = (p.slice (t-w) (t+w)).sup (s.joined p)
  rw [sup_assoc,← p.halves w₀,h.join]
  rfl

theorem Padding.valid (h : s.Padding p w r) (hu : s.Range u w)
    (w₀ : 0 ≤ w) (hw : 16*w ≤ s.period) (test : s.Tests w u) (t : ℝ) :
    (s.layout p w t).Valid u s.whole (s.joined p) p.active 0 r := by
  have a : t-5*w+2*w ≤ t := by linarith
  have b : t+2*w ≤ t+5*w := by linarith
  have d : t+5*w+6*w ≤ t-5*w+s.period := by linarith
  have e : (p.halfL w t).1.Nonempty := by
    simpa only [halfL,sub_add_cancel] using h.mode (t-w)
  refine ⟨hu.window_left w₀ a b d,hu.window_right w₀ a b d,s.halves w₀ t,
    half_disjoint (by linarith) t,test t,h.fresh.mono_right (sup_le (p.sub _ _) (p.sub _ _)),
    half_disjoint (by rw [← h.period]; linarith) t,e,h.mode t,
    (h.full w₀ t).le,?_,p.slice_sub _ _,h.small _ _ (by linarith)⟩
  change (p.slice (t-w) (t+w)).Nonempty
  have m := h.has_mode (show t-w+w ≤ t+w by linarith)
  by_contra! he
  rw [he,Finset.sup_empty] at m
  exact Finset.not_nonempty_empty m

theorem arc_period_left (s : CircleNet) (a b : ℝ) :
    s.arc (s.period+a) (s.period+b) = s.arc a b := by
  rw [add_comm s.period,add_comm s.period,s.arc_shift]

theorem Padding.period_layout (h : s.Padding p w r) :
    s.layout p w s.period = s.layout p w 0 := by
  have ap (a b : ℝ) : p.arc (s.period+a) (s.period+b) = p.arc a b := by
    rw [h.period,p.arc_period_left]
  have sp (a b : ℝ) : p.slice (s.period+a) (s.period+b) = p.slice a b := by
    rw [h.period,add_comm p.period,add_comm p.period,p.slice_shift]
  have x (a : ℝ) : s.arc (s.period+a) s.period = s.arc a 0 := by
    simpa only [add_zero] using s.arc_period_left a 0
  have y (a : ℝ) : s.arc s.period (s.period+a) = s.arc 0 a := by
    simpa only [add_zero] using s.arc_period_left 0 a
  have v (a : ℝ) : p.arc (s.period+a) s.period = p.arc a 0 := by
    simpa only [add_zero] using ap a 0
  have z (a : ℝ) : p.arc s.period (s.period+a) = p.arc 0 a := by
    simpa only [add_zero] using ap 0 a
  simp only [layout,band,left,right,outsideL,outsideR,halfL,halfR,sub_eq_add_neg,zero_add,
    x,y,z,v,s.arc_period_left,sp]

end Onsiteability.CircleNet
