import Onsiteability.InteriorAction
import Onsiteability.Trim

/-!
# Changing the factorization without changing the left discrepancy

The quotient of two left factors also has a right expression. The
intersection of the two supports lies strictly in the interior even
if the two cuts are different.
-/

noncomputable section
namespace Onsiteability

theorem difference_invariant {H : Type} [Group H] {a b x y : H}
    (h : act a (x⁻¹ * y) = act b (x⁻¹ * y)) :
    act a x * (act b x)⁻¹ = act a y * (act b y)⁻¹ := by
  have e : ∀ z, act a z = act b z → act a (x*z) * (act b (x*z))⁻¹ =
      act a x * (act b x)⁻¹ := by
    intro z hz
    rw [act_mul,act_mul,hz,mul_inv_rev]
    group
  simpa only [mul_inv_cancel_left] using (e _ h).symm

theorem factor_difference {R S T : Region} {u v x y : U}
    (hu : LocalEven R u) (hv : LocalEven S v) (hx : LocalEven R x) (hy : LocalEven S y)
    (h : u*v = x*y) (m : R ⊓ S ≤ T) : LocalEven T (u⁻¹*x) := by
  have e : u⁻¹*x = v*y⁻¹ := by
    have a := congrArg (fun z ↦ u⁻¹ * z * y⁻¹) h
    simpa only [inv_mul_cancel,one_mul,← mul_assoc,mul_inv_cancel_right] using a.symm
  have z : LocalEven S (u⁻¹*x) := e.symm ▸ hv.mul hy.inv
  exact ((hu.inv.mul hx).inf z).mono m

theorem CircleNet.overlap (s : CircleNet) {a b w : ℝ} (hw : 0 ≤ w) (p : a+2*w ≤ b)
    (q : b+2*w ≤ a+s.period) :
    s.arc (a-w) (b-w) ⊓ s.arc (a+w) (b+w) ≤ s.arc (a+w) (b-w) := by
  have d : Disjoint (s.arc (a-w) (a+w)) (s.arc (a+w) (b+w)) :=
    s.disjoint le_rfl (by linarith)
  rw [← s.split (by linarith : a-w ≤ a+w) (by linarith : a+w ≤ b-w),inf_sup_right,
    disjoint_iff.mp d,bot_sup_eq]
  exact inf_le_left

namespace Cut
variable (d : Cut) (c : Cell) {D : Disk} {r : ℕ} (h : D.Large r) (I : Arc)

def leftArena : Finset Site :=
  (d.circle c h).slice (I.start - buffer r/2) (I.start + I.length - buffer r/2)

def rightArena : Finset Site :=
  (d.circle c h).slice (I.start + buffer r/2) (I.start + I.length + buffer r/2)

theorem arena_inter (ht : D.Long r I) :
    (d.leftArena c h I).sup (d.net D r c) ⊓ (d.rightArena c h I).sup (d.net D r c) ≤
      (d.middle D r I).sup (d.net D r c) := by
  rw [← d.circle_middle c h]
  have p := buffer_pos r
  exact (d.circle c h).overlap (by positivity : 0 ≤ buffer r/2)
    (by linarith [ht.1] : I.start+2*(buffer r/2) ≤ I.start+I.length)
    (by change _ ≤ _ + D.circumference; linarith [ht.2])

theorem left_sub {t : ℝ} (ht : t + buffer r ≤ I.length) :
    d.expanded D r I.start t ⊆ d.leftArena c h I := by
  rw [← d.circle_expanded c h]
  exact (d.circle c h).slice_mono (by nlinarith [buffer_estimate r])
    (by nlinarith [buffer_estimate r])

theorem right_sub {t : ℝ} (ht : buffer r ≤ t) :
    d.expanded D r (I.start+t) (I.length-t) ⊆ d.rightArena c h I := by
  rw [← d.circle_expanded c h]
  exact (d.circle c h).slice_mono (by nlinarith [buffer_estimate r])
    (by nlinarith [buffer_estimate r])

end Cut
end Onsiteability
