import Onsiteability.FaceBelt

/-!
# Onsite conjugation on a frame and the correction of its flow

The onsite unitary can have support on the entire square. The only
normalization property used on the frame follows from zero propagation.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {t : Site → Region} {A F : Finset Site} {u v : U}

theorem Bidirectional.stationary (q : Bidirectional t A 0 u) (g : Geometric t)
    (h : F ⊆ A) : Carries u (F.sup t) (F.sup t) := by
  refine Carries.aggregate fun i hi X hx ↦ localAlg_mono ?_
    (q.forward.nearby g q.localEven (h hi) X hx)
  refine Finset.sup_le fun j hj ↦ ?_
  have e := (Finset.mem_filter.mp hj).2
  unfold close at e
  have : j = i := by ext <;> omega
  rw [this]

theorem Carries.act_even {R S : Region} (h : Carries u R S) (e : IsEven u.val)
    (f : LocalEven R v) : LocalEven S (act u v) := by
  refine ⟨h _ f.1,?_⟩
  rw [IsEven,act_val,Cut.preserves_even e,show grade v.val = v.val from f.2]

namespace CircleNet

variable {s : CircleNet} {w : ℝ}

theorem stationary (q : Bidirectional s.n A 0 u) (g : Geometric s.n)
    (h : s.active ⊆ A) (hw : 0 ≤ w) : s.Range u w ∧ Carries u s.whole s.whole := by
  have y {b : U} (m : Bidirectional s.n A 0 b) : s.Expands b 0 := by
    intro x z _
    rw [sub_zero,add_zero]
    exact m.stationary g ((s.slice_sub x z).trans h)
  have z : s.Range u 0 := ⟨Cut.preserves_even q.localEven.2,y q,y q.inv⟩
  exact ⟨z.widen hw,q.stationary g h⟩

theorem Reads.correct {X Y T H Z : U} {a b j d : ℚ} (x : s.Reads X w a)
    (y : s.Reads Y w b) (h : s.Reads H w j) (z : s.Reads Z w d)
    (t : s.Range T w) (f : Carries T s.whole s.whole) (e : IsEven T.val)
    (hw : 0 ≤ w) (p : 48*w ≤ s.period) (law : a*b*j = d) :
    s.Reads (X * Onsiteability.act T Y * H * Z⁻¹) (6*w) 1 := by
  have v := t.act y.2.1 hw
  have m : s.Range (X * Onsiteability.act T Y * H) (5*w) := by
    rw [show 5*w = w+3*w+w by ring]
    exact (x.2.1.compose v hw (by linarith)).compose h.2.1 (by linarith) hw
  have ne : d ≠ 0 := by rw [← z.2.2 0]; exact (s.flow_pos _ _ _).ne'
  rw [show 6*w = 5*w+w by ring]
  refine ⟨((x.1.mul (f.act_even e y.1)).mul h.1).mul z.1.inv,
    m.compose z.2.1.inv (by linarith) hw,fun r ↦ ?_⟩
  rw [m.product z.2.1.inv (by linarith) hw (by linarith),
    x.2.1.five y.2.1 t h.2.1 hw (by linarith),z.2.1.flow_inv hw (by linarith),
    x.2.2,y.2.2,h.2.2,z.2.2,law,mul_inv_cancel₀ ne]

end CircleNet
end Onsiteability
