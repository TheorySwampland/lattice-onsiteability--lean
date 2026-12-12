import Onsiteability.ModeTurns
import Onsiteability.RimIndex

/-!
# The non-rational branch of the directed index

An onsite quarter turn transports the shifted Majorana to the second
axis. Their combined action moves an entire complex mode. Positivity
selects the square root of the combined squared flow.
-/

noncomputable section
namespace Onsiteability

theorem CircleNet.Range.double_flow {s : CircleNet} {w : ℝ} {u p : U}
    (h : s.Range u w) (k : s.Range p w) (m : s.Range (u * Onsiteability.act p u) w)
    (hw : 0 ≤ w) (hp : 32*w ≤ s.period) (a : ℝ) :
    s.flow (u * Onsiteability.act p u) w a = (s.flow u w a)^2 := by
  have e := k.act h hw
  rw [← m.scale hw (by linarith : w ≤ w+3*w) (by linarith),
    h.product e hw (by linarith) (by linarith),k.flow_act h hw (by linarith),pow_two]

namespace Tangent
open Majorana
variable {n : ℕ} {f : Site → Address}

theorem one_step {t : Site → Region} {u : U} (h : Geometric t)
    (pn : 0 < n) (hn : threshold 8 ≤ n) (q : Bidirectional t (rim n) 1 u) :
    (belt n 1 h pn).Range u 8 := by
  have v := belt_step h pn (by have := rim_room hn; omega : 2*1 ≤ n) 1
  exact ⟨Cut.preserves_even q.localEven.2,v.propagate (by norm_num) h q.localEven q.forward,
    v.propagate (by norm_num) h q.localEven.inv q.backward⟩

theorem majorana_shift (hf : ∀ i, (f i).1 = i) (pn : 0 < n) (hn : threshold 8 ≤ n) :
    let s := belt n 1 (geometric hf) pn
    ∃ u : U, LocalEven ((rim n).sup (sites f)) u ∧ Shifts (rim n) f u (step n) ∧
      Bidirectional (sites f) (rim n) 1 u ∧ s.Range u 8 ∧ ∀ a, s.flow u 8 a = 2 := by
  let t := sites f
  let s := belt n 1 (geometric hf) pn
  obtain ⟨u,l,h⟩ := signed_permutation hf (step n)
  obtain ⟨p,v,m,z⟩ := turns (rim n) hf
  have r := h.propagation hf l step_near
  have g := geometric hf
  have q : s.Range u 8 := one_step g pn hn r
  have b : s.Range p 8 := one_step g pn hn (m.propagation g v (fun x ↦ by
    change close 1 x.val x.val
    simp [close]))
  have j : LocalEven ((rim n).sup t) (u * Onsiteability.act p u) := l.mul ((v.mul l).mul v.inv)
  have k := z.combined h
  have w := shift_range g pn hn j k
  have enough : 32*(8:ℝ) ≤ s.period := by
    have a : (800:ℝ) ≤ n := by exact_mod_cast rim_room hn
    change 32*8 ≤ 2*Real.pi*n
    nlinarith [Real.two_le_pi]
  refine ⟨u,l,h,r,q,fun a ↦ ?_⟩
  have d : states (t (-1,-1)) = 2 := by simp [t,sites,port,states_eq]
  have eq : s.flow (u * Onsiteability.act p u) 8 a = (states (t (-1,-1)) : ℚ)^2 :=
    shift_flow g pn hn j k a
  rw [q.double_flow b w (by norm_num) enough,d,Nat.cast_ofNat] at eq
  have pos := s.flow_pos u 8 a
  change s.flow u 8 a = 2
  nlinarith

end Tangent
end Onsiteability
