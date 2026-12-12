import Onsiteability.FlowCalculus
import Onsiteability.IndexClass

/-! # A single squared index and its two possible forms on a long circle -/

noncomputable section
namespace Onsiteability.CircleNet

variable {s : CircleNet} {w : ℝ} {u : U}

theorem Range.uniform (h : s.Range u w) (hw : 0 ≤ w) (hp : 16*w ≤ s.period) (a b : ℝ) :
    s.flow u w a = s.flow u w b := by
  have near (x y : ℝ) (l : x ≤ y) (k : y ≤ x+s.period/2) :
      s.flow u w x = s.flow u w y :=
    (h.constant hw (by linarith : x-2*w+2*w ≤ x) (by linarith)).symm.trans
      (h.constant hw (by linarith) (by linarith))
  have pos : 0 < s.period/2 := half_pos s.pos
  have ordered (x y : ℝ) (l : x ≤ y) : s.flow u w x = s.flow u w y := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/(s.period/2))
    have e := (div_lt_iff₀ pos).mp hn
    clear hn
    induction n generalizing x with
    | zero => push_cast at e; linarith
    | succ n ih =>
      push_cast at e
      by_cases k : y ≤ x+s.period/2
      · exact near x y l k
      · exact (near x (x+s.period/2) (by linarith) le_rfl).trans
          (ih (x+s.period/2) (by linarith) (by linarith))
  exact (le_total a b).elim (ordered a b) (fun z ↦ (ordered b a z).symm)

theorem Range.shape (h : s.Range u w) (hw : 0 ≤ w) (hp : 6*w ≤ s.period) (t : ℝ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (s.flow u w t = (a:ℚ)^2 / (b:ℚ)^2 ∨ s.flow u w t = 2*(a:ℚ)^2 / (b:ℚ)^2) := by
  obtain ⟨a,ha,v⟩ := (h.band_at hw hp t).shape
  refine ⟨a,states (s.halfL w t),ha,states_pos _,?_⟩
  unfold flow Cut.ratio
  rcases v with c|c
  · left
    rw [c,Nat.cast_pow]
  · right
    rw [c,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]

end Onsiteability.CircleNet
