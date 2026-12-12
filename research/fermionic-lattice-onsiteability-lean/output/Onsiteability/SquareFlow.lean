import Onsiteability.SquareSupport

/-! # Propagate the common top measurement to every cut of the square -/

noncomputable section
namespace Onsiteability.Tangent
open Real

variable {n k r N m : ℕ}

theorem buffer_nat_pos (r : ℕ) : 1 ≤ bufferNat r := by
  change 0 < 100*(r+1)^2
  positivity

theorem large_disk (h : threshold (bufferNat r) ≤ n) : (disk n).Large r := by
  have v := room (buffer_nat_pos r) h
  have z : 20*bufferNat r ≤ n := by omega
  have w : 20*(bufferNat r:ℝ) ≤ n := by exact_mod_cast z
  rw [bufferNat_cast] at w
  exact w

theorem enough (h : threshold (bufferNat r) ≤ n) : 0 < n ∧ 2*r ≤ n := by
  have v := room (buffer_nat_pos r) h
  have a := bufferNat_le r
  have b := buffer_nat_pos r
  omega

theorem flow_top {z : CircleNet} {u : U} (h : z.Range u (buffer r/10))
    (len : 16*buffer r ≤ z.period) (n : ℕ) (a : ℝ) :
    z.flow u (buffer r/10) a = z.flow u (bufferNat r) (between n 0) := by
  have p := buffer_pos r
  have q : 0 ≤ buffer r/10 := by linarith
  rw [bufferNat_cast,h.scale q (by linarith : buffer r/10 ≤ buffer r) (by linarith)]
  exact h.uniform q (by linarith) _ _

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {L : ℕ} {T : Finset Site}

theorem all_cuts (a : threshold (bufferNat r) ≤ n) (b : threshold (bufferNat r) ≤ N)
    (hm : 3*m*(3*m) ≤ r) (v : f.Gates s L m T)
    (sub : (disk n).sites 0 ⊆ T) (sub' : square N ⊆ T) (g j : B)
    (h : ((plainCut (disk n)).circle f.cell (large_disk a)).Range
      (f.theta s L ((disk n).sites 0) g j) (buffer r/10))
    (q : (boundary N r f.cell (enough b).1).Range (f.theta s L (square N) g j) (buffer r/10))
    (x y : ℝ) :
    ((plainCut (disk n)).circle f.cell (large_disk a)).flow
      (f.theta s L ((disk n).sites 0) g j) (buffer r/10) x =
    (boundary N r f.cell (enough b).1).flow (f.theta s L (square N) g j) (buffer r/10) y := by
  have left : 16*buffer r ≤ (disk n).circumference := by linarith [(large_disk a).long,buffer_pos r]
  have right : 16*buffer r ≤ (disk N).circumference := by linarith [(large_disk b).long,buffer_pos r]
  rw [flow_top h left n x,flow_top q right N y]
  exact top_match (buffer_nat_pos r) a b (bufferNat_le r) (hm.trans (bufferNat_le r))
    (large_disk a) (enough b).1 v sub sub' g j

end Onsiteability.Tangent
