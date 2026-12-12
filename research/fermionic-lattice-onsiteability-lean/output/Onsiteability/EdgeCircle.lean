import Onsiteability.EdgeStrip

/-!
# A circle that reads only one chosen edge

The central rectangle traverses the circle once. Every branch and
every other edge is assigned coordinate zero. The endpoint gap in
physical space controls the step through this identified coordinate.
-/

noncomputable section
namespace Onsiteability.Face.Side
open Tangent
open scoped Classical

variable {n N w M J : ℕ} {x y : Site} {d : Side} {i : Grid N}

def along (M w : ℕ) (x : Site) : ℤ := if span M w x then x.1+M else 0

theorem bounds (M w : ℕ) (x : Site) (p : 0 < M) :
    0 ≤ along M w x ∧ along M w x < 2*(M:ℤ) := by
  unfold along
  split
  · next h => unfold span inside at h; omega
  omega

theorem gap_in (a : span M w x) (b : inside w y.2) (h : close J x y) :
    ∃ l : ℤ, |along M w x - along M w y - l*(2*M:ℤ)| ≤ J := by
  rw [along,ite_eq_left a,along]
  split
  · refine ⟨0,?_⟩
    rw [zero_mul,sub_zero,abs_le]
    unfold close at h
    omega
  next k =>
    unfold span at a k
    unfold inside at a b k
    unfold close at h
    by_cases t : y.1 < -(M:ℤ)
    · exact ⟨0,by rw [zero_mul,abs_le]; omega⟩
    exact ⟨1,by rw [one_mul,abs_le]; omega⟩

theorem gap (pn : 0 < n) (p : 3 ≤ N) (len : M+w+J ≤ n) (d : Side) (i : Grid N)
    (a : x ∈ strip n N w) (b : y ∈ strip n N w) (e : Near (2*n*N) J x y) :
    ∃ l : ℤ, |along M w (d.chart n i x) - along M w (d.chart n i y) - l*(2*M:ℤ)| ≤ J := by
  by_cases u : span M w (d.chart n i x)
  · exact gap_in u (no_branch pn p len u b e) (chart_close pn p len u e)
  by_cases v : span M w (d.chart n i y)
  · obtain ⟨l,h⟩ := gap_in v (no_branch pn p len v a e.rev) (chart_close pn p len v e.rev)
    refine ⟨-l,?_⟩
    rw [neg_mul,abs_le]
    rw [abs_le] at h
    omega
  exact ⟨0,by simp [along,u,v]⟩

def circle (n w : ℕ) (pm : 0 < M) (i : Grid N) (d : Side) : CircleNet where
  n := fun _ ↦ ⊥
  separated := fun _ _ _ ↦ disjoint_bot_left
  active := strip n N w
  coord x := along M w (d.chart n i x)
  period := 2*(M:ℝ)
  pos := by positivity

theorem circle_step (pn : 0 < n) (p : 3 ≤ N) (pm : 0 < M) (len : M+w+J ≤ n)
    (d : Side) (i : Grid N) : (d.circle n w pm i).Step (2*n*N) J J := by
  intro x hx y hy h k
  obtain ⟨l,b⟩ := gap pn p len d i hx hy h
  refine ⟨k+l,?_⟩
  let a := along M w (d.chart n i x)
  let c := along M w (d.chart n i y)
  have r : |(a:ℝ)-c-(l:ℝ)*(2*M)| ≤ J := by exact_mod_cast b
  change |(a:ℝ) + k*(2*M) - ((c:ℝ) + ((k+l:ℤ):ℝ)*(2*M))| ≤ J
  rwa [Int.cast_add,show (a:ℝ)+k*(2*M)-(c+(k+l:ℝ)*(2*M)) = a-c-l*(2*M) by ring]

theorem reading_slice (pm : 0 < M) (d : Side) (i : Grid N) (n w : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 2*M) :
    x ∈ (d.circle n w pm i).slice a b ↔ x ∈ strip n N w ∧
      span M w (d.chart n i x) ∧ a ≤ (d.chart n i x).1 + (M:ℝ) ∧ (d.chart n i x).1 + (M:ℝ) < b := by
  let r := along M w (d.chart n i x)
  have h : (0:ℝ) ≤ r ∧ (r:ℝ) < 2*M := by exact_mod_cast bounds M w (d.chart n i x) pm
  rw [CircleNet.mem]
  change x ∈ strip n N w ∧ (∃ k : ℤ, a ≤ (r:ℝ)+k*(2*M) ∧ (r:ℝ)+k*(2*M) < b) ↔ _
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨k,l,t⟩
    have z : k = 0 := by
      rcases lt_trichotomy k 0 with m|m|m
      · have u : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [show (0:ℝ) ≤ M by positivity]
      · exact m
      have u : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [show (0:ℝ) ≤ M by positivity]
    subst k
    by_cases e : span M w (d.chart n i x)
    · exact ⟨e,by simpa [r,along,e] using l,by simpa [r,along,e] using t⟩
    simp [r,along,e] at l
    linarith
  rintro ⟨e,l,t⟩
  exact ⟨0,by simpa [r,along,e] using l,by simpa [r,along,e] using t⟩

end Onsiteability.Face.Side
