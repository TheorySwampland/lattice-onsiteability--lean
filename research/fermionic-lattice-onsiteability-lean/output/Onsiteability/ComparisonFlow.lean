import Onsiteability.BeltConjugation

/-! # Common comparison scale for a finite set of lifts and their defects -/

noncomputable section
namespace Onsiteability.Cut

variable {D : Disk} {m R : ℕ} {d : Cut} {c : Cell} {u : U} {C : Circuit}

theorem comparison_scale (h : m+16*(m*m) ≤ R) :
    8*(↑(3*(m*m):ℕ):ℝ) ≤ buffer R / 10 := by
  have v : 2*m ≤ R := by
    by_cases e : m = 0
    · simp [e]
    · nlinarith
  have v' : 2*(m:ℝ) ≤ R := by exact_mod_cast v
  have k := pow_le_pow_left₀ (by positivity) v' 2
  unfold buffer
  push_cast
  nlinarith [sq_nonneg (m:ℝ),show 0 ≤ (R:ℝ) by positivity]

theorem comparison_range (hd : D.Large R) (hr : m+16*(m*m) ≤ R)
    (hu : LocalEven ((d.belt D R).sup (d.net D R c)) u)
    (p : Bidirectional (d.net D R c) d.inside (3*(m*m)) u) :
    (d.circle c hd).Range u (buffer R/10) := by
  have e := d.circle_step c hd (3*(m*m))
  have g := d.geometric c D R
  have h := comparison_scale hr
  exact ⟨preserves_even hu.2,
    e.propagate h g hu (p.forward.shrink Finset.inter_subset_left),
    e.propagate h g hu.inv (p.backward.shrink Finset.inter_subset_left)⟩

theorem circuit_flow (hd : D.Large R)
    (h : ValidCircuit (d.net D R c) (d.belt D R) 0 R C) :
    (d.circle c hd).Range (value C) (buffer R/10) ∧
      ∀ t, (d.circle c hd).flow (value C) (buffer R/10) t = 1 := by
  have w : (R:ℝ) * (8*R) ≤ buffer R / 10 := by
    unfold buffer
    nlinarith [sq_nonneg (R:ℝ)]
  have p := buffer_pos R
  have e := d.circle_step c hd R
  refine ⟨e.range (by positivity) w h,fun t ↦ ?_⟩
  exact e.ratio_one (by positivity) w h (by linarith : t-buffer R + 3*(buffer R/10) ≤ t)
    (by change _ ≤ _ + D.circumference; linarith [hd.long])

theorem index_of_flow (hd : D.Large R) (hu : LocalEven ((d.belt D R).sup (d.net D R c)) u)
    (h : (d.circle c hd).Range u (buffer R/10))
    (f : ∀ t, (d.circle c hd).flow u (buffer R/10) t = 1) : d.IndexOne D R c u := by
  intro t
  have p := buffer_pos R
  have x := (h.test hu.1 (by positivity) (by linarith : t-buffer R+2*(buffer R/10) ≤ t)
    (by linarith : t+2*(buffer R/10) ≤ t+buffer R)
    (by change _ ≤ _ + D.circumference; linarith [hd.long])).mpr (f t)
  have a := d.circle_arc c hd (t-buffer R) (buffer R)
  rw [sub_add_cancel] at a
  rw [a,d.circle_arc c hd t (buffer R)] at x
  exact x

end Onsiteability.Cut
