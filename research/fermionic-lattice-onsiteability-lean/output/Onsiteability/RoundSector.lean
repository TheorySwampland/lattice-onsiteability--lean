import Onsiteability.RoundDirection

/-! # Fitting every crossing window into its assigned physical sector -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}
variable {q d k a : ℕ}

theorem first_site (e : D.center = 0) (h : 0 ≤ D.radius) (a : 0 ≤ z.1) (b : z.2 ≤ 0)
    (p : ℕ) : Marked D ((eastArc D).first (quarter D)) (shift p z) := by
  apply first_mark h
  · rw [(direction D e z).1]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast a)
  rw [(direction D e z).2]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by exact_mod_cast b)

theorem last_site (e : D.center = 0) (h : 0 ≤ D.radius) (a : 0 ≤ z.1) (b : 0 ≤ z.2)
    (p : ℕ) : Marked D ((eastArc D).last (quarter D)) (shift p z) := by
  apply last_mark h
  · rw [(direction D e z).1]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast a)
  rw [(direction D e z).2]
  exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast b)

theorem other_site (e : D.center = 0) (h : D.Large (wide w)) (a : z.1 ≤ 0)
    (m : shift p z ∈ D.collar (thin w)) :
    Marked D ((eastArc D).outside D) (shift p z) := by
  apply other_mark h.radius_pos.le
  · rw [(direction D e z).1]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by exact_mod_cast a)
  have l := h.half (Disk.collar_mono (show thin w ≤ wide w by unfold wide; omega) m)
  intro r
  rw [r,norm_zero] at l
  linarith [h.radius_pos]

theorem rim_fit {J : Mask} (hp : 0 < q*d) (pw : q*d ≤ w) (bw : a+q*k ≤ w)
    (h : (disk (q*d) N w).Large (wide w)) (s : u.inside = (disk (q*d) N w).sites 0)
    (ang : ∀ z, J z = true → shift (q*d) z ∈ (disk (q*d) N w).collar (thin w) →
      Marked (disk (q*d) N w) A (shift (q*d) z)) :
    RimFits (u.sector (disk (q*d) N w) (wide w) A) (cells N) J q d a k := by
  intro i hi z m j
  have y := (crossing_norm hp hi m).trans
    (by exact_mod_cast Nat.mul_le_mul_left 2 pw : 2*((q*d:ℕ):ℝ) ≤ 2*w)
  rw [FitsAnchor,← shift_mul]
  exact marked_sector bw h s (ang z j (in_thin y)) y

theorem three {D : Disk} (e : D = disk (q*d) N w)
    (hp : 0 < q*d) (pw : q*d ≤ w) (bw : a+q*k ≤ w)
    (h : D.Large (wide w)) (s : u.inside = D.sites 0) :
    RimFits (u.sector D (wide w) ((eastArc D).first (quarter D))) (cells N) southeast q d a k ∧
    RimFits (u.sector D (wide w) ((eastArc D).last (quarter D))) (cells N) northeast q d a k ∧
    RimFits (u.sector D (wide w) ((eastArc D).outside D)) (cells N) westHalf q d a k := by
  subst D
  refine ⟨rim_fit hp pw bw h s ?_,rim_fit hp pw bw h s ?_,rim_fit hp pw bw h s ?_⟩
  · intro z t _
    simp only [southeast,rightHalf,Bool.and_eq_true,decide_eq_true_eq] at t
    exact first_site center h.radius_pos.le t.1.le t.2 _
  · intro z t _
    simp only [northeast,rightHalf,Bool.and_eq_true,decide_eq_true_eq] at t
    exact last_site center h.radius_pos.le t.1.le t.2.le _
  intro z t m
  simp [westHalf,rightHalf] at t
  exact other_site center h t m

end Onsiteability.Plaquette.Round
