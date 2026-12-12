import Onsiteability.ScalarDescent
import Onsiteability.Grid
import Mathlib.Algebra.BigOperators.Fin

/-!
# Evaluation of a blocked density on the finite grid

Both indices start at zero. The unit cell and the physical torus retain their
centered representatives. The identity below relates the abstract square sum
directly to the gates scheduled at the lifted anchors.
-/

namespace Onsiteability.Density
open Finset
variable {L A : Type} [AddCommGroup A]

theorem sweep_evaluate (p : Point) (N n : ℕ) (x : Config L) (f : Rule L A) :
    evaluate x (sweep (move p ^ N) n f) =
      ∑ i : Fin n, evaluate (translate ((N*i.val) • p) x) f := by
  let F : ℕ → A := fun i ↦ evaluate (translate ((N*i) • p) x) f
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range F n).symm
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have he : sweep (move p ^ N : End (Rule L A)) (n+1) =
        sweep (move p ^ N) n + (move p ^ N)^n := sum_range_succ _ _
    rw [he, end_add, map_add, ih, sum_range_succ, ← pow_mul, move_pow, evaluate_move]

theorem blocked_grid (N n : ℕ) (x : Config L) (f : Rule L A) :
    blocked N n x f = ∑ i : Grid n, evaluate (translate (shift N (gridPoint i)) x) f := by
  rw [blocked, square, end_mul, sweep_evaluate, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [sweep_evaluate]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (N*i.val) • ex + (N*j.val) • ey = shift N (gridPoint (i,j)) := by
    ext <;> simp [gridPoint,shift,ex,ey]
  rw [← hv]
  have ht (p q : Point) : translate q (translate p x) = translate (p+q) x := by
    funext z
    simp [translate, add_assoc]
  rw [ht]

/-- One finite square works for all evaluations of the same local primitive. -/
theorem bounded_support (f : Rule L A) :
    ∃ k, ∀ x y : Config L, (∀ i ∈ box k, x i = y i) → evaluate x f = evaluate y f := by
  obtain ⟨S,hS⟩ := f.property
  obtain ⟨k,hk⟩ := within_box S
  exact ⟨k,fun x y h ↦ hS x y (fun i hi ↦ h i (hk hi))⟩

end Onsiteability.Density
