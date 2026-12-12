import Onsiteability.Axis

/-!
# Anchoring a local function along one axis

Slice by the largest coordinate at which one starts reading a configuration
in place of the reference letter. Move every slice to coordinate zero and
sum. The difference is a forward difference plus the value at the reference.
The finite sum kills a forward difference when the support lies in its slab.
-/

noncomputable section
namespace Onsiteability.Density.Axis

open Finset
variable {L A : Type} [AddCommGroup A] (D : Axis) (o : L)

/-- Increment when reading one more column. -/
def slice (a : ℤ) : End (Rule L A) := D.restrict o (a+1) - D.restrict o a

theorem evaluate_slice (a : ℤ) (x : Config L) (f : Rule L A) :
    evaluate x (D.slice o a f) =
    evaluate (D.past o (a+1) x) f - evaluate (D.past o a x) f := by
  rw [slice, end_sub, map_sub, evaluate_restrict, evaluate_restrict]

theorem slice_move (a : ℤ) (p : Point) (f : Rule L A) :
    D.slice o a (move p f) = move p (D.slice o (a-D.height p) f) := by
  rw [slice, end_sub, restrict_translate, restrict_translate, slice, end_sub, map_sub,
    show a+1-D.height p = a-D.height p+1 by omega]

theorem slice_at_origin (a : ℤ) (f : Rule L A) :
    D.slice o 0 (move (a • D.step) f) = move (a • D.step) (D.slice o (-a) f) := by
  rw [slice_move, map_zsmul, D.unit, zsmul_eq_mul, Int.cast_id, mul_one, zero_sub]

/-- Sum over positions with displacements -k through k-1. -/
def pick (k : ℕ) : End (Rule L A) where
  toFun f := ∑ i ∈ range (2*k), D.slice o 0 (move (((i : ℤ)-k) • D.step) f)
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add, sum_add_distrib]

theorem pick_apply (k : ℕ) (f : Rule L A) :
    D.pick o k f = ∑ i ∈ range (2*k), D.slice o 0 (move (((i : ℤ)-k) • D.step) f) := rfl

/-- The increment at any unobserved column is zero. -/
theorem slice_far {k : ℕ} {f : Rule L A} (h : D.Slab k f) (a : ℤ)
    (ha : a ≤ -(k : ℤ) ∨ k ≤ a) : D.slice o a f = 0 := by
  apply rule_ext
  intro x
  rw [evaluate_slice, map_zero, sub_eq_zero]
  apply h
  intro i hi hj
  unfold past
  split <;> split <;> first | rfl | omega

theorem pick_difference {k : ℕ} {f : Rule L A} (h : D.Slab k f) :
    D.pick o k ((move D.step - 1 : End (Rule L A)) f) = 0 := by
  let V := fun i : ℕ ↦ D.slice o 0 (move (((i : ℤ)-k) • D.step) f)
  have he (i : ℕ) :
      D.slice o 0 (move (((i : ℤ)-k) • D.step) ((move D.step - 1 : End (Rule L A)) f)) =
        V (i+1) - V i := by
    unfold V
    rw [end_sub, end_id, map_sub, map_sub, move_sub, show (↑(i+1) : ℤ)-k = i-k+1 by omega,
      add_smul, one_smul]
  rw [pick_apply, sum_congr rfl (fun i _ ↦ he i), sum_range_sub]
  unfold V
  rw [slice_at_origin, slice_at_origin, D.slice_far o h _ (by omega),
    D.slice_far o h _ (by omega), map_zero, map_zero, sub_self]

theorem pick_move (k : ℕ) {p : Point} (hp : D.height p = 0) (f : Rule L A) :
    D.pick o k (move p f) = move p (D.pick o k f) := by
  rw [pick_apply, pick_apply, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [commute_at (move_comm _ p), slice_move, hp, sub_zero]

theorem pick_zero (k : ℕ) (f : Rule L A) : evaluate (fun _ ↦ o) (D.pick o k f) = 0 := by
  have he (a : ℤ) : D.past o a (fun _ ↦ o) = fun _ ↦ o := by funext i; simp [past]
  rw [pick_apply, map_sum]
  exact sum_eq_zero fun _ _ ↦ by rw [evaluate_slice, he, he, sub_self]

theorem slice_sum {k : ℕ} {f : Rule L A} (h : D.Slab k f) :
    (∑ i ∈ range (2*k), D.slice o (-((i : ℤ)-k)) f) =
      f - const L (evaluate (fun _ ↦ o) f) := by
  let V := fun i : ℕ ↦ D.restrict o (-((i : ℤ)-k)+1) f
  have he (i : ℕ) : D.slice o (-((i : ℤ)-k)) f = V i - V (i+1) := by
    unfold V
    rw [slice, end_sub, show -(↑(i+1 : ℕ)-(k:ℤ))+1 = -((i:ℤ)-k) by omega]
  have h0 : V 0 = f := by
    apply rule_ext
    intro x
    unfold V
    rw [evaluate_restrict]
    exact h _ _ (fun i _ hi ↦ by unfold past; rw [ite_eq_left (by omega)])
  have hk : V (2*k) = const L (evaluate (fun _ ↦ o) f) := by
    apply rule_ext
    intro x
    unfold V
    rw [evaluate_restrict, evaluate_const]
    exact h _ _ (fun i hi _ ↦ by unfold past; rw [ite_eq_right (by omega)])
  rw [sum_congr rfl (fun i _ ↦ he i), sum_range_sub' V, h0, hk]

/-- Explicit decomposition modulo a directional forward difference. -/
theorem pick_decompose {k : ℕ} {f : Rule L A} (h : D.Slab k f) :
    ∃ u : Rule L A, f = const L (evaluate (fun _ ↦ o) f) + D.pick o k f +
      (move D.step - 1 : End (Rule L A)) u := by
  let g := fun i : ℕ ↦ D.slice o (-((i : ℤ)-k)) f
  choose u hu using fun i : ℕ ↦ translate_difference D.step (g i) ((i : ℤ)-k)
  have hp : D.pick o k f - (∑ i ∈ range (2*k), g i) =
      (move D.step - 1 : End (Rule L A)) (∑ i ∈ range (2*k), u i) := by
    rw [pick_apply, ← sum_sub_distrib, map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [slice_at_origin]; exact hu i
  refine ⟨-(∑ i ∈ range (2*k), u i), ?_⟩
  rw [map_neg, ← hp, show (∑ i ∈ range (2*k), g i) = _ from D.slice_sum o h]
  abel

end Onsiteability.Density.Axis
