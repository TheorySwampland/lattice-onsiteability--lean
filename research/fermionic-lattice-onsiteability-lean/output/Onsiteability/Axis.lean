import Onsiteability.ScalarDescent
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Module.Basic

/-!
# A spatial direction and local interpolation

A rule fixed by translation along a nonzero axis is constant. We prove it by
splicing two configurations on disjoint slabs. This is valid for arbitrary
abelian coefficient groups without regularity or division.
-/

noncomputable section
namespace Onsiteability.Density

/-- A lattice step with a dual coordinate. -/
structure Axis where
  height : Point →+ ℤ
  step : Point
  unit : height step = 1

def east : Axis := ⟨⟨⟨Prod.fst,rfl⟩,fun _ _ ↦ rfl⟩,ex,rfl⟩
def north : Axis := ⟨⟨⟨Prod.snd,rfl⟩,fun _ _ ↦ rfl⟩,ey,rfl⟩

variable {L A : Type} [AddCommGroup A]

@[simp] theorem move_zero : move (L := L) (A := A) 0 = 1 := by
  apply end_ext
  intro f
  apply rule_ext
  intro x
  rw [end_id, evaluate_move, show translate 0 x = x by funext i; simp [translate]]

theorem move_sub (v w : Point) (f : Rule L A) :
    move v (move w f) = move (v+w) f := by rw [add_move, end_mul]

/-- Every integer translate differs from the original rule by a single
forward difference along that direction. -/
theorem translate_difference (v : Point) (f : Rule L A) (j : ℤ) :
    ∃ u : Rule L A, move (j • v) f - f = (move v - 1 : End (Rule L A)) u := by
  induction j using Int.induction_on with
  | zero => exact ⟨0, by rw [zero_smul, move_zero, end_id, sub_self, map_zero]⟩
  | succ i ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u + move ((i : ℤ) • v) f, ?_⟩
    rw [map_add, ← hu, end_sub, end_id, add_smul, one_smul, add_comm _ v, add_move, end_mul]
    abel
  | pred i ih =>
    obtain ⟨u,hu⟩ := ih
    let j := -(i : ℤ)-1
    refine ⟨u - move (j • v) f, ?_⟩
    have he : v + j • v = (-(i : ℤ)) • v := by
      have h1 : 1+j = -(i : ℤ) := by unfold j; omega
      calc
        _ = (1+j) • v := by rw [add_smul,one_smul]
        _ = _ := by rw [h1]
    rw [map_sub, ← hu, end_sub, end_id, move_sub v, he]
    unfold j
    abel

namespace Axis
variable (D : Axis) (o : L)

@[simp] theorem height_shift (z : ℤ) (p : Point) :
    D.height (z • D.step + p) = z + D.height p := by
  rw [map_add, map_zsmul, D.unit, zsmul_eq_mul, Int.cast_id, mul_one]

/-- The rule only reads the open slab from -k to k in the given direction. -/
def Slab (k : ℕ) (f : Rule L A) : Prop :=
  ∀ x y : Config L,
    (∀ i, -(k : ℤ) < D.height i → D.height i < k → x i = y i) → evaluate x f = evaluate y f

theorem slab (f : Rule L A) : ∃ k, D.Slab k f := by
  obtain ⟨s,hs⟩ := f.property
  let d := fun i ↦ (D.height i).natAbs
  refine ⟨s.sup d + 1,fun x y h ↦ hs _ _ (fun i hi ↦ ?_)⟩
  have hm := Finset.le_sup (f := d) hi
  change (D.height i).natAbs ≤ s.sup d at hm
  exact h i (by omega) (by omega)

theorem Slab.mono {D : Axis} {i j : ℕ} {f : Rule L A} (h : D.Slab i f) (hle : i ≤ j) :
    D.Slab j f :=
  fun x y he ↦ h x y (fun p h₁ h₂ ↦ he p (by omega) (by omega))

/-- Replace the closed future by one reference letter. -/
def past (n : ℤ) (x : Config L) : Config L := fun p ↦ if D.height p < n then x p else o

/-- Restrict a local rule to such configurations. -/
def restrict (n : ℤ) : End (Rule L A) where
  toFun f := ⟨fun x ↦ evaluate (D.past o n x) f, by
    obtain ⟨s,hs⟩ := f.property
    refine ⟨s,fun x y h ↦ hs (D.past o n x) (D.past o n y) (fun i hi ↦ ?_)⟩
    simp only [past, h i hi]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evaluate_restrict (n : ℤ) (x : Config L) (f : Rule L A) :
    evaluate x (D.restrict o n f) = evaluate (D.past o n x) f := rfl

theorem restrict_translate (n : ℤ) (p : Point) (f : Rule L A) :
    D.restrict o n (move p f) = move p (D.restrict o (n - D.height p) f) := by
  apply rule_ext
  intro x
  have he : translate p (D.past o n x) = D.past o (n-D.height p) (translate p x) := by
    funext z
    simp only [translate, past, map_add]
    split <;> split <;> first | rfl | omega
  rw [evaluate_restrict, evaluate_move, evaluate_move, evaluate_restrict, he]

/-- Disjoint slabs compare an arbitrary field with a constant field. -/
theorem invariant_constant (f : Rule L A) (h : move D.step f = f) :
    f = const L (evaluate (fun _ ↦ o) f) := by
  obtain ⟨k,hk⟩ := D.slab f
  have hm (n : ℕ) : move (n • D.step) f = f := by
    induction n with
    | zero => rw [zero_nsmul, move_zero, end_id]
    | succ n ih => rw [succ_nsmul,add_move,end_mul,h,ih]
  apply rule_ext
  intro x
  let y := D.past o k x
  have he : evaluate x f = evaluate y f :=
    hk _ _ (fun i _ hi ↦ by simp [y,past,hi])
  have hshift : (2*k) • D.step = (((2*k : ℕ) : ℤ) • D.step) := by rw [natCast_zsmul]
  have ht : evaluate y f = evaluate (translate (((2*k : ℕ) : ℤ) • D.step) y) f := by
    rw [← hshift, ← evaluate_move, hm]
  rw [he, ht, evaluate_const]
  apply hk
  intro i hi _
  simp only [y, translate, past, height_shift]
  rw [ite_eq_right (by omega)]

end Axis
end Onsiteability.Density
