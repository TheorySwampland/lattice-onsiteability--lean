import Onsiteability.Spatial

/-!
# Normal representatives for spatial coinvariants

Anchor first in one coordinate, then in the other. The representative
depends on the closed past in each direction and is zero if either
coordinate line through the origin is blank. No mobility of a choice of
reference letter under the group is needed.
-/

noncomputable section
namespace Onsiteability.Density
namespace Axis

variable {L A : Type} [AddCommGroup A] (D E : Axis) (o : L)

theorem past_comm (a b : ℤ) (x : Config L) :
    E.past o b (D.past o a x) = D.past o a (E.past o b x) := by
  funext z
  unfold past
  split <;> split <;> simp_all

theorem restrict_comm (a b : ℤ) :
    Commute (D.restrict (A := A) o a) (E.restrict o b) := by
  change _ * _ = _ * _
  apply end_ext
  intro f
  apply rule_ext
  intro x
  have he := D.past_comm E o a b x
  rw [end_mul, end_mul, evaluate_restrict, evaluate_restrict,
    evaluate_restrict, evaluate_restrict, he]

theorem slice_comm :
    Commute (D.slice (A := A) o 0) (E.slice o 0) :=
  ((D.restrict_comm E o _ _).sub_right (D.restrict_comm E o _ _)).sub_left
    ((D.restrict_comm E o _ _).sub_right (D.restrict_comm E o _ _))

theorem slice_idem (f : Rule L A) : D.slice o 0 (D.slice o 0 f) = D.slice o 0 f := by
  apply rule_ext
  intro x
  have he (a b : ℤ) (h : a ≤ b) : D.past o b (D.past o a x) = D.past o a x := by
    funext z
    unfold past
    split <;> split <;> first | rfl | omega
  have he' (a b : ℤ) (h : a ≤ b) : D.past o a (D.past o b x) = D.past o a x := by
    funext z
    unfold past
    split
    · rw [ite_eq_left (by omega)]
    · rfl
  simp only [evaluate_slice, zero_add, he 1 1 le_rfl, he 0 1 (by decide), he' 0 1 (by decide),
    he 0 0 le_rfl, sub_self, sub_zero]

def Anchored (f : Rule L A) : Prop := D.slice o 0 f = f

theorem pick_anchored (k : ℕ) (f : Rule L A) : D.Anchored o (D.pick o k f) := by
  rw [Anchored, pick_apply, map_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ D.slice_idem o _)

theorem Anchored.perp {D : Axis} {o : L} {f : Rule L A} (h : D.Anchored o f)
    (E : Axis) (he : D.height E.step = 0) (k : ℕ) : D.Anchored o (E.pick o k f) := by
  rw [Anchored, pick_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [commute_at (D.slice_comm E o), slice_move, map_zsmul, he, smul_zero,
    sub_zero, show D.slice o 0 f = f from h]

theorem Anchored.blank {D : Axis} {o : L} {f : Rule L A} (h : D.Anchored o f)
    (x : Config L) (hx : ∀ z, D.height z = 0 → x z = o) : evaluate x f = 0 := by
  have eq : D.past o (0+1) x = D.past o 0 x := by
    funext z
    simp only [past]
    split <;> split <;> first | rfl | omega | exact hx z (by omega)
  rw [← show D.slice o 0 f = f from h, evaluate_slice, eq, sub_self]

theorem Anchored.congr {D : Axis} {o : L} {f : Rule L A} (h : D.Anchored o f)
    {k : ℕ} (hf : D.Slab k f) {x y : Config L}
    (hx : ∀ z, -(k : ℤ) < D.height z → D.height z ≤ 0 → x z = y z) :
    evaluate x f = evaluate y f := by
  have he (a : ℤ) (ha : a ≤ 1) : evaluate (D.past o a x) f = evaluate (D.past o a y) f := by
    apply hf
    intro z hz _
    unfold past
    split
    · exact hx z hz (by omega)
    · rfl
  rw [← show D.slice o 0 f = f from h, evaluate_slice, evaluate_slice, he _ (by decide), he 0 (by decide)]

end Axis

variable {L A : Type} [AddCommGroup A]

/-- Constant, a divergence and a doubly anchored remainder. -/
theorem anchored_decomposition (o : L) (f : Rule L A) :
    ∃ u v w : Rule L A,
      f = const L (evaluate (fun _ ↦ o) f) + (dx u + dy v) + w ∧
        east.Anchored o w ∧ north.Anchored o w := by
  obtain ⟨k,hk⟩ := east.slab f
  obtain ⟨u,hu⟩ := east.pick_decompose o hk
  let g := east.pick o k f
  obtain ⟨l,hl⟩ := north.slab g
  obtain ⟨v,hv⟩ := north.pick_decompose o hl
  have hzero : evaluate (fun _ ↦ o) g = 0 := east.pick_zero o k f
  rw [hzero,map_zero,zero_add] at hv
  refine ⟨u,v,north.pick o l g,?_,(east.pick_anchored o k f).perp north rfl l,north.pick_anchored _ _ _⟩
  change f = const L _ + g + dx u at hu
  change g = north.pick o l g + dy v at hv
  calc
    f = const L (evaluate (fun _ ↦ o) f) + g + dx u := hu
    _ = const L (evaluate (fun _ ↦ o) f) + (north.pick o l g + dy v) + dx u :=
      congrArg (fun z ↦ const L (evaluate (fun _ ↦ o) f) + z + dx u) hv
    _ = _ := by abel

end Onsiteability.Density
