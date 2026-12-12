import Onsiteability.PassageSupport

/-! # Separation of endpoint regions and intersection at the middle cut -/

noncomputable section
namespace Onsiteability.Passage
variable {p : Passage} {i j k : ℕ} {x y a b : ℝ} {u v : U}

theorem separate (p : Passage) (hi : i ≤ 100) (hj : j ≤ 100)
    (e : y+200*p.w ≤ a) (f : b+200*p.w ≤ x+p.D.circumference) :
    Disjoint (p.sites i x y) (p.sites j a b) := by
  have h : 100 ≤ 1000 := by decide
  let s := p.d.circle p.c (p.large.lower (p.radius_le h))
  refine (s.slice_disjoint ?_ ?_).mono (p.to_slice h hi x y) (p.to_slice h hj a b)
  all_goals
    have m := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 100 by exact_mod_cast hi) p.pos.le
    have n := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ 100 by exact_mod_cast hj) p.pos.le
    have w : s.period = p.D.circumference := rfl
    linarith

theorem ends (p : Passage) (hi : i ≤ 100) (hj : j ≤ 100) :
    Disjoint (p.region i p.a p.a) (p.region j p.b p.b) := by
  obtain ⟨l,r,f⟩ := p.room
  exact Prod.disjoint_iff.mpr (p.geo.separated.on_sets
    (p.separate hi hj (by linarith [p.pos]) (by linarith [p.pos])))

theorem Local.comm (h : p.Local i x y u) (t : p.Local j a b v)
    (hi : i ≤ 100) (hj : j ≤ 100) (e : y+200*p.w ≤ a)
    (f : b+200*p.w ≤ x+p.D.circumference) : Commute u v :=
  LocalEven.commute h t (p.geo.separated.on_sets (p.separate hi hj e f))

theorem Local.before (h : p.Local i p.a p.a u) (t : p.Local j p.mid p.b v)
    (hi : i ≤ 100) (hj : j ≤ 100) : Commute u v :=
  h.comm t hi hj (by linarith [p.room.1,p.pos]) (by linarith [p.room.2.2,p.pos])

theorem Local.after (h : p.Local i p.b p.b u) (t : p.Local j p.a p.mid v)
    (hi : i ≤ 100) (hj : j ≤ 100) : Commute u v :=
  (t.comm h hj hi (by linarith [p.room.2.1,p.pos]) (by linarith [p.room.2.2,p.pos])).symm

theorem Local.opposite (h : p.Local i p.b p.b u) (t : p.Local j p.a p.a v)
    (hi : i ≤ 100) (hj : j ≤ 100) : Commute u v :=
  LocalEven.commute h t (Prod.disjoint_iff.mp (p.ends hj hi).symm)

theorem Local.first (h : p.Local i p.a p.a u) : p.Local i p.a p.mid u :=
  h.grow le_rfl le_rfl (by linarith [p.room.1,p.pos])

theorem Local.last (h : p.Local i p.b p.b u) : p.Local i p.mid p.b u :=
  h.grow le_rfl (by linarith [p.room.2.1,p.pos]) le_rfl

theorem Local.both (h : p.Local i p.a p.mid u) (t : p.Local j p.mid p.b u) (hi : i ≤ 100)
    (hj : j ≤ 100) : p.Local 100 p.mid p.mid u := by
  have h' : LocalEven ((p.sites 100 p.a p.mid).sup p.n) u := h.raise hi
  have t' : LocalEven ((p.sites 100 p.mid p.b).sup p.n) u := t.raise hj
  apply (LocalEven.inter_sites p.geo.separated h' t').mono
  apply Finset.sup_mono
  have w : 100 ≤ 1000 := by decide
  rw [← p.as_slice w,← p.as_slice w,← p.as_slice w]
  apply CircleNet.overlapping
  · linarith [p.pos,p.room.1]
  · push_cast; linarith [p.pos]
  · change _ ≤ _ + p.D.circumference
    push_cast; linarith [p.pos,p.room.2.2]

theorem Local.all_first (h : p.Local i p.a p.mid u) : p.Local i p.a p.b u :=
  h.grow le_rfl le_rfl (by linarith [p.room.2.1,p.pos])

theorem Local.all_last (h : p.Local i p.mid p.b u) : p.Local i p.a p.b u :=
  h.grow le_rfl (by linarith [p.room.1,p.pos]) le_rfl

end Onsiteability.Passage
