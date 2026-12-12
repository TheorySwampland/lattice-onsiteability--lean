import Onsiteability.CompositeQuotient

/-! # The opposite-end commutations on the six faces -/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r j k : ℕ}
  {i : IntervalChoice B} {a : Restriction B} {c : Cell} {u v w : U}

omit [Group B] in
theorem Factors.last_commute (hf : i.Factors a D r I c) (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (a.cut.net D r c) a.cut.inside j u)
    (q : Bidirectional (a.cut.net D r c) a.cut.inside k v)
    (m : j+k ≤ 11*(r*r)) (x y : B) (hw : LocalEven (a.cut.endRegion D r c I.start) w) :
    Commute (act u (value (i.last x y))) (act v w) := by
  have geo := a.cut.geometric c D r
  have h := p.transport geo Finset.inter_subset_left (hf.2.2 x y).2.2.1.local_value
  have t := q.transport geo Finset.inter_subset_left hw
  exact h.commute t (geo.separated.on_sets
    (a.cut.far_last c hd hI hf.1 (by omega : k+j ≤ 11*(r*r))).symm)

omit [Group B] in
theorem Factors.first_commute (hf : i.Factors a D r I c) (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (a.cut.net D r c) a.cut.inside j u)
    (q : Bidirectional (a.cut.net D r c) a.cut.inside k v)
    (m : j+k ≤ 11*(r*r)) {b : U} (hb : LocalEven (a.cut.endRegion D r c (I.start+I.length)) b)
    (hw : LocalEven ((a.cut.firstSites D r I i.split).sup (a.cut.net D r c)) w) :
    Commute (act u b) (act v w) := by
  have geo := a.cut.geometric c D r
  have h := p.transport geo Finset.inter_subset_left hb
  have t := q.transport geo Finset.inter_subset_left hw
  exact h.commute t (geo.separated.on_sets
    (a.cut.far_first c hd hI hf.2.1 (by omega : k+j ≤ 11*(r*r))).symm)

theorem triple_range (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell) (x y z : B) :
    Bidirectional (a.cut.net D r F.cell) a.cut.inside (6*(r*r))
      (Pentagon.right a.disk (i.interval a D r I) x y z) := by
  have geo := a.cut.geometric F.cell D r
  have b := (ha.2 x).1.both.act (hf.interval_range y z) geo
  exact (b.mul (hf.interval_range x (y*z)) geo).widen (by omega)

theorem base_equations {f : B → B → B → B → Phase} (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell)
    (hv : ∀ g h k l, i.four a D r I g h k l = phase (f g h k l)) :
    Pentagon.Base phase f a.disk (i.interval a D r I) i.leftPart i.gammaL := by
  refine Pentagon.base_of_nu (R := fun x y ↦ value (i.last x y)) hv
    (fun x y ↦ (hf.2.2 x y).2.2.2) (fun x y z l ↦ ?_)
  have e := Bidirectional.identity (A := a.cut.inside) (a.cut.geometric F.cell D r)
  have w := hf.last_commute hd hI (pair_range ha x y) e (by omega) z l (hg x y (z*l)).2.1
  rw [one_act] at w
  exact w

end Onsiteability.IntervalChoice
