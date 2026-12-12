import Onsiteability.HalfCommute

/-!
# The actual four-phase is a cocycle

The hypotheses are disk agreement, valid boundary representatives,
the chosen actual interval factorization and even endpoint associators.
The endpoints need not already satisfy the support or coboundary tests.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem four_closed {f : B → B → B → B → Phase}
    (hd : D.Large r) (hI : D.Long r I) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell)
    (hv : ∀ g h k l, i.four a D r I g h k l = phase (f g h k l)) (g h k l m : B) :
    d4 f g h k l m = 1 := by
  have geo := a.cut.geometric F.cell D r
  have one := Bidirectional.identity (A := a.cut.inside) geo
  have base := base_equations hd hI ha hf hg hv
  obtain ⟨f₀,c₀⟩ := at_joint hd hI ha hb hf g h (quotient_located hd hI ha hf hg k l m)
  have d := (ha.2 g).1.both
  have p := pair_range ha g h
  have lft (x y z : B) : LocalEven
      ((a.cut.firstSites D r I i.split).sup (a.cut.net D r F.cell)) (i.gammaL x y z) :=
    (hg x y z).2.1.mono (Finset.sup_mono (a.cut.cap_first F.cell hd I hf.1))
  refine base.closed_at (R := fun x y ↦ value (i.last x y)) (β := i.gammaR)
    phase_central phase_injective (fun x y ↦ (hf.2.2 x y).2.2.2)
    (fun x y z ↦ (hg x y z).1.symm) g h k l m f₀ (c₀ _ (hg g h (k*(l*m))).2.1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hf.last_commute hd hI p (d.act (hf.interval_range h (k*l)) geo)
      (by omega) k l (hg g (h*(k*l)) m).2.1
  · exact hf.last_commute hd hI p d (by omega) k l (hg h (k*l) m).2.1
  · exact hf.last_commute hd hI (interval_disk_range ha hf g h) (hf.interval_range g h)
      (by omega) k l (hg (g*h) (k*l) m).2.1
  · exact hf.first_commute hd hI d (d.act (triple_range ha hf h k l) geo)
      (by omega) (hg h k l).2.2 (lft g (h*(k*l)) m)
  · have b := hf.first_commute hd hI one (triple_range ha hf g h k) (by omega)
      (hg g h k).2.2 (lft (g*(h*k)) l m)
    rw [one_act] at b
    exact b
  · have w := (triple_range ha hf g h k).mul (ha.2 (g*(h*k))).1.both geo
    have b := hf.first_commute hd hI one w (by omega) (hg g h k).2.2
      (hf.2.2 l m).2.1.local_value
    rw [one_act,← act_act] at b
    exact b

theorem four_cocycle (hd : D.Large r) (hI : D.Long r I) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) :
    ∃! f : B → B → B → B → Phase, (∀ g h k l, i.four a D r I g h k l = phase (f g h k l)) ∧
      ∀ g h k l m, d4 f g h k l m = 1 := by
  obtain ⟨f,hf',uniq⟩ := four_unique hd hI ha hb hf hg
  exact ⟨f,⟨hf',four_closed hd hI ha hb hf hg hf'⟩,fun y hy ↦ uniq y hy.1⟩

end Onsiteability.IntervalChoice
