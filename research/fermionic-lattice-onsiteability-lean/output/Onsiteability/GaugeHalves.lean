import Onsiteability.GaugeCommute

/-! # Match the formal left correction with the actual half chosen on the new disk -/

noncomputable section
namespace Onsiteability.IntervalChoice
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {a b : Restriction B} {i j : IntervalChoice B} {P Q : B → B → U}

theorem corrected_delta (hd : D.Large r) (hI : D.Long r I)
    (ha' : b.Agrees D r F s) (hb' : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (hf : i.Factors a D r I F.cell) (hf' : j.Factors b D r I F.cell)
    (p : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd I.start) (P g h))
    (q : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h))
    (eq : j.interval b D r I = adjusted (i.interval a D r I) (fun x y ↦ P x y * Q x y)) :
    j.deltaL b D r I = delta b.disk (j.interval b D r I) (adjusted i.leftPart P) := by
  apply delta_refactor hd hI ha' hb' hf' (v := fun g h ↦ Q g h * value (i.last g h))
  · intro g h
    rw [ec]
    exact ((p g h).mono (Finset.sup_mono (a.cut.short_first F.cell hd hI))).mul
      (hf.local_halves hd g h).1
  · intro g h
    rw [ec]
    exact ((q g h).mono (Finset.sup_mono (a.cut.short_last F.cell hd hI))).mul
      (hf.local_halves hd g h).2
  · intro g h
    rw [eq]
    exact hf.corrected_product hd hI g h (q g h)

theorem corrected_ratio (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (P : B → B → U)
    (q : ∀ g h, LocalEven (a.cut.shortRegion F.cell hd (I.start+I.length)) (Q g h))
    {Γ : B → B → B → U}
    (m : ∀ g h k, LocalEven (a.cut.endRegion D r F.cell I.start) (Γ g h k))
    (g h k l : B) :
    let O' := adjusted (i.interval a D r I) (fun x y ↦ P x y * Q x y)
    ratio a.disk O' (adjusted i.leftPart P) Γ g h k l =
      nu a.disk O' (adjusted i.leftPart P) Γ g h k l := by
  let v := fun x y ↦ Q x y * value (i.last x y)
  refine ratio_nu _ _ _ _ v g h k l (hf.corrected_product hd hI k l (q k l)) ?_
  have geo := a.cut.geometric F.cell D r
  have z := Bidirectional.identity (A := a.cut.inside) geo
  have u := pair_range ha g h
  have ml := z.end_transport hd (Nat.zero_le _) (m g h (k*l))
  have hl := hf.last_commute hd hI u z (by omega) k l (m g h (k*l))
  rw [one_act] at ml hl
  have hr := (u.short_transport hd (by omega) (q k l)).commute ml
    (Prod.disjoint_iff.mp (a.cut.separate_endpoints F.cell hI).symm)
  unfold v
  rw [act_mul]
  exact hr.mul_left hl

theorem original_ratio (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hf : i.Factors a D r I F.cell)
    (hg : i.EvenAssociators a D r I F.cell) (g h k l : B) :
    ratio a.disk (i.interval a D r I) i.leftPart i.gammaL g h k l = i.four a D r I g h k l := by
  have z := Bidirectional.identity (A := a.cut.inside) (a.cut.geometric F.cell D r)
  have v := hf.last_commute hd hI (pair_range ha g h) z (by omega) k l (hg g h (k*l)).2.1
  rw [one_act] at v
  exact ratio_nu _ _ _ _ (fun x y ↦ value (i.last x y)) g h k l (hf.2.2 k l).2.2.2 v

end Onsiteability.IntervalChoice
