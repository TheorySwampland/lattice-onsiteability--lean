import Onsiteability.FactorDifference

/-!
# Exact independence of the middle cut in (60) and (57)

The left factors need not coincide. Equality of the entire cochain and
locality of both factorizations suffice. The endpoint phases in (57)
are held fixed.
-/

noncomputable section
namespace Onsiteability

theorem nu_eq_of_delta {A B : Type} [Group A] [Group B]
    {d : B → A} {o l l' : B → B → A} (γ : B → B → B → A)
    (e : delta d o l = delta d o l') : nu d o l γ = nu d o l' γ := by
  funext g h k m
  rw [nu,nu,denominator,denominator,e]

namespace IntervalChoice
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i j : IntervalChoice B} {a : Restriction B} {c : Cell}

omit [Group B] in
theorem Factors.local_halves (hf : i.Factors a D r I c) (hd : D.Large r) (k l : B) :
    LocalEven ((a.cut.leftArena c hd I).sup (a.cut.net D r c)) (i.leftPart k l) ∧
    LocalEven ((a.cut.rightArena c hd I).sup (a.cut.net D r c)) (value (i.last k l)) := by
  obtain ⟨_,p,q,_⟩ := hf.2.2 k l
  exact ⟨p.local_value.mono (Finset.sup_mono (a.cut.left_sub c hd I hf.2.1)),
    q.local_value.mono (Finset.sup_mono (a.cut.right_sub c hd I hf.1))⟩

theorem delta_refactor (hd : D.Large r) (ht : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell)
    {u v : B → B → U}
    (hp : ∀ k l, LocalEven ((a.cut.leftArena F.cell hd I).sup (a.cut.net D r F.cell)) (u k l))
    (hq : ∀ k l, LocalEven ((a.cut.rightArena F.cell hd I).sup (a.cut.net D r F.cell)) (v k l))
    (hv : ∀ k l, i.interval a D r I k l = u k l * v k l) :
    i.deltaL a D r I = delta a.disk (i.interval a D r I) u := by
  funext g h k l
  obtain ⟨p,q⟩ := hf.local_halves hd k l
  have e' := (hf.2.2 k l).2.2.2.symm.trans (hv k l)
  have t := factor_difference p q (hp k l) (hq k l) e' (a.cut.arena_inter F.cell hd I ht)
  exact difference_invariant (interior_action hd ht ha hb hf g h t)

theorem delta_split (hd : D.Large r) (ht : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors a D r I F.cell)
    (he : i.interval a D r I = j.interval a D r I) :
    i.deltaL a D r I = j.deltaL a D r I := by
  unfold deltaL
  rw [← he]
  exact delta_refactor hd ht ha hb hf (fun k l ↦ (hj.local_halves hd k l).1)
    (v := fun k l ↦ value (j.last k l)) (fun k l ↦ (hj.local_halves hd k l).2)
    (fun k l ↦ by rw [he]; exact (hj.2.2 k l).2.2.2)

theorem four_split (hd : D.Large r) (ht : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors a D r I F.cell)
    (he : i.interval a D r I = j.interval a D r I) (hg : i.gammaL = j.gammaL) :
    i.four a D r I = j.four a D r I := by
  have z := delta_split hd ht ha hb hf hj he
  unfold deltaL at z
  rw [he] at z
  unfold four
  rw [he,hg]
  exact nu_eq_of_delta _ z

end IntervalChoice
end Onsiteability
