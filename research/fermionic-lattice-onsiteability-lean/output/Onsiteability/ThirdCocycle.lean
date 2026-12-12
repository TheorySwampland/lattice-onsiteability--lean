import Onsiteability.DegreeTransport

/-!
# The actual third obstruction is a binary three-cocycle

No endpoint parity is assumed. The two discrepancies in the full
pentagon have degree zero by the support theorem for equation (60).
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {D : Disk} {I : Arc} {r : ℕ}
  {i : IntervalChoice B} {a : Restriction B}

theorem total_delta_even (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) (g h k l : B) :
    EndDegree (a.cut.endpoint D r F.cell I.start)
      (delta a.disk (i.interval a D r I) (i.interval a D r I) g h k l) 1 := by
  have p := delta_left hd hI ha hb hf g h k l
  have q := delta_right hd hI ha hb hf g h k l
  have e := (EndDegree.even p).mul
    (EndDegree.separate (a.cut.separate_endpoints F.cell hI) q.1)
  rw [mul_inv_cancel_left,one_mul] at e
  exact e

theorem degree_closed (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) {b : B → B → B → Bit}
    (v : ∀ g h k, EndDegree (a.cut.capRegion D r F.cell I.start)
      (gamma a.disk (i.interval a D r I) g h k) (b g h k)) (g h k l : B) :
    d3 b g h k l = 1 := by
  have w := gamma_factors he hd hI ha hb hf
  have geo := a.cut.geometric F.cell D r
  have u := (ha.2 g).1.both
  have x := (v g h k).inclusion hd hI (w g h k)
  have y := (v g (h*k) l).wider hd hI (w g (h*k) l)
    (u.act (hf.interval_range h k) geo) (by omega)
  have z := (v h k l).wider hd hI (w h k l) u (by omega)
  have p := (v (g*h) k l).wider hd hI (w (g*h) k l) (hf.interval_range g h) (by omega)
  have q := (v g h (k*l)).wider hd hI (w g h (k*l))
    ((pair_range ha g h).act (hf.interval_range k l) geo) (by omega)
  have d := total_delta_even hd hI ha hb hf g h k l
  have bot := (p.mul d).mul q
  rw [mul_one] at bot
  have t := (x.mul y).mul z
  have eq := nonabelian_identity a.disk (i.interval a D r I) g h k l
  unfold numerator denominator at eq
  rw [eq] at t
  exact mul_inv_eq_one.mpr (t.unique bot)

theorem third_cocycle (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) :
    ∃! b : B → B → B → Bit,
      (∀ g h k, EndDegree (a.cut.capRegion D r F.cell I.start)
        (gamma a.disk (i.interval a D r I) g h k) (b g h k)) ∧
      ∀ g h k l, d3 b g h k l = 1 := by
  have p (g h k : B) := Cut.cap_degree hI (gamma_factors he hd hI ha hb hf g h k)
  choose b v using fun g h k ↦ (p g h k).exists
  refine ⟨b,⟨v,degree_closed he hd hI ha hb hf v⟩,fun b' w ↦ ?_⟩
  funext g h k
  exact (w.1 g h k).unique (v g h k)

end Onsiteability.IntervalChoice
