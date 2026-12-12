import Onsiteability.PassageCollar

/-!
# Parity of a transported edge before the even test

The interior part acts in the same way on both sides of the edge.
At the endpoint the two remaining multipliers are even, while the
middle factor can be odd.
-/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

theorem local_commute {R S : Region} {u v : U}
    (e : LocalEven R u) (h : v.val ∈ localAlg S) (s : Separate R S) : Commute u v :=
  Subtype.ext (commute_external s e.1 e.2 h).eq

namespace Input
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}
  (x : p.Input s f a i)

include x in
theorem edge_parity {t : ℝ} {u w : U} (g h k : B) (m : p.Interior t u)
    (z : w.val ∈ localAlg ((a.cut.ends p.D p.r p.I).sup (a.cut.net p.D p.r f.cell)))
    (hw : w.val ∈ localAlg (p.region 30 t t)) :
    let v := edge a.disk (p.op a i) (fun _ _ _ ↦ w) g h k u
    v.val ∈ localAlg (p.region 30 t t) ∧
      ∀ b : Bit, EndDegree (p.region 30 t t) w b → EndDegree (p.region 30 t t) v b := by
  obtain ⟨l,v,eq,hl,hv,_⟩ := m
  have loc : LocalEven ((a.cut.middle p.D p.r p.I).sup (a.cut.net p.D p.r f.cell)) v := by
    rw [x.cut,x.cell]
    exact hv
  have e := IntervalChoice.interior_action p.hd p.hi x.agrees x.boundary x.factors g h loc
  have b := IntervalChoice.pair_range x.agrees g h
  rw [two_mul] at b
  have c := local_commute (b.transport (a.cut.geometric f.cell p.D p.r) Cut.middle_inside loc) z
    ((a.cut.geometric f.cell p.D p.r).separated.on_sets (a.cut.middle_patch f.cell p.hd p.hi).2.symm)
  have r : edge a.disk (p.op a i) (fun _ _ _ ↦ w) g h k v = w := by
    unfold edge F H op
    rw [e,c.eq,mul_inv_cancel_right]
  have L : p.Local 30 t t (act (F a.disk (p.op a i) g h) l) :=
    (((x.interval g h).mul (x.disk (g*h))).move (by decide) hl (by decide)).raise (by decide)
  have R : p.Local 30 t t (act (H a.disk g h) l)⁻¹ :=
    (((x.disk g).mul (x.disk h)).move (by decide) hl (by decide)).inv.raise (by decide)
  dsimp only
  rw [eq,edge_product,r]
  refine ⟨mul_mem (mul_mem (show LocalEven _ _ from L).1 hw)
    (show LocalEven _ _ from R).1,fun d m ↦ ?_⟩
  have y := ((EndDegree.even L).mul m).mul (EndDegree.even R)
  rw [one_mul,mul_one] at y
  exact y

end Input
end Onsiteability.Passage
