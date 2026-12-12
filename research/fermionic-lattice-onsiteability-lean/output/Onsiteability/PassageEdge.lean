import Onsiteability.PassageReading

/-! # The transported edge of a half cutoff is an even endpoint operator -/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}

namespace Reading
variable (x : p.Reading s f a i)
include x

theorem local_edge {t : ℝ} {u : U} {α : B → B → B → U}
    (g h k : B) (m : p.Interior t u)
    (z : LocalEven ((a.cut.ends p.D p.r p.I).sup (a.cut.net p.D p.r f.cell)) (α g h k))
    (w : p.Local 1 t t (α g h k)) :
    p.Local 13 t t (edge a.disk (p.op a i) α g h k u) := by
  obtain ⟨l,v,eq,hl,hv,_⟩ := m
  have loc : LocalEven ((a.cut.middle p.D p.r p.I).sup (a.cut.net p.D p.r f.cell)) v := by
    rw [x.cut,x.cell]
    exact hv
  have e := IntervalChoice.interior_action p.hd p.hi x.agrees x.boundary x.factors g h loc
  have b := IntervalChoice.pair_range x.agrees g h
  rw [two_mul] at b
  have c := (b.transport (a.cut.geometric f.cell p.D p.r) Cut.middle_inside loc).commute z
    ((a.cut.geometric f.cell p.D p.r).separated.on_sets (a.cut.middle_patch f.cell p.hd p.hi).2.symm)
  have r : edge a.disk (p.op a i) α g h k v = α g h k := by
    unfold edge F H op
    rw [e,c.eq,mul_inv_cancel_right]
  rw [eq,edge_product,r]
  exact (((x.F_motion g h).move (by decide) hl (by decide)).mul (w.raise (by decide))).mul
    ((x.H_motion g h).move (by decide) hl (by decide)).inv

theorem edge_left {u : U} (m : p.Interior p.a u) (g h k : B) :
    p.Local 13 p.a p.a (edge a.disk (p.op a i) i.gammaL g h k u) :=
  x.local_edge g h k m ((x.even g h k).2.1.mono (Finset.sup_mono Finset.subset_union_left))
    (x.left_gamma g h k)

theorem edge_right {v : U} (m : p.Interior p.b v) (g h k : B) :
    p.Local 13 p.b p.b (edge a.disk (p.op a i) i.gammaR g h k v) :=
  x.local_edge g h k m ((x.even g h k).2.2.mono (Finset.sup_mono Finset.subset_union_right))
    (x.right_gamma g h k)

end Reading

theorem edge_split {A : Type} [Group A] (D : B → A) (O : B → B → A)
    (γ β : B → B → B → A) (g h k : B) {u v : A}
    (e : γ g h k * β g h k = gamma D O g h k)
    (p : Commute (act (F D O g h) v) (γ g h k))
    (q : Commute (edge D O β g h k v) (act (H D g h) u)) :
    edge D O (gamma D O) g h k (u*v) = edge D O γ g h k u * edge D O β g h k v := by
  rw [edge_product,edge,← e,← mul_assoc (act (F D O _ _) v),p.eq]
  have t : edge D O β g h k v * (act (H D g h) u)⁻¹ =
      (act (H D g h) u)⁻¹ * edge D O β g h k v := q.inv_right.eq
  rw [edge] at t
  rw [edge,edge,mul_assoc (act (F D O g h) u * γ g h k),← t]
  simp only [mul_assoc]

end Onsiteability.Passage
