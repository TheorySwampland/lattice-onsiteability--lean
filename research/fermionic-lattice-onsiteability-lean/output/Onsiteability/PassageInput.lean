import Onsiteability.PassageInterior

/-!
# Disk and interval inputs before testing the third layer

There is no parity condition on either endpoint factor of the
associator. The internal split of the interval need not be the midpoint.
-/

noncomputable section
namespace Onsiteability.Passage
open Pentagon

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}

structure Input (p : Passage) (s : Section e) (f : Family G) (a : Restriction B)
    (i : IntervalChoice B) : Prop where
  cut : a.cut = p.d
  cell : f.cell = p.c
  agrees : a.Agrees p.D p.r f s
  boundary : a.BoundaryValid p.D p.r f s
  factors : i.Factors a p.D p.r p.I f.cell

theorem Reading.input (x : p.Reading s f a i) : p.Input s f a i :=
  ⟨x.cut,x.cell,x.agrees,x.boundary,x.factors⟩

theorem cap_le (p : Passage) (x : ℝ) :
    p.d.capRegion p.D p.r p.c x ≤ p.region 31 x x := by
  apply le_trans _ (Finset.sup_mono (p.sites_mono (by decide : 1 ≤ 31) le_rfl le_rfl))
  apply Finset.sup_mono
  rw [sites,sub_self,radius,one_mul,Cut.expanded,Cut.capSites,Disk.thick,zero_add]
  exact Finset.Subset.refl _

namespace Input
variable (x : p.Input s f a i)
include x

theorem disk (g : B) : p.Motion 1 (a.disk g) := by
  have t := (x.agrees.2 g).1.both
  rw [x.cut,x.cell] at t
  rw [Motion,one_mul]
  exact t

theorem interval (g h : B) : p.Motion 2 (p.op a i g h) := by
  have t := x.factors.interval_range g h
  rw [x.cut,x.cell] at t
  exact t

theorem on_arc (g h : B) : p.Local 1 p.a p.b (p.op a i g h) := by
  have t := x.factors.on_arc p.hd g h
  rw [x.cut,x.cell,← p.d.circle_expanded p.c p.hd] at t
  exact t.mono (Finset.sup_mono (p.arc_sub le_rfl
    (by rw [Nat.cast_one,one_mul]; unfold Passage.a; linarith [p.small])
    (by rw [Nat.cast_one,one_mul]; unfold b; linarith [p.small])))

variable {w u v : B → U} (t : ∀ g, p.Division (w g) (u g) (v g))
include t

theorem prefix_motion (g h : B) : p.Motion 4 (prefixOp a.disk w g h) :=
  (t g).motion.mul ((x.disk g).conj (t h).motion)

theorem new_interval (g h : B) : p.Motion 7 (lifted a.disk (p.op a i) w g h) :=
  ((x.prefix_motion t g h).mul (x.interval g h)).mul (t (g*h)).motion.inv

theorem new_local (g h : B) : p.Local 12 p.a p.b (lifted a.disk (p.op a i) w g h) :=
  ((((t g).whole.raise (by decide : 11 ≤ 12)).mul
    ((x.disk g).move (by decide) (t h).whole (by decide))).mul
    ((x.on_arc g h).raise (by decide))).mul ((t (g*h)).whole.inv.raise (by decide))

end Input
end Onsiteability.Passage
