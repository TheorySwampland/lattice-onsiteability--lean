import Onsiteability.PassageSplit

/-! # Reading the original witness in common physical coordinates -/

noncomputable section
namespace Onsiteability.Passage

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {p : Passage} {s : Section e} {f : Family G} {a : Restriction B} {i : IntervalChoice B}

/-- The original predicates at a common cut, with the division moved
to the midpoint as permitted by the redivision theorem. -/
structure Reading (p : Passage) (s : Section e) (f : Family G) (a : Restriction B)
    (i : IntervalChoice B) : Prop where
  cut : a.cut = p.d
  cell : f.cell = p.c
  agrees : a.Agrees p.D p.r f s
  boundary : a.BoundaryValid p.D p.r f s
  factors : i.Factors a p.D p.r p.I f.cell
  even : i.EvenAssociators a p.D p.r p.I f.cell
  split : i.split = p.I.length/2

abbrev op (p : Passage) (a : Restriction B) (i : IntervalChoice B) := i.interval a p.D p.r p.I
abbrev tailPart (i : IntervalChoice B) (g h : B) := value (i.last g h)

namespace Reading
variable (x : p.Reading s f a i)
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

theorem first (g h : B) : p.Local 1 p.a p.mid (i.leftPart g h) := by
  have t := (x.factors.2.2 g h).2.1.local_value
  rw [x.cut,x.cell,x.split] at t
  exact t.mono (Finset.sup_mono p.original_first)

theorem last (g h : B) : p.Local 1 p.mid p.b (tailPart i g h) := by
  have t := (x.factors.2.2 g h).2.2.1.local_value
  rw [x.cut,x.cell,x.split] at t
  exact t.mono (Finset.sup_mono p.original_last)

theorem first_move (g h : B) : p.Motion 1 (i.leftPart g h) := by
  have t := x.factors.left_range g h
  rw [x.cut,x.cell] at t
  rw [Motion,one_mul]
  exact t

theorem on_arc (g h : B) : p.Local 1 p.a p.b (p.op a i g h) := by
  change p.Local _ _ _ (i.interval _ _ _ _ _ _)
  rw [(x.factors.2.2 g h).2.2.2]
  exact (x.first g h).all_first.mul (x.last g h).all_last

theorem left_gamma (g h k : B) : p.Local 1 p.a p.a (i.gammaL g h k) := by
  have t := (x.even g h k).2.1
  rw [x.cut,x.cell] at t
  exact t.mono (p.original_end _)

theorem right_gamma (g h k : B) : p.Local 1 p.b p.b (i.gammaR g h k) := by
  have t := (x.even g h k).2.2
  rw [x.cut,x.cell] at t
  exact t.mono (p.original_end _)

theorem right_motion (g h k : B) : p.Motion 6 (Pentagon.right a.disk (p.op a i) g h k) :=
  ((x.disk g).conj (x.interval h k)).mul (x.interval g (h*k))

theorem F_motion (g h : B) : p.Motion 3 (Pentagon.F a.disk (p.op a i) g h) :=
  (x.interval g h).mul (x.disk (g*h))

theorem H_motion (g h : B) : p.Motion 2 (Pentagon.H a.disk g h) :=
  (x.disk g).mul (x.disk h)

end Reading
end Onsiteability.Passage
