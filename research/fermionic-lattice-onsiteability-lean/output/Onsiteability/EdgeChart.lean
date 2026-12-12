import Onsiteability.InitialIndex

/-! # Coordinates along and across either edge of a square on the torus -/

noncomputable section
namespace Onsiteability
open Relabel

variable {x y : Site} {L a : ℕ}

theorem Near.rev (h : Near L a x y) : Near L a y x := by
  obtain ⟨i,h⟩ := h
  refine ⟨-i,?_⟩
  rw [show shift L (-i) = -shift L i by simp [shift]]
  unfold close at h ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at h ⊢
  omega

theorem Near.move (h : Near L a x y) (z : Site) :
    Near L a (Relabel.move L z x) (Relabel.move L z y) := by
  obtain ⟨i,b⟩ := h
  have c := b.moved L z
  rwa [Relabel.move,Relabel.move,add_right_comm y,wrap_add_period] at c

namespace Face.Side
open Tangent

variable {n N : ℕ}

def orient : Side → Site → Site
  | top => id
  | right => Prod.swap

def origin (n : ℕ) : Side → Site
  | top => 0
  | right => (n,-(n:ℤ))

def center (n : ℕ) (i : Grid N) (d : Side) := d.origin n + shift (2*n) (gridPoint i)
def point (n : ℕ) (i : Grid N) (d : Side) (x : Site) :=
  move (2*n*N) (d.center n i) (d.orient x)
def chart (n : ℕ) (i : Grid N) (d : Side) (x : Site) :=
  d.orient (move (2*n*N) (-d.center n i) x)

theorem orient_twice (d : Side) (x : Site) : d.orient (d.orient x) = x := by cases d <;> rfl

theorem orient_mem (d : Side) (h : x ∈ torus L) : d.orient x ∈ torus L := by
  rw [torus,Finset.mem_product] at h ⊢
  cases d
  · exact h
  exact h.symm

theorem orient_close (d : Side) (h : close a x y) : close a (d.orient x) (d.orient y) := by
  cases d
  · exact h
  exact ⟨h.2,h.1⟩

theorem orient_near (d : Side) (h : Near L a x y) : Near L a (d.orient x) (d.orient y) := by
  obtain ⟨i,t⟩ := h
  refine ⟨d.orient i,?_⟩
  have k := d.orient_close t
  cases d <;> exact k

theorem chart_point (d : Side) (i : Grid N) (h : x ∈ torus (2*n*N)) :
    d.chart n i (d.point n i x) = x := by
  rw [chart,point,undo _ (d.orient_mem h),orient_twice]

theorem point_chart (d : Side) (i : Grid N) (h : x ∈ torus (2*n*N)) :
    d.point n i (d.chart n i x) = x := by
  rw [point,chart,orient_twice]
  simpa using undo (-d.center n i) h

theorem point_eq (d : Side) (i : Grid N) (n : ℕ) (x : Site) :
    d.point n i x = placeAt n i (d.orient x + d.origin n) := by
  simp only [point,placeAt,move,center,add_assoc]

theorem chart_mem (d : Side) (i : Grid N) (pn : 0 < n) (p : 0 < N) (x : Site) :
    d.chart n i x ∈ torus (2*n*N) := d.orient_mem (member (by positivity) _ _)

theorem point_mem (d : Side) (i : Grid N) (pn : 0 < n) (p : 0 < N) (x : Site) :
    d.point n i x ∈ torus (2*n*N) := member (by positivity) _ _

theorem chart_near (d : Side) (i : Grid N) (h : Near (2*n*N) a x y) :
    Near (2*n*N) a (d.chart n i x) (d.chart n i y) := d.orient_near (h.move _)

theorem point_near (d : Side) (i : Grid N) (n : ℕ) (h : close a x y) :
    Near (2*n*N) a (d.point n i x) (d.point n i y) := (d.orient_close h).moved _ _

end Face.Side
end Onsiteability
