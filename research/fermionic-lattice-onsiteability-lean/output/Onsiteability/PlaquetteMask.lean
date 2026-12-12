import Onsiteability.TwoLifts

/-!
# The boundary of a truncated square-lattice curl

The face at v has upper right vertex v. A horizontal or vertical edge
is kept if at least one incident face is retained. The residual side
reads only the outer face. Signs here work for any additive group.
-/

noncomputable section
namespace Onsiteability.Plaquette
open Density

abbrev Mask := Point → Bool

def east (v : Point) : Bool := decide (0 ≤ v.1)

def Column (F : Mask) (l h : ℤ) := ∀ z, F (0,z) = decide (l ≤ z ∧ z ≤ h)

def round (n : ℕ) (v : Point) : Bool := decide (v.1^2 + v.2^2 ≤ (n:ℤ)^2)

theorem round_column (n : ℕ) : Column (round n) (-(n:ℤ)) n := by
  intro z
  simp only [round,Int.zero_pow (by decide : 2 ≠ 0),zero_add,decide_eq_decide]
  constructor
  · intro h
    constructor
    · nlinarith
    · nlinarith
  rintro ⟨a,b⟩
  nlinarith

variable {A : Type} [AddCommGroup A]

def keep (p : Bool) (a : A) := if p then a else 0
def clip (F : Mask) (a : Point → A) (i : Point) := keep (F i) (a i)
def edge (F : Mask) (p : Point) (i : Point) := F i || F (i+p)
def diff (p : Point) (a : Point → A) (i : Point) := a i - a (i+p)
def boundary (a b : Point → A) (i : Point) := -diff ex a i - diff ey b i

def side (F : Mask) (p : Point) (a : Point → A) (i : Point) :=
  clip (edge F p) (diff p a) i - diff p (clip F a) i

def current (F I : Mask) (a : Point → A) :=
  boundary (clip I (side F ey a)) (fun i ↦ -clip I (side F ex a) i)

theorem side_eq (F : Mask) (p : Point) (a : Point → A) (i : Point) :
    side F p a i = if F i = F (i+p) then 0 else if F i then -a (i+p) else a i := by
  cases v : F i <;> cases t : F (i+p) <;> simp [side,clip,edge,keep,diff,v,t]

theorem square_zero (a : Point → A) (i : Point) :
    boundary (diff ey a) (fun j ↦ -diff ex a j) i = 0 := by
  simp only [boundary,diff,add_right_comm i ex ey]
  abel

theorem truncate (F : Mask) (a : Point → A) (i : Point) :
    boundary (clip (edge F ey) (diff ey a)) (fun j ↦ -clip (edge F ex) (diff ex a) j) i =
      current F (fun _ ↦ true) a i := by
  simp only [current,boundary,side,clip,keep,diff,ite_true,add_right_comm i ex ey]
  abel

theorem side_const (F : Mask) (p : Point) (z : A) (i : Point) :
    side F p (fun _ ↦ z) i = keep (F (i+p)) z - keep (F i) z := by
  simp [side,clip,diff,keep,neg_sub]

end Onsiteability.Plaquette
