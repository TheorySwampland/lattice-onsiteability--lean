import Onsiteability.UniformVertex
import Onsiteability.DegreePrimitive
import Onsiteability.PeriodicGrid
import Onsiteability.BinaryRule

/-!
# The four-label rule in the input-label density convention

The vertex product was evaluated at its output. Evaluate it at the
translated input g • x before passing to the right-action complex.
-/

noncomputable section
namespace Onsiteability.Face
open Density

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {K : Region} {T : G →* U} {V : VertexRule B} {α : VertexPhase B} {n : ℕ}

omit [Group B] in
def quartet (x : Config B) : Quad B := (x 0,x ey,x ex,x (ex+ey))

def inputBits (V : VertexRule B) (g : B) : Density.Texture.Bits B :=
  ⟨fun x ↦ (V g (rotate g (quartet x))).2.toAdd, {0,ey,ex,ex+ey}, by
    intro x y h
    have a : quartet x = quartet y := by
      rw [quartet,quartet,h 0 (by simp),h ey (by simp),h ex (by simp),h (ex+ey) (by simp)]
    exact congrArg (fun t ↦ (V g (rotate g t)).2.toAdd) a⟩

theorem eval_input (V : VertexRule B) (g : B) (x : Config B) :
    evaluate x (inputBits V g) = (V g (rotate g (quartet x))).2.toAdd := rfl

theorem rotate_mul (g h : B) (x : Quad B) :
    rotate (g*h) x = rotate g (rotate h x) := by simp [rotate,mul_assoc]

theorem rotate_undo (g : B) (x : Quad B) : rotate g⁻¹ (rotate g x) = x := by
  simp [rotate]

theorem RuleLaw.input_closed (l : RuleLaw s K T V α) (g h : B) :
    d₁ pull (inputBits V) g h = 0 := by
  apply rule_ext
  intro x
  have q := (l.2 g h (rotate (g*h) (quartet x))).1
  rw [rotate_mul,rotate_undo] at q
  have e : quartet (h • x) = rotate h (quartet x) := rfl
  rw [d₁,map_add,map_sub,evaluate_pull,eval_input,eval_input,eval_input,e,rotate_mul,q,
    toAdd_mul,map_zero]
  abel

omit [Group B] in
theorem quartet_grid {x : Config B} (h : Periodic n x) (i : Grid n) :
    quartet (translate (gridPoint i) x) = around i (fun l ↦ x (gridPoint l)) := by
  have s (d : Side) (j : Grid n) (z : Site) :
      x (gridPoint j + d.axis + z) = x (gridPoint (d.next j) + z) := by
    obtain ⟨u,q⟩ := d.next_eq j
    rw [q,add_right_comm,Texture.period_shift h u]
  have t (d : Side) (j : Grid n) : x (gridPoint j + d.axis) = x (gridPoint (d.next j)) := by
    simpa using s d j 0
  have top : Side.top.axis = ey := rfl
  have right : Side.right.axis = ex := rfl
  simp only [quartet,translate,around,add_zero,← top,← right,← add_assoc,
    s .right i Side.top.axis,t .top i,t .right i,t .top (Side.right.next i)]

theorem total_input (V : VertexRule B) (g : B) {x : Config B} (h : Periodic n x) :
    total n x (inputBits V g) =
      (∏ i, applyDegree V g (g • (fun l : Grid n ↦ x (gridPoint l))) i).toAdd := by
  have t := blocked_grid 1 n x (inputBits V g)
  have k (z : Point) : shift 1 z = z := by simp [shift]
  simp only [blocked,pow_one,k] at t
  rw [total,t,toAdd_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_input,quartet_grid h,applyDegree,around_smul]

end Onsiteability.Face
