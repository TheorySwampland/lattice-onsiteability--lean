import Onsiteability.EastBoundary

/-! # Additivity of the masked lattice operators and sampled density -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G L A : Type} [Group G] [AddCommGroup A] [MulAction G L] {d : ℕ}

theorem keep_add (b : Bool) (x y : A) : keep b (x+y) = keep b x + keep b y := by
  cases b <;> simp [keep]

def cutFlow (F : Mask) : ((Point → A) × (Point → A)) →+ (Point → A) where
  toFun a := boundary (clip (edge F ey) a.1) (clip (edge F ex) a.2)
  map_zero' := by
    funext i
    simp [boundary,diff,clip,keep]
  map_add' a b := by
    funext i
    simp only [boundary,diff,clip,Prod.fst_add,Prod.snd_add,Pi.add_apply,keep_add]
    abel

def onArc (F I : Mask) : (Point → A) →+ (Point → A) where
  toFun := current F I
  map_zero' := by
    funext i
    simp [current,boundary,clip,side,diff,keep]
  map_add' a b := by
    have h (p : Point) (i : Point) : side F p (a+b) i = side F p a i + side F p b i := by
      simp only [side_eq,Pi.add_apply]
      split_ifs <;> simp [add_comm]
    funext i
    simp only [current,boundary,diff,clip,Pi.add_apply,h,keep_add]
    abel

def sample (d : ℕ) (x : Config L) : Density.Rule L A →+ (Point → A) where
  toFun f i := evaluate (translate (shift d i) x) f
  map_zero' := by ext; simp
  map_add' _ _ := rfl

theorem sample_pull (d : ℕ) (x : Config L) (f : Density.Rule L A) (g : G) :
    sample d x (pull g f) = sample d (g • x) f := rfl

theorem sample_const (d : ℕ) (x : Config L) (z : A) :
    sample d x (const L z) = fun _ ↦ z := rfl

theorem sample_move (d : ℕ) (x : Config L) (p : Point) (f : Density.Rule L A) (i : Point) :
    sample d x ((move p ^ d) f) i = sample d x f (i+p) := by
  have h : d • p = shift d p := by ext <;> simp [shift]
  change evaluate (translate (shift d i) x) _ = evaluate (translate (shift d (i+p)) x) f
  rw [move_pow,evaluate_move,h,shift_add]
  exact congrArg (fun y ↦ evaluate y f) (funext fun j ↦ by simp [translate,add_assoc])

theorem sample_diff (d : ℕ) (x : Config L) (p : Point) (f : Density.Rule L A) :
    sample d x ((move (L := L) (A := A) p ^ d - 1) f) = -diff p (sample d x f) := by
  rw [end_sub,end_id,map_sub]
  funext i
  rw [Pi.sub_apply,sample_move,Pi.neg_apply,diff,neg_sub]

def arcValue (F I : Mask) (d : ℕ) (x : Config L) : Density.Rule L A →+ (Point → A) :=
  (onArc F I).comp (sample d x)

theorem arc_pull (F I : Mask) (d : ℕ) (x : Config L) (f : Density.Rule L A) (g : G) :
    arcValue F I d x (pull g f) = arcValue F I d (g • x) f := rfl

end Onsiteability.Plaquette
