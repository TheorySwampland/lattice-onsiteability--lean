import Onsiteability.Normalize
import Onsiteability.Tile
import Mathlib.Algebra.Group.Action.Prod

/-!
# Extension of the scalar alphabet by auxiliary labels

Pull a density back along an equivariant map at each site. Its actual
periodic sum, both spatial lifts and the final four-cochain pull back
without changing the constant gauge or the sign of a coboundary.
-/

noncomputable section
namespace Onsiteability.Density

variable {L K A : Type} [AddCommGroup A] (q : K → L)

def letters : Rule L A →+ Rule K A where
  toFun f := ⟨fun x ↦ evaluate (q ∘ x) f,by
    obtain ⟨S,hS⟩ := f.property
    exact ⟨S,fun x y h ↦ hS (q ∘ x) (q ∘ y) (fun i hi ↦ congrArg q (h i hi))⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem letters_total (n : ℕ) (x : Config K) (f : Rule L A) :
    total n x (letters q f) = total n (q ∘ x) f := by
  have ht {M : Type} (y : Config M) (g : Rule M A) : total n y g = blocked 1 n y g := by
    simp [total,blocked]
  rw [ht,ht,blocked_grid,blocked_grid]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

theorem letters_diff (z : Point) (f : Rule L A) :
    (move (L := K) (A := A) z - 1) (letters q f) = letters q ((move (L := L) (A := A) z - 1) f) := by
  rw [end_sub,end_id,end_sub,end_id,map_sub]
  rfl

theorem letters_const (a : A) : letters q (const L a) = const K a := rfl

variable {B : Type} [Group B] [MulAction B L] [MulAction B K] (hq : ∀ (g : B) (x : K), q (g • x) = g • q x)

include hq

theorem letters_pull (g : B) (f : Rule L A) :
    pull g (letters q f) = letters q (pull g f) := by
  apply rule_ext
  intro x
  change evaluate (q ∘ (g • x)) f = evaluate (g • (q ∘ x)) f
  exact congrArg (fun z ↦ evaluate z f) (funext fun i ↦ hq g (x i))

theorem Lifts.letters_map {a : B → Rule L A} {z : B → A} {f h : B → B → Rule L A}
    {k : B → B → B → Rule L A} (hl : Lifts (recenter a z) f h k) :
    Lifts (recenter (fun g ↦ letters q (a g)) z)
      (fun g u ↦ letters q (f g u)) (fun g u ↦ letters q (h g u))
      (fun g u v ↦ letters q (k g u v)) := by
  constructor
  · intro g u
    have he := congrArg (letters q) (hl.1 g u)
    simp only [d₁,recenter,div,letters_diff,← letters_pull q hq,map_add,map_sub,letters_const] at he ⊢
    exact he
  · intro g u v
    obtain ⟨a,b,h₁,h₂⟩ := hl.2 g u v
    have hl' := congrArg (letters q) h₁
    have hr' := congrArg (letters q) h₂
    refine ⟨a,b,?_,?_⟩
    · simp only [d₂,letters_diff,← letters_pull q hq,map_add,map_sub,letters_const] at hl' ⊢
      exact hl'
    · simp only [d₂,letters_diff,← letters_pull q hq,map_add,map_sub,letters_const] at hr' ⊢
      exact hr'

theorem strong_letters (o : K) (k : B → B → B → Rule L A) (g u v w : B) :
    strong o (fun i j t ↦ letters q (k i j t)) g u v w = strong (q o) k g u v w := by
  have he : d₃ pull (fun i j t ↦ letters q (k i j t)) g u v w = letters q (d₃ pull k g u v w) := by
    simp only [d₃,map_add,map_sub,letters_pull q hq]
  rw [strong,he]
  rfl

end Onsiteability.Density
