import Onsiteability.ImageLift

/-!
# Extract the reset rule by testing one fixed reference torus

The source of the comparison is just one sufficiently large volume.
All labels in the box can be filled independently, even across its seam.
-/

noncomputable section
namespace Onsiteability.Interaction
open Density Texture

variable {A X : Type} [AddCommGroup A] {r M N : ℕ}

open scoped Classical in
def fill (o : X) (M r : ℕ) (x : Config X) (i : Square M) : X :=
  if h : ∃ z ∈ box r, reduce M z = i then x h.choose else o

theorem fill_eq (o : X) (x : Config X) (h : 2*r < M) {z : Site} (m : z ∈ box r) :
    fill o M r x (reduce M z) = x z := by
  have w : ∃ t ∈ box r, reduce M t = reduce M z := ⟨z,m,rfl⟩
  rw [fill,dite_eq_left w,rep_unique h w.choose_spec.1 m w.choose_spec.2]

theorem fill_congr (o : X) (M : ℕ) {x y : Config X}
    (a : ∀ z ∈ box r, x z = y z) : fill o M r x = fill o M r y := by
  funext i
  unfold fill
  split
  · next w => exact a _ w.choose_spec.1
  rfl

def change (H : (Square M → X) → A) (o : X) (x : Square M → X) (i : Square M) :=
  H x - H (Function.update x i o)

def resetRule (o : X) (r : ℕ) (H : (Square M → X) → A) : Density.Rule X A :=
  ⟨fun x ↦ change H o (fill o M r x) 0,box r,
    fun _ _ h ↦ congrArg (fun u ↦ change H o u 0) (fill_congr o M h)⟩

theorem reset_depends (o : X) (r : ℕ) (H : (Square M → X) → A) :
    Depends r (resetRule o r H) :=
  fun _ _ h ↦ congrArg (fun u ↦ change H o u 0) (fill_congr o M h)

def MatchAt (r : ℕ) (i : Square M) (x : Square M → X) (j : Square N) (y : Square N → X) :=
  ∀ z ∈ box r, x (i + reduce M z) = y (j + reduce N z)

theorem reset_increment (o : X) {H : (Square M → X) → A} {K : (Square N → X) → A}
    (h : 2*r < M) (v : ∀ x i y, MatchAt r 0 x i y → change H o x 0 = change K o y i) :
    Increment o (resetRule o r H) K := by
  intro i y
  apply Eq.symm
  refine v (fill o M r (fun z ↦ y (i + reduce N z))) i y ?_
  intro z hz
  rw [zero_add,fill_eq _ _ h hz]

end Onsiteability.Interaction
