import Onsiteability.SignedSandwich

/-! # Comparing a window before and after a common reset -/

noncomputable section
namespace Onsiteability.Interaction
open Density Texture

variable {M N r t : ℕ} {i : Square M} {j k : Square N} {X : Type}
  {x : Square M → X} {y y' : Square N → X}

theorem MatchAt.shrink (h : MatchAt r i x j y) (u : t ≤ r) :
    MatchAt t i x j y := fun z hz ↦ h z (box_mono u hz)

theorem MatchAt.slide {z : Site} (h : MatchAt (r+t) i x j y) (hz : z ∈ box r) :
    MatchAt t (i+reduce M z) x (j+reduce N z) y := by
  intro w hw
  simpa only [map_add,add_assoc] using h _ (Face.Reset.box_add hz hw)

theorem MatchAt.smul {G : Type} [Group G] [MulAction G X] (h : MatchAt r i x j y) (g : G) :
    MatchAt r i (g • x) j (g • y) := fun z hz ↦ congrArg (fun u ↦ g • u) (h z hz)

theorem MatchAt.update (h : MatchAt r i x j y) (p : 2*r < M) (q : 2*r < N) (o : X) :
    MatchAt r i (Function.update x i o) j (Function.update y j o) := by
  intro z hz
  by_cases m : z = 0
  · subst z; simp
  have n {N : ℕ} (p : 2*r < N) (j : Square N) : j + reduce N z ≠ j := by
    intro e
    have t : reduce N z = reduce N 0 := by rw [map_zero]; exact add_left_cancel (e.trans (add_zero j).symm)
    exact m (rep_unique p hz (by simp [mem_box]) t)
  rw [Function.update_of_ne (n p i),Function.update_of_ne (n q j),h z hz]

def SingleChange (j : Square N) (y y' : Square N → X) := ∀ k, k ≠ j → y k = y' k

theorem SingleChange.update (j : Square N) (y : Square N → X) (o : X) :
    SingleChange j y (Function.update y j o) :=
  fun _ h ↦ (Function.update_of_ne h _ _).symm

theorem SingleChange.smul {G : Type} [Group G] [MulAction G X] (h : SingleChange j y y') (g : G) :
    SingleChange j (g • y) (g • y') := fun k m ↦ congrArg (fun u ↦ g • u) (h k m)

theorem SingleChange.far (h : SingleChange j y y') (l : k ∉ near N r j) :
    MatchAt r k y k y' := by
  intro z hz
  apply h
  intro e
  apply l
  exact Finset.mem_image.mpr ⟨-z,by simpa only [mem_box,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg] using hz,
    by rw [map_neg,← e,add_neg_cancel_right]⟩

end Onsiteability.Interaction
