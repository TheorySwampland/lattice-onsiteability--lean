import Onsiteability.SquareFlow
import Mathlib.GroupTheory.Perm.Sign

/-! # The counterclockwise nearest-neighbor permutation on a half-open square rim -/

namespace Onsiteability.Tangent

def rim (n : ℕ) := frame n 1

def nextSite (n : ℕ) (x : Site) : Site :=
  if x.2 = -1 ∧ -(n:ℤ) < x.1 then (x.1-1,x.2)
  else if x.1 = -(n:ℤ) ∧ -2*(n:ℤ) < x.2 then (x.1,x.2-1)
  else if x.2 = -2*(n:ℤ) ∧ x.1 < (n:ℤ)-1 then (x.1+1,x.2)
  else (x.1,x.2+1)

def prevSite (n : ℕ) (x : Site) : Site :=
  if x.2 = -1 ∧ x.1 < (n:ℤ)-1 then (x.1+1,x.2)
  else if x.1 = (n:ℤ)-1 ∧ -2*(n:ℤ) < x.2 then (x.1,x.2-1)
  else if x.2 = -2*(n:ℤ) ∧ -(n:ℤ) < x.1 then (x.1-1,x.2)
  else (x.1,x.2+1)

variable {n : ℕ} {x : Site}

theorem mem_rim :
    x ∈ rim n ↔ (-(n:ℤ) ≤ x.1 ∧ x.1 < n) ∧ (-2*(n:ℤ) ≤ x.2 ∧ x.2 < 0) ∧
      (x.1 = -(n:ℤ) ∨ x.1 = (n:ℤ)-1 ∨ x.2 = -2*(n:ℤ) ∨ x.2 = -1) := by
  rw [rim,frame,Finset.mem_sdiff,mem_square,mem_inset]
  omega

theorem next_mem (hx : x ∈ rim n) : nextSite n x ∈ rim n := by
  rw [mem_rim] at hx ⊢
  unfold nextSite
  split_ifs <;> simp only <;> omega

theorem next_close (n : ℕ) (x : Site) : close 1 x (nextSite n x) := by
  unfold nextSite close
  split_ifs <;> simp only <;> omega

theorem prev_next (hx : x ∈ rim n) : prevSite n (nextSite n x) = x := by
  rw [mem_rim] at hx
  unfold nextSite
  split_ifs <;> unfold prevSite <;> dsimp only <;> split_ifs <;> apply Prod.ext <;> simp only <;> omega

noncomputable def step (n : ℕ) : Equiv.Perm (↥(rim n)) :=
  let f : ↥(rim n) → ↥(rim n) := fun y ↦ ⟨nextSite n y.val,next_mem y.property⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b h
    have m := congrArg (fun z : ↥(rim n) ↦ prevSite n z.val) h
    change prevSite n (nextSite n a.val) = prevSite n (nextSite n b.val) at m
    exact Subtype.ext ((prev_next a.property).symm.trans (m.trans (prev_next b.property)))))

theorem step_val (a : ↥(rim n)) : (step n a).val = nextSite n a.val := rfl

theorem step_near (a : ↥(rim n)) : close 1 a.val (step n a).val := next_close n a.val

end Onsiteability.Tangent
