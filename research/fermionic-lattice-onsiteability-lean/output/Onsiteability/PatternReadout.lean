import Onsiteability.ResolutionFiber

/-! # Canonical finite readout on all assignments of the retained sites -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open scoped Classical

variable {B : Type} [Fintype B] {n : Site → Region} {A : Finset Site}
  {s : ∀ i, Resolution (n i) B} {p : Resolution (A.sup n) (A → B)}

def IsPattern (s : ∀ i, Resolution (n i) B) (p : Resolution (A.sup n) (A → B)) :=
  ∀ (y : A → B) (X : Op), p.P y * X = X ↔ ∀ i : A, (s i).P (y i) * X = X

theorem pattern_readout [Nonempty B] (s : ∀ i, Resolution (n i) B) (A : Finset Site)
    (hs : Separated n) : ∃ p : Resolution (A.sup n) (A → B), IsPattern s p := by
  obtain ⟨J,_,q,read,h,w⟩ := joint_readout s A hs
  let f : J → A → B := fun j i ↦ read j i
  refine ⟨q.fibers f,fun y X ↦ ⟨fun e i ↦ ?_,fun e ↦ ?_⟩⟩
  · have l : (s i).P (y i) * (q.fibers f).P y = (q.fibers f).P y :=
      q.fiber_absorb f fun j hj ↦ by rw [← hj]; exact h j i i.property
    conv_lhs => rhs; rw [← e]
    rw [← mul_assoc,l,e]
  · let b : Site → B := fun i ↦ if hi : i ∈ A then y ⟨i,hi⟩ else Classical.arbitrary B
    have a (i : A) : b i = y i := dite_eq_left i.property
    obtain ⟨j,t,m⟩ := w b X (fun i hi ↦ by
      rw [show b i = y ⟨i,hi⟩ from a ⟨i,hi⟩]
      exact e ⟨i,hi⟩)
    exact q.fiber_select f j (funext fun i ↦ (t i i.property).trans (a i)) m

namespace IsPattern
variable (h : IsPattern s p)
include h

theorem single (x : A → B) (i : A) : (s i).P (x i) * p.P x = p.P x :=
  (h x _).mp (p.idem _) i

theorem distinguish (x y : A → B) (i : A) (d : x i ≠ y i) :
    ∃ Z ∈ localAlg (n i), IsEven Z ∧ p.P x * Z = p.P x ∧ Z * p.P y = 0 := by
  refine ⟨(s i).P (x i),(s i).mem _,(s i).even _,?_,?_⟩
  · have m := congrArg star (h.single x i)
    rwa [star_mul,p.adj,(s i).adj] at m
  conv_lhs => rhs; rw [← h.single y i]
  rw [← mul_assoc,(s i).orthogonal _ _ d,zero_mul]

theorem transport (x y : A → B) (u : U)
    (m : ∀ i : A, conjugate u ((s i).P (x i)) = (s i).P (y i)) :
    conjugate u (p.P x) = p.P y := by
  have a : p.P y * conjugate u (p.P x) = conjugate u (p.P x) := by
    apply (h y _).mpr
    intro i
    rw [← m i,← map_mul,h.single]
  have b : p.P x * (conjugate u).symm (p.P y) = (conjugate u).symm (p.P y) := by
    apply (h x _).mpr
    intro i
    rw [← (conjugate u).symm_apply_apply ((s i).P (x i)),m,← map_mul,h.single]
  have l := congrArg (conjugate u) b
  rw [map_mul,StarAlgEquiv.apply_symm_apply] at l
  have t := congrArg star a
  rw [star_mul,← map_star,p.adj,p.adj,l] at t
  exact t.symm

end IsPattern

end Onsiteability.Plaquette
