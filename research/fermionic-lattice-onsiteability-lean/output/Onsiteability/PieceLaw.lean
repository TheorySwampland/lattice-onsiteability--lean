import Onsiteability.VertexFactor

/-!
# Projective multiplication with the same graded components

Conjugation by the reference carries each factor into itself. The
component of the product is determined up to scalar by the restricted
action, with no such ambiguity for its parity degree.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {ι : Type} {u v w y : U} {I : Finset ι} {t : ι → Region}

theorem Carries.family (h : ∀ i ∈ I, Carries w (t i) (t i)) :
    Carries w (I.sup t) (I.sup t) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact Carries.bottom _
  | @insert i I _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

namespace Piece

theorem Factors.twist (r : Factors t I y) (h : Factors t I u) (k : Factors t I v)
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j))
    (l : LocalEven (I.sup t) y) (p : Cut.Preserves w) (q : ∀ i ∈ I, Carries w (t i) (t i))
    (e : y = u * act w v) {i : ι} (hi : i ∈ I) :
    degreeAt (t i) y = degreeAt (t i) u * degreeAt (t i) v ∧
    ∃! a : Phase, unitary (t i) y =
      phase a * (unitary (t i) u * act w (unitary (t i) v)) := by
  have ds := disjoint d hi
  have a : Carries w (outside t I i) (outside t I i) :=
    Carries.family fun j hj ↦ q j (Finset.mem_erase.mp hj).2
  have b := ((h.1 i hi).1).mul (((k.1 i hi).1).transport p (q i hi) a) ds
  rw [← e] at b
  have z : LocalEven (t i ⊔ outside t I i) y := by rw [split hi]; exact l
  exact ((r.1 i hi).1).compare b ds ds z z fun _ _ ↦ rfl

end Piece
end Onsiteability
