import Onsiteability.LocalDegree

/-!
# A homogeneous component read from one tensor factor

The quotient lies in the specified complement. Multiplication keeps
the order of the local factors. For an even total operator the quotient
has exactly the same degree as the chosen component.
-/

noncomputable section
namespace Onsiteability

def Piece (R S : Region) (u x : U) (b : Bit) :=
  LocalDegree R x b ∧ (x⁻¹*u).val ∈ localAlg S

variable {R S T : Region} {u v w x y : U} {b c : Bit}

theorem Cut.Normalizes.piece (n : Normalizes u R) (d : Disjoint R S)
    (l : LocalEven (R ⊔ S) u) : ∃ x b, Piece R S u x b := by
  obtain ⟨x,y,h,rfl⟩ := n.split_homogeneous d l
  obtain ⟨b,t,_⟩ := h.degree d
  exact ⟨x,b,⟨h.1,(EndDegree.left_iff d h.2.1).mp t⟩,by rw [inv_mul_cancel_left]; exact h.2.1⟩

namespace Piece

theorem one (R S : Region) : Piece R S 1 1 1 :=
  ⟨LocalDegree.one R,by rw [inv_one,one_mul]; exact one_mem _⟩

theorem here (h : LocalDegree R x b) (S : Region) : Piece R S x x b :=
  ⟨h,by rw [inv_mul_cancel]; exact one_mem _⟩

theorem away (R : Region) (h : u.val ∈ localAlg S) : Piece R S u 1 1 :=
  ⟨LocalDegree.one R,by rw [inv_one,one_mul]; exact h⟩

theorem degree (h : Piece R S u x b) (d : Disjoint R S) : EndDegree R u b := by
  have p := (EndDegree.left_iff d h.2).mpr h.1.2
  rwa [mul_inv_cancel_left] at p

theorem mul (h : Piece R S u x b) (k : Piece R S v y c) (d : Disjoint R S) :
    Piece R S (u*v) (x*y) (b*c) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [show (x*y)⁻¹ * (u*v) = act y⁻¹ (x⁻¹*u) * (y⁻¹*v) by unfold act; group]
  exact mul_mem ((k.1.normalizes_external d).inv.carries _ h.2) k.2

theorem transport {A B : Region} (h : Piece R S u x b) (p : Cut.Preserves w)
    (a : Carries w R A) (t : Carries w S B) : Piece A B (act w u) (act w x) b := by
  refine ⟨h.1.transport p a,?_⟩
  rw [← Pentagon.act_inv,← act_mul]
  exact t _ h.2

theorem tail (h : Piece R S u x b) (l : LocalEven (R ⊔ S) u) :
    LocalDegree S (x⁻¹*u) b := by
  have p := (h.1.mono (le_sup_left : R ≤ R ⊔ S)).inv.mul (LocalDegree.even l)
  have e : b⁻¹ * 1 = b := by
    rcases bit_cases b with rfl|rfl
    · simp
    rw [mul_one,inv_eq_of_mul_eq_one_right odd_sq]
  rw [e] at p
  refine ⟨h.2,?_⟩
  simpa only [one_act] using p.2.transport p.1 (Cut.preserves_even (LocalEven.one ⊥).2)
    (R := S) (by rw [one_act]; exact h.2)

theorem corrected (h : Piece R S u x b) (d : Disjoint R S) (l : LocalEven (R ⊔ S) u) :
    Cut.AgreesOn u (x * parityPower (regionParity R) b) R := by
  have k := (h.tail l).external d.symm
  intro X hx
  rw [conjugate_mul,← k X hx,← conjugate_mul,mul_inv_cancel_left]

end Piece
end Onsiteability
