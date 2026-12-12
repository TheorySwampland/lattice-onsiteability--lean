import Onsiteability.GradedPiece

/-!
# Select the same graded factor whenever the induced local action agrees

A representative depends only on the named region and the restriction
of the automorphism there. Neither the complement nor an ambient phase
is passed to the chooser.
-/

noncomputable section
namespace Onsiteability

variable {R S T : Region} {u v x y : U} {b c : Bit}

theorem LocalDegree.scalar_difference (h : LocalDegree R x b) (k : LocalDegree R y b)
    (a : Cut.AgreesOn x y R) : ∃! z : Phase, x = phase z * y := by
  have l := k.inv.mul h
  rw [inv_mul_cancel] at l
  have fix (X) (hx : X ∈ localAlg R) : conjugate (y⁻¹*x) X = X := by
    rw [conjugate_mul,a X hx,← conjugate_mul,inv_mul_cancel,conjugate_one]
  obtain ⟨z,e⟩ := scalar_unitary_of_empty (l.isEven.trim (by simp) fix)
  have t : x = phase z * y := by rw [(phase_central z y).eq,← e,mul_inv_cancel_left]
  exact ⟨z,t,fun _ w ↦ phase_injective (mul_right_cancel (w.symm.trans t))⟩

namespace Piece

theorem compare (h : Piece R S u x b) (k : Piece R T v y c)
    (d : Disjoint R S) (p : Disjoint R T) (l : LocalEven (R ⊔ S) u) (m : LocalEven (R ⊔ T) v)
    (a : Cut.AgreesOn u v R) : b = c ∧ ∃! z : Phase, x = phase z * y := by
  obtain rfl := (h.degree d).congr (k.degree p) a
  refine ⟨rfl,h.1.scalar_difference k.1 ?_⟩
  let P := parityPower (regionParity R) b
  have t : LocalEven R P := OddEndpoint.power_local (regionParity_local R) b
  intro X hx
  have adj := t.inv.ad_mem hx
  have e := (h.corrected d l _ adj).symm.trans ((a _ adj).trans (k.corrected p m _ adj))
  change conjugate (x*P) (conjugate P⁻¹ X) = conjugate (y*P) (conjugate P⁻¹ X) at e
  rwa [← conjugate_mul,← conjugate_mul,mul_inv_cancel_right,mul_inv_cancel_right] at e

theorem rephase (h : Piece R S u x b) (z : Phase) : Piece R S u (phase z * x) b := by
  have t := (LocalDegree.even (phase_local R z)).mul h.1
  rw [one_mul] at t
  refine ⟨t,?_⟩
  rw [phase_inv phase phase_central,mul_assoc]
  exact mul_mem (phase_local S _).1 h.2

def key (R : Region) (u : U) : localAlg R → Op := fun X ↦ conjugate u X.val

def available (R : Region) (f : localAlg R → Op) (r : U × Bit) :=
  ∃ S v, Disjoint R S ∧ LocalEven (R ⊔ S) v ∧ key R v = f ∧ Piece R S v r.1 r.2

open scoped Classical in
def choose (R : Region) (f : localAlg R → Op) : U × Bit :=
  if h : ∃ r, available R f r then Classical.choose h else (1,1)

def read (R : Region) (u : U) := choose R (key R u)

theorem read_eq (a : Cut.AgreesOn u v R) : read R u = read R v :=
  congrArg (choose R) (funext fun X ↦ a _ X.property)

theorem selected (n : Cut.Normalizes u R) (d : Disjoint R S) (l : LocalEven (R ⊔ S) u) :
    Piece R S u (read R u).1 (read R u).2 := by
  obtain ⟨x,b,h⟩ := n.piece d l
  have g : ∃ r, available R (key R u) r := ⟨(x,b),S,u,d,l,rfl,h⟩
  have m : available R (key R u) (read R u) := by
    rw [read,choose,dite_eq_left g]
    exact Classical.choose_spec g
  obtain ⟨T,v,p,t,e,w⟩ := m
  have a : Cut.AgreesOn v u R := fun X hx ↦ congrFun e ⟨X,hx⟩
  obtain ⟨q,z,k,_⟩ := w.compare h p d t l a
  rw [q,k]
  exact h.rephase z

end Piece
end Onsiteability
