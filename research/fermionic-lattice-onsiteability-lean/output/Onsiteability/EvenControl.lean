import Onsiteability.ControlChange

/-!
# Trivialize every even block by an equivariant label

The comparison uses the exact global cocycle on a single block at a
time. The induced projective phases do not have to be chosen afresh.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {ι X B : Type} [Fintype ι]
  {K : ι → Region} {R : B → U} {D : B → X → U}

def evenControl (K : ι → Region) (D : B → X → U) (a : ι → X → B) (z : X) :=
  Parallel.over Finset.univ fun i ↦ Piece.unitary (K i) (D (a i z) z)

namespace BlockAction
variable (d : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (h : ∀ g z, BlockAction K (D g z) 0)
include d h

theorem control_local (a : ι → X → B) (z : X) :
    LocalEven (Finset.univ.sup K) (evenControl K D a z) :=
  Parallel.local_over fun i _ ↦ (((h (a i z) z).even_blocks d).1 i).1

theorem control_agrees (a : ι → X → B) (z : X) (i : ι) :
    Cut.AgreesOn (evenControl K D a z) (D (a i z) z) (K i) := by
  let v := fun j ↦ Piece.unitary (K j) (D (a j z) z)
  have t (j) : LocalEven (K j) (v j) ∧ Cut.AgreesOn (D (a j z) z) (v j) (K j) :=
    ((h (a j z) z).even_blocks d).1 j
  have p := Parallel.on_one (fun i _ j _ ↦ d i j)
    (u := v) (fun j _ ↦ (t j).1) (Finset.mem_univ i)
  exact fun X hx ↦ (p X hx).trans ((t i).2 X hx).symm

variable [Group B] [MulAction B X]

theorem scalar_change (p : ∀ g, IsEven (R g).val) (n : ∀ g i, Cut.Normalizes (R g) (K i))
    (law : ∀ g h z, D (g*h) z = D g z * act (R g) (D h (g⁻¹ • z)))
    (a : ι → X → B) (q : ∀ i g z, a i (g • z) = g * a i z) (g : B) (z : X) :
    let F := evenControl K D a
    ∃! t : Phase, (F z)⁻¹ * D g z * act (R g) (F (g⁻¹ • z)) = phase t := by
  let F := evenControl K D a
  let u := (F z)⁻¹ * D g z * act (R g) (F (g⁻¹ • z))
  have l : LocalEven (Finset.univ.sup K) u := by
    have v := Carries.family (t := K) (I := Finset.univ) (fun i _ ↦ (n g i).carries)
    exact ((control_local d h a z).inv.mul (h g z).localEven).mul
      (v.act_even (p g) (control_local d h a (g⁻¹ • z)))
  have e : Cut.AgreesOn u 1 (Finset.univ.sup K) := by
    refine Cut.AgreesOn.family fun i _ X hx ↦ ?_
    have eq : D g z * act (R g) (D (a i (g⁻¹ • z)) (g⁻¹ • z)) = D (a i z) z := by
      rw [← law,q,mul_inv_cancel_left]
    have one : Cut.AgreesOn (D g z * act (R g) (D (a i (g⁻¹ • z)) (g⁻¹ • z))) (D (a i z) z) (K i) :=
      fun Y _ ↦ congrArg (fun b ↦ conjugate b Y) eq
    rw [conjugate_one]
    exact one.cancel_edge (control_agrees d h a z i) (control_agrees d h a (g⁻¹ • z) i)
      (n g i).inv.carries X hx
  obtain ⟨b,t⟩ := scalar_unitary_of_empty
    (l.trim (S := Finset.univ.sup K) (by simp) (fun X hx ↦ (e X hx).trans (conjugate_one X)))
  exact ⟨b,t,fun _ k ↦ phase_injective (k.symm.trans t)⟩

end BlockAction
end Onsiteability
