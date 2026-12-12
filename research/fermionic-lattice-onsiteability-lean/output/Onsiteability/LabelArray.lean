import Onsiteability.NeutralCircuit

/-! # Pointwise quantum label translations on an arbitrary finite set -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A T S : Finset Site} {m n : Site → Region} {K : J → Region}
  {P : Resolution (T.sup m) (T → B)}
  {F : (T → B) → U} {u v w : U} {L r k : ℕ}

structure LabelArray (n m : Site → Region) (T : Finset Site)
    (P : Resolution (T.sup m) (T → B)) where
  geo : Geometric n
  le : ∀ i ∈ T, m i ≤ n i
  single : ∀ i, Resolution (m i) B
  pattern : IsPattern single P
  key : T → B → U
  placed : ∀ (i : T) b, LocalEven (m i) (key i b)
  moves : ∀ (i : T) g b, conjugate (key i g) ((single i).P b) = (single i).P (g*b)

namespace LabelArray
variable (a : LabelArray n m T P)

def turns (g : T → B) := Parallel.over Finset.univ (fun i : T ↦ a.key i (g i))

theorem turns_local (g : T → B) : LocalEven (T.sup m) (a.turns g) :=
  (Parallel.local_over (t := fun i : T ↦ m i) (C := Finset.univ)
    (u := fun i ↦ a.key i (g i)) (fun i _ ↦ a.placed i _)).mono
    (Finset.sup_le fun i _ ↦ Finset.le_sup i.property)

theorem turns_at (g : T → B) (i : T) : AgreesOn (a.turns g) (a.key i (g i)) (n i) :=
  Parallel.on_one (t := fun j : T ↦ n j) (u := fun j ↦ a.key j (g j))
    (fun j _ k _ h ↦ a.geo.separated j k (fun e ↦ h (Subtype.ext e)))
    (fun j _ ↦ (a.placed j _).mono (a.le _ j.property)) (Finset.mem_univ i)

theorem turns_shift (g x : T → B) :
    conjugate (a.turns g) (P.P (g⁻¹ * x)) = P.P x := by
  apply a.pattern.transport
  intro i
  rw [a.turns_at g i _ (localAlg_mono (a.le _ i.property) ((a.single i).mem _)),
    a.moves,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left]

theorem turns_carries (g : T → B) (s : S ⊆ T) :
    Carries (a.turns g) (S.sup n) (S.sup n) := by
  refine Carries.aggregate (n := n) (t := n) (A := S) ?_
  intro i hi X hX
  let j : T := ⟨i,s hi⟩
  rw [a.turns_at g j _ hX]
  exact ((a.placed j _).mono (a.le _ j.property)).ad_mem hX

theorem turns_agree {g h : T → B} (s : S ⊆ T)
    (e : ∀ i : T, (i : Site) ∈ S → g i = h i) :
    AgreesOn (a.turns g) (a.turns h) (S.sup n) := by
  refine AgreesOn.aggregate fun i hi X hX ↦ ?_
  let j : T := ⟨i,s hi⟩
  rw [a.turns_at g j _ hX,a.turns_at h j _ hX,e j hi]

theorem key_reset (i : T) (x : T → B) :
    conjugate (a.key i (x i)) (P.P (Function.update x i 1)) = P.P x := by
  apply a.pattern.transport
  intro j
  by_cases e : j = i
  · subst j
    rw [Function.update_self,a.moves,mul_one]
  rw [Function.update_of_ne e]
  have d := a.geo.separated i j (fun t ↦ e (Subtype.ext t.symm))
  exact (a.placed i _).fixes
    (Prod.disjoint_iff.mp (d.mono (a.le _ i.property) (a.le _ j.property))) ((a.single j).mem _)

end LabelArray

end Onsiteability
