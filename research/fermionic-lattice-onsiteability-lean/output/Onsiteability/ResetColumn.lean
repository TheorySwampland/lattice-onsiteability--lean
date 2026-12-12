import Onsiteability.LabelArray

/-! # A local change of one quantum control measures the full operator ratio -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A T S : Finset Site} {m n : Site → Region} {K : J → Region}
  {P : Resolution (T.sup m) (T → B)}
  {F : (T → B) → U} {u v w : U} {L r k : ℕ}

theorem ColumnAction.translate {I : Type} [Fintype I] {R : Region}
    {p : Resolution R I} {f : I → U} {b : I → J → F₂}
    (h : ColumnAction p K u f b) {y : I → I} (m : LocalEven R w)
    (e : ∀ i, conjugate w (p.P (y i)) = p.P i) :
    ColumnAction p K (act w u) (f ∘ y) (b ∘ y) := by
  refine ⟨h.sep,fun i ↦ h.physical (y i),fun i ↦ ?_⟩
  have a := (h.column (y i)).turn (e i)
  have q := m.commute (h.physical (y i)).localEven (Prod.disjoint_iff.mp h.sep.symm)
  rw [Pentagon.act_comm q] at a
  exact a

namespace LabelArray
variable (a : LabelArray n m T P)

def back (i : T) (b : B) (x : T → B) := Function.update x i (b⁻¹ * x i)

theorem key_back (i : T) (b : B) (x : T → B) :
    conjugate (a.key i b) (P.P (back i b x)) = P.P x := by
  apply a.pattern.transport
  intro j
  by_cases e : j = i
  · subst j
    rw [back,Function.update_self,a.moves,mul_inv_cancel_left]
  rw [back,Function.update_of_ne e]
  have d := a.geo.separated i j (fun t ↦ e (Subtype.ext t.symm))
  exact (a.placed i _).fixes
    (Prod.disjoint_iff.mp (d.mono (a.le _ i.property) (a.le _ j.property))) ((a.single j).mem _)

def ratio (u : U) (i : T) (b : B) := u * act (a.key i b) u⁻¹

theorem ratio_columns (h : ColumnAction P K u F 0) (i : T) (b : B) :
    ColumnAction P K (a.ratio u i b)
      (fun x ↦ F x * (F (back i b x))⁻¹) 0 := by
  have m := (a.placed i b).mono (Finset.le_sup i.property)
  have z := h.mul (h.inv.translate m (a.key_back i b))
  change ColumnAction P K (a.ratio u i b) _ (0+0) at z
  rwa [zero_add] at z

def test (u : U) (i : T) (b : B) (g : T → B) := act (a.turns g) (a.ratio u i b)

theorem test_columns (h : ColumnAction P K u F 0) (i : T) (b : B) (g : T → B) :
    ColumnAction P K (a.test u i b g)
      (fun x ↦ F (g⁻¹*x) * (F (back i b (g⁻¹*x)))⁻¹) 0 :=
  (a.ratio_columns h i b).translate (a.turns_local g) (a.turns_shift g)

theorem test_fixed (h : ColumnAction P K u F 0) (i : T) (b : B) (g : T → B) (x : T → B) :
    Commute (a.test u i b g).val (P.P x) :=
  ColumnGrade.stay ((a.test_columns h i b g).fixed x)

end LabelArray

end Onsiteability
