import Onsiteability.ResetColumn

/-! # A selected ratio after resetting an arbitrary finite set of earlier labels -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A T S : Finset Site} {m n : Site → Region} {K : J → Region}
  {P : Resolution (T.sup m) (T → B)}
  {F : (T → B) → U} {u v w : U} {L r k : ℕ}

namespace LabelArray
variable (a : LabelArray n m T P)

theorem ratio_local (hu : IsEven u.val) {i : T} (si : (i : Site) ∈ S)
    (e : Carries u (n i) (S.sup n)) (b : B) :
    LocalEven (S.sup n) (a.ratio u i b) := by
  have k := (a.placed i b).mono (a.le _ i.property)
  rw [ratio,show u * act (a.key i b) u⁻¹ = act u (a.key i b) * (a.key i b)⁻¹ by
    simp only [act]; group]
  exact (e.act_even hu k).mul (k.mono (Finset.le_sup si)).inv

theorem ratio_trivial (hs : LocalEven (A.sup n) u) {i : T} (t : (i : Site) ∉ A) (b : B) :
    a.ratio u i b = 1 := by
  have d : Disjoint (n i) (A.sup n) := Finset.disjoint_sup_right.mpr fun j hj ↦
    a.geo.separated _ _ fun e ↦ t (e.symm ▸ hj)
  have c := ((a.placed i b).mono (a.le _ i.property)).commute hs.inv (Prod.disjoint_iff.mp d)
  rw [ratio,Pentagon.act_comm c,mul_inv_cancel]

def resetKeys (M : Finset T) (x : T → B) : T → B := fun i ↦ if i ∈ M then x i else 1
def rest (M : Finset T) (x : T → B) := (resetKeys M x)⁻¹ * x

omit [Fintype B] in
theorem rest_apply (M : Finset T) (x : T → B) (i : T) :
    rest M x i = if i ∈ M then 1 else x i := by
  by_cases h : i ∈ M <;> simp [rest,resetKeys,h]

omit [Fintype B] in
theorem rest_insert (M : Finset T) (x : T → B) (i : T) :
    back i (rest M x i) (rest M x) = rest (insert i M) x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [back,Function.update_self,inv_mul_cancel,rest_apply,ite_eq_left (Finset.mem_insert_self ..)]
  simp [back,rest_apply,h]

def toggle (u : U) (M : Finset T) (i : T) (x : T → B) :=
  a.test u i (rest M x i) (resetKeys M x)

theorem toggle_local (hu : IsEven u.val) {i : T} (si : (i : Site) ∈ S) (s : S ⊆ T)
    (e : Carries u (n i) (S.sup n)) (M : Finset T) (x : T → B) :
    LocalEven (S.sup n) (a.toggle u M i x) :=
  (a.turns_carries _ s).act_even (a.turns_local _).2 (a.ratio_local hu si e _)

theorem toggle_same (hu : IsEven u.val) {i : T} (si : (i : Site) ∈ S) (s : S ⊆ T)
    (e : Carries u (n i) (S.sup n)) (M : Finset T) {x y : T → B}
    (eq : ∀ j : T, (j : Site) ∈ S → x j = y j) :
    a.toggle u M i x = a.toggle u M i y := by
  have v : rest M x i = rest M y i := by rw [rest_apply,rest_apply,eq i si]
  have f : ∀ j : T, (j : Site) ∈ S → resetKeys M x j = resetKeys M y j :=
    fun j hj ↦ by rw [resetKeys,resetKeys,eq j hj]
  rw [toggle,toggle,v]
  exact Subtype.ext (a.turns_agree s f _ (a.ratio_local hu si e _).1)

theorem toggle_column (h : ColumnAction P K u F 0) (M : Finset T) (i : T) (x : T → B) :
    OnColumn (P.P x) (a.toggle u M i x) (F (rest M x) * (F (rest (insert i M) x))⁻¹) := by
  rw [← rest_insert]
  exact (a.test_columns h i (rest M x i) (resetKeys M x)).column x

end LabelArray

end Onsiteability
