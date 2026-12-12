import Onsiteability.ResetGate

/-! # Select a reset by the labels in the propagation neighborhood -/

noncomputable section
namespace Onsiteability.LabelArray
open SignWord Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A T S : Finset Site} {m n : Site → Region} {K : J → Region}
  {P : Resolution (T.sup m) (T → B)}
  {F : (T → B) → U} {u v w : U} {L r k : ℕ}

variable (a : LabelArray n m T P)

def jump (F : (T → B) → U) (M : Finset T) (i : T) (x : T → B) :=
  F (rest M x) * (F (rest (insert i M) x))⁻¹

include a in
theorem step (h : ColumnAction P K u F 0) (hu : IsEven u.val) {i : T}
    (si : (i : Site) ∈ S) (s : S ⊆ T) (e : Carries u (n i) (S.sup n))
    (M : Finset T) :
    ∃ v, LocalEven (S.sup n) v ∧ ColumnAction P K v (jump F M i) 0 ∧
      ∀ A : Finset Site, LocalEven (A.sup n) u → (i : Site) ∉ A → v = 1 := by
  have y : P.preserves (a.toggle u M i) := fun x j ↦ a.test_fixed h i _ _ j
  have t : P.distinguishes (a.toggle u M i) (S.sup n) := by
    intro x z ne
    have l : ∃ j : T, (j : Site) ∈ S ∧ x j ≠ z j := by
      by_contra! f
      exact ne (a.toggle_same hu si s e M f)
    obtain ⟨j,hj,b⟩ := l
    obtain ⟨Z,m',b'⟩ := a.pattern.distinguish x z j b
    exact ⟨Z,localAlg_mono (Finset.le_sup_of_le hj (a.le j j.property)) m',b'⟩
  refine ⟨Resolution.select y,Resolution.select_local y (a.toggle_local hu si s e M) t,
    ⟨h.sep,fun x ↦ ?_,fun x ↦ (Resolution.select_right y x).trans (a.toggle_column h M i x)⟩,
    fun A f d ↦ ?_⟩
  · have q := (h.physical (rest M x)).mul (h.physical (rest (insert i M) x)).inv
    simpa only [jump,Pi.zero_apply,zero_add] using q
  apply Subtype.ext
  apply P.ext_right
  intro x
  have v := Resolution.select_right y x
  rw [toggle,test,a.ratio_trivial f d,act_one] at v
  exact v

def prior (l : List T) (i : T) : Finset T := (l.takeWhile (fun j ↦ j != i)).toFinset

theorem prior_head (i : T) (l : List T) : prior (i::l) i = ∅ := by simp [prior]

theorem prior_tail {i j : T} (l : List T) (d : i ≠ j) :
    prior (i::l) j = insert i (prior l j) := by simp [prior,d]

omit [Fintype B] in
theorem rest_all (x : T → B) : rest Finset.univ x = 1 := by
  funext i
  simp [rest_apply]

omit [Fintype B] in
theorem rest_none (x : T → B) : rest ∅ x = x := by
  funext i
  simp [rest_apply]

end Onsiteability.LabelArray
