import Onsiteability.Frame
import Onsiteability.Index
import Onsiteability.Diagonal

/-!
# The actual ordered basis operators of the finite-ring test

Combine the two lists in operatorUnit into a single list of independent
registers. A fermion register has two states; a qudit has its specified
positive dimension. The hypotheses on the matrix units follow from the
canonical anticommutation relations and the spin action.
-/

noncomputable section
namespace Onsiteability

theorem mode_eq_car (x : Address) (a b : Bool) :
    modeUnit x a b = carUnit (create x) a b := by
  cases a <;> cases b
  · exact (eq_sub_of_add_eq' (by simpa using create_star_anticomm x x :
      create x * star (create x) + star (create x) * create x = 1)).symm
  all_goals rfl

theorem modeUnit_mul (x : Address) (a b c d : Bool) :
    modeUnit x a b * modeUnit x c d = if b = c then modeUnit x a d else 0 := by
  simp only [mode_eq_car]
  exact carUnit_mul (create_sq_zero x) (by simpa using create_star_anticomm x x) _ _ _ _

theorem modeUnit_star (x : Address) (a b : Bool) : star (modeUnit x a b) = modeUnit x b a := by
  rw [mode_eq_car,star_carUnit,mode_eq_car]

theorem modeUnit_even (x : Address) (a : Bool) : IsEven (modeUnit x a a) := by
  cases a <;> simp only [IsEven,modeUnit,occupied,map_sub,map_one,map_mul,
    map_star grade (create x),grade_create,star_neg,neg_mul_neg]

/-- An index in the disjoint union of the two lists defining operatorUnit. -/
abbrev Port (R : Region) := (↥R.1) ⊕ (↥R.2)

namespace Port
variable {R : Region}

def State : Port R → Type
  | .inl _ => Bool
  | .inr x => Fin (level x.val + 1)

instance stateFintype (i : Port R) : Fintype (State i) := by
  cases i <;> unfold State <;> infer_instance

instance stateDecidableEq (i : Port R) : DecidableEq (State i) := by
  cases i <;> unfold State <;> infer_instance

def support : Port R → Region
  | .inl x => ({x.val},∅)
  | .inr x => (∅,{x.val})

def E : (i : Port R) → State i → State i → Op
  | .inl x => modeUnit x.val
  | .inr x => spin x.val

theorem disjoint {i j : Port R} (hne : i ≠ j) : Disjoint (support i) (support j) := by
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      have he : x.val ≠ y.val := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
      simp [support,Prod.disjoint_iff,he]
    | inr y => simp [support,Prod.disjoint_iff]
  | inr x =>
    cases j with
    | inl y => simp [support,Prod.disjoint_iff]
    | inr y =>
      have he : x.val ≠ y.val := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      simp [support,Prod.disjoint_iff,he]

theorem E_mem (i : Port R) (a b : State i) : E i a b ∈ localAlg (support i) := by
  cases i with
  | inl x => exact modeUnit_mem (x := x.val) (by simp [support]) _ _
  | inr x => exact spin_mem (x := x.val) (by simp [support]) _ _

theorem E_even (i : Port R) (a : State i) : IsEven (E i a a) := by
  cases i with
  | inl x => exact modeUnit_even x.val a
  | inr x => exact grade_spin x.val a a

theorem E_star (i : Port R) (a b : State i) : star (E i a b) = E i b a := by
  cases i with
  | inl x => exact modeUnit_star x.val a b
  | inr x => exact star_spin x.val a b

theorem E_mul (i : Port R) (a b c d : State i) :
    E i a b * E i c d = if b = c then E i a d else 0 := by
  cases i with
  | inl x => exact modeUnit_mul x.val a b c d
  | inr x => exact Boson.matrixUnit_mul level Fock x.val a b c d

theorem E_total (i : Port R) : ∑ a, E i a a = 1 := by
  cases i with
  | inl x =>
    change ∑ a : Bool, modeUnit x.val a a = 1
    rw [Fintype.sum_bool]
    change occupied x.val + (1 - occupied x.val) = 1
    abel
  | inr x => exact Boson.matrixUnit_sum level Fock x.val

def frame (R : Region) : Frame (State (R := R)) where
  E := E
  left := fun i a b ↦ by rw [E_mul,ite_eq_left rfl]
  orth := fun i a b h ↦ by rw [E_mul,ite_eq_right h]
  source := fun i a b ↦ by rw [E_star,E_mul,ite_eq_left rfl]
  target := fun i a b ↦ by rw [E_star,E_mul,ite_eq_left rfl]
  total := E_total
  commute := fun i j h a b c ↦ commute_external (Prod.disjoint_iff.mp (disjoint h))
    (E_mem i a a) (E_even i a) (E_mem j b c)

def order (R : Region) : List (Port R) :=
  R.1.attach.toList.map Sum.inl ++ R.2.attach.toList.map Sum.inr

theorem nodup (R : Region) : (order R).Nodup := by
  refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
    (Finset.nodup_toList _).map Sum.inr_injective,?_⟩
  intro a ha b hb h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  cases h

theorem all (i : Port R) : i ∈ order R := by
  cases i <;> simp [order]

/-- The two ways of assembling the same occupation and spin labels. -/
def label (R : Region) : Label R ≃ ((i : Port R) → State i) where
  toFun a := fun i ↦ match i with
    | .inl x => a.1 x
    | .inr x => a.2 x
  invFun f := (fun i ↦ f (.inl i),fun i ↦ f (.inr i))
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

theorem word (a b : Label R) :
    (frame R).word (order R) (label R a) (label R b) = operatorUnit R a b := by
  rw [Frame.word,order,List.map_append,List.prod_append,List.map_map,List.map_map]
  rfl

end Port

theorem operatorUnit_source (R : Region) (a b : Label R) :
    star (operatorUnit R a b) * operatorUnit R a b = operatorUnit R b b := by
  simp only [← Port.word]
  exact Frame.source_word _ _ _ _ (Port.nodup R)

theorem operatorUnit_target (R : Region) (a b : Label R) :
    operatorUnit R a b * star (operatorUnit R a b) = operatorUnit R a a := by
  simp only [← Port.word]
  exact Frame.target_word _ _ _ _ (Port.nodup R)

theorem operatorUnit_row (R : Region) (a b : Label R) :
    operatorUnit R a a * operatorUnit R a b = operatorUnit R a b := by
  simp only [← Port.word]
  exact Frame.row_word _ _ _ _ (Port.nodup R)

theorem operatorUnit_col (R : Region) (a b : Label R) :
    operatorUnit R a b * operatorUnit R b b = operatorUnit R a b := by
  simp only [← Port.word]
  exact Frame.col_word _ _ _ _ (Port.nodup R)

theorem operatorUnit_star (R : Region) (a : Label R) :
    star (operatorUnit R a a) = operatorUnit R a a := by
  simp only [← Port.word]
  exact Frame.word_star _ _ _ (Port.nodup R)

theorem operatorUnit_orth {R : Region} {a b : Label R} (hne : a ≠ b) :
    operatorUnit R a a * operatorUnit R b b = 0 := by
  simp only [← Port.word]
  exact Frame.orth_word _ _ _ _ (Port.nodup R) Port.all ((Port.label R).injective.ne hne)

theorem operatorUnit_total (R : Region) : ∑ a, operatorUnit R a a = 1 := by
  classical
  simp only [← Port.word]
  rw [Equiv.sum_comp (Port.label R) (fun a ↦ (Port.frame R).word (Port.order R) a a)]
  exact Frame.total_word _ _ (Port.nodup R) Port.all (Port.label R (fun _ ↦ false,fun _ ↦ 0))

theorem operatorUnit_even (R : Region) (a : Label R) : IsEven (operatorUnit R a a) := by
  rw [← Port.word, Frame.word, IsEven, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  exact Port.E_even i (Port.label R a i)

/-- The diagonal entries really form a partition of the identity. -/
def occupationResolution (R : Region) : Resolution R (Label R) where
  P a := operatorUnit R a a
  mem a := operatorUnit_mem R a a
  even := operatorUnit_even R
  adj := operatorUnit_star R
  idem a := operatorUnit_row R a a
  orthogonal _ _ h := operatorUnit_orth h
  total := operatorUnit_total R

end Onsiteability
