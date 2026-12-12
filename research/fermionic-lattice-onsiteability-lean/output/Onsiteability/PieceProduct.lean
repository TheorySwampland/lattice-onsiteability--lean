import Onsiteability.PieceChoice

/-!
# Simultaneous graded factorization on a finite family

Take the product in the given finite-set order. The components
are allowed to anticommute. Its phase is asserted only globally.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {ι : Type} {R S : Region} {u v : U} {x : ι → U} {l : List ι}
  {t : ι → Region} {I : Finset ι} {a : ι → Bit}

theorem Cut.AgreesOn.family (h : ∀ i ∈ I, AgreesOn u v (t i)) : AgreesOn u v (I.sup t) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact agree_all (n := fun _ ↦ ⊥) (l := []) (by simp)
  | @insert i I _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

namespace Piece

theorem list_mem (h : ∀ i ∈ l, (x i).val ∈ localAlg R) : (l.map x).prod.val ∈ localAlg R := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih =>
    exact mul_mem (h i (List.mem_cons_self ..)) (ih fun j hj ↦ h j (List.mem_cons_of_mem i hj))

theorem list_at {i : ι} {b : Bit} (d : Disjoint R S) (p : l.Nodup) (m : i ∈ l)
    (h : LocalDegree R (x i) b) (k : ∀ j ∈ l, j ≠ i → (x j).val ∈ localAlg S) :
    Piece R S (l.map x).prod (x i) b := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    obtain ⟨z,n⟩ := List.nodup_cons.mp p
    have r (q) (hq : q ∈ l) := k q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨h,?_⟩
      rw [inv_mul_cancel_left]
      exact list_mem fun q hq ↦ r q hq fun e ↦ z (e ▸ hq)
    have e : j ≠ i := fun e ↦ z (e.symm ▸ m)
    have w := (away R (k j (List.mem_cons_self ..) e)).mul (ih n m r) d
    rwa [one_mul,one_mul] at w

def outside (t : ι → Region) (I : Finset ι) (i : ι) := (I.erase i).sup t

theorem split {i : ι} (hi : i ∈ I) :
    t i ⊔ outside t I i = I.sup t := by
  rw [outside,← Finset.sup_insert,Finset.insert_erase hi]

theorem disjoint (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j)) {i : ι} (hi : i ∈ I) :
    Disjoint (t i) (outside t I i) :=
  Finset.disjoint_sup_right.mpr fun _ hj ↦
    d _ hi _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm

theorem prod_at (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i ∈ I, LocalDegree (t i) (x i) (a i)) {i : ι} (hi : i ∈ I) :
    Piece (t i) (outside t I i) (Parallel.over I x) (x i) (a i) := by
  refine list_at (disjoint d hi) (Finset.nodup_toList I) (Finset.mem_toList.mpr hi) (h _ hi) ?_
  intro j hj ne
  have m := Finset.mem_toList.mp hj
  exact localAlg_mono (Finset.le_sup (Finset.mem_erase.mpr ⟨ne,m⟩)) (h _ m).1

theorem product (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j))
    (l : LocalEven (I.sup t) u) (h : ∀ i ∈ I, Piece (t i) (outside t I i) u (x i) (a i)) :
    (∏ i ∈ I, a i) = 1 ∧ ∃! z : Phase, u = phase z * Parallel.over I x := by
  have p := EndDegree.union d (a := a) fun i hi ↦ (h i hi).degree (disjoint d hi)
  have q := p.unique (EndDegree.even l)
  have m (i) (hi : i ∈ I) := prod_at d (a := a) (x := x) (fun j hj ↦ (h j hj).1) hi
  have e := EndDegree.union d (a := a) fun i hi ↦ (m i hi).degree (disjoint d hi)
  rw [q] at e
  have y : LocalDegree (I.sup t) (Parallel.over I x) 1 := by
    refine ⟨list_mem ?_,e⟩
    intro i hi
    have b := Finset.mem_toList.mp hi
    exact localAlg_mono (Finset.le_sup b) (h i b).1.1
  refine ⟨q,(LocalDegree.even l).scalar_difference y (Cut.AgreesOn.family fun i hi X hx ↦ ?_)⟩
  have f := (h i hi).corrected (disjoint d hi) (by rw [split hi]; exact l)
  have g := (m i hi).corrected (disjoint d hi) (by rw [split hi]; exact y.isEven)
  exact (f _ hx).trans (g _ hx).symm

def unitary (R : Region) (u : U) := (read R u).1

def degreeAt (R : Region) (u : U) := (read R u).2

def Factors (t : ι → Region) (I : Finset ι) (u : U) : Prop :=
  let x := fun i ↦ unitary (t i) u
  let b := fun i ↦ degreeAt (t i) u
  (∀ i ∈ I, Piece (t i) (outside t I i) u (x i) (b i) ∧
    EndDegree (t i) u (b i) ∧
    Cut.AgreesOn u (x i * parityPower (regionParity (t i)) (b i)) (t i)) ∧
  (∏ i ∈ I, b i) = 1 ∧ ∃! z : Phase, u = phase z * Parallel.over I x

theorem factor (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (t i) (t j))
    (l : LocalEven (I.sup t) u) (h : ∀ i ∈ I, Cut.Normalizes u (t i)) :
    Factors t I u := by
  have s (i) (hi : i ∈ I) : LocalEven (t i ⊔ outside t I i) u := by rw [split hi]; exact l
  have a (i) (hi : i ∈ I) := selected (h i hi) (disjoint d hi) (s i hi)
  exact ⟨fun i hi ↦ ⟨a i hi,(a i hi).degree (disjoint d hi),
    (a i hi).corrected (disjoint d hi) (s i hi)⟩,
    product d l (x := fun i ↦ unitary (t i) u) (a := fun i ↦ degreeAt (t i) u) a⟩

end Piece
end Onsiteability
