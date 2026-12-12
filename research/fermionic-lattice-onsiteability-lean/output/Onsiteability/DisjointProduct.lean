import Onsiteability.TileAction

/-! # Exact finite products of even operators on disjoint patches -/

noncomputable section
namespace Onsiteability
open scoped Classical

namespace Parallel
variable {ι : Type} {l : List ι} {C : Finset ι} {t : ι → Region} {u v : ι → U}

def over (C : Finset ι) (u : ι → U) := (C.toList.map u).prod

theorem local_list (h : ∀ i ∈ l, LocalEven (t i) (u i)) :
    LocalEven (l.toFinset.sup t) (l.map u).prod := by
  apply local_product
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (h i hi).mono (Finset.le_sup (List.mem_toFinset.mpr hi))

theorem local_over (h : ∀ i ∈ C, LocalEven (t i) (u i)) : LocalEven (C.sup t) (over C u) := by
  have g := local_list (l := C.toList) (fun i hi ↦ h i (Finset.mem_toList.mp hi))
  rw [Finset.toList_toFinset] at g
  exact g

theorem on_one_list (d : l.Pairwise fun i j ↦ Disjoint (t i) (t j))
    (h : ∀ i ∈ l, LocalEven (t i) (u i)) {j : ι} (hj : j ∈ l) :
    Cut.AgreesOn (l.map u).prod (u j) (t j) := by
  intro X hx
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨p,b⟩ := List.pairwise_cons.mp d
    have r (k) (hk : k ∈ l) := h k (List.mem_cons_of_mem i hk)
    rw [List.map_cons,List.prod_cons,conjugate_mul]
    rcases List.mem_cons.mp hj with e|m
    · subst i
      have a : Disjoint (t j) (l.toFinset.sup t) :=
        Finset.disjoint_sup_right.mpr fun k hk ↦ p k (List.mem_toFinset.mp hk)
      rw [(local_list r).fixes (Prod.disjoint_iff.mp a.symm) hx]
    rw [ih b r m]
    exact (h i (List.mem_cons_self ..)).fixes (Prod.disjoint_iff.mp (p j m)) ((r j m).ad_mem hx)

theorem disjoint_list (d : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (t i) (t j)) :
    C.toList.Pairwise fun i j ↦ Disjoint (t i) (t j) :=
  (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList C)).imp_of_mem fun {i j} hi hj ↦
    d i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj)

theorem on_one (d : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i ∈ C, LocalEven (t i) (u i)) {j : ι} (hj : j ∈ C) :
    Cut.AgreesOn (over C u) (u j) (t j) :=
  on_one_list (disjoint_list d) (fun i hi ↦ h i (Finset.mem_toList.mp hi)) (Finset.mem_toList.mpr hj)

theorem list_mul (d : l.Pairwise fun i j ↦ Disjoint (t i) (t j))
    (h : ∀ i ∈ l, LocalEven (t i) (u i)) (k : ∀ i ∈ l, LocalEven (t i) (v i)) :
    (l.map fun i ↦ u i * v i).prod = (l.map u).prod * (l.map v).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨p,b⟩ := List.pairwise_cons.mp d
    have r (j) (m : j ∈ l) := h j (List.mem_cons_of_mem i m)
    have a : Disjoint (t i) (l.toFinset.sup t) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ p j (List.mem_toFinset.mp hj)
    have c := (k i (List.mem_cons_self ..)).commute (local_list r) (Prod.disjoint_iff.mp a)
    simp only [List.map_cons,List.prod_cons,ih b r (fun j m ↦ k j (List.mem_cons_of_mem i m)),interchange c]

theorem mul (d : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i ∈ C, LocalEven (t i) (u i)) (k : ∀ i ∈ C, LocalEven (t i) (v i)) :
    over C (fun i ↦ u i * v i) = over C u * over C v :=
  list_mul (disjoint_list d) (fun i hi ↦ h i (Finset.mem_toList.mp hi))
    (fun i hi ↦ k i (Finset.mem_toList.mp hi))

theorem inv (d : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i ∈ C, LocalEven (t i) (u i)) : over C (fun i ↦ (u i)⁻¹) = (over C u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mul d (fun i hi ↦ (h i hi).inv) h]
  simp [over]

end Parallel
end Onsiteability
