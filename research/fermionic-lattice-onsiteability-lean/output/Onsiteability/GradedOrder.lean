import Onsiteability.ParityReduction

/-!
# Reorder homogeneous factors while retaining the scalar discrepancy

The coarse block will use its own fixed local order. No canonical
enumeration of an entire torus has to be invariant under translations.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {ι : Type} {R S : Region} {u v : U} {b : Bit}

theorem Piece.inv (h : Piece R S u v b) (d : Disjoint R S) :
    Piece R S u⁻¹ v⁻¹ b⁻¹ := by
  refine ⟨h.1.inv,?_⟩
  have a : ((v⁻¹*u)⁻¹).val ∈ localAlg S := star_mem h.2
  have t : act v ((v⁻¹*u)⁻¹) = (v⁻¹)⁻¹ * u⁻¹ := by unfold act; group
  rw [← t]
  exact (h.1.normalizes_external d).carries _ a

theorem LocalDegree.product {I : Finset ι} {x : ι → U} {a : ι → Bit}
    (h : ∀ i ∈ I, LocalDegree R (x i) (a i)) :
    LocalDegree R (Parallel.over I x) (∏ i ∈ I, a i) := by
  have g (l : List ι) (r : ∀ i ∈ l, LocalDegree R (x i) (a i)) :
      LocalDegree R (l.map x).prod (l.map a).prod := by
    induction l with
    | nil => exact LocalDegree.one R
    | cons i l ih =>
      exact (r i (List.mem_cons_self ..)).mul (ih fun j hj ↦ r j (List.mem_cons_of_mem _ hj))
  rw [← Finset.prod_map_toList]
  exact g _ (fun i hi ↦ h i (Finset.mem_toList.mp hi))

theorem Parallel.reorder {t : ι → Region} {x : ι → U} {a : ι → Bit} {l k : List ι}
    (d : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ i, LocalDegree (t i) (x i) (a i)) (e : l.Perm k) :
    ∃ z, (l.map x).prod = phase z * (k.map x).prod := by
  induction e with
  | nil => exact ⟨1,by simp⟩
  | cons i _ ih =>
    obtain ⟨z,t⟩ := ih
    exact ⟨z,by rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,t,
      ← mul_assoc,(phase_central z _).symm.eq,mul_assoc]⟩
  | swap i j l =>
    by_cases q : j = i
    · subst j
      exact ⟨1,by simp⟩
    have t := (h j).cross (h i) (d j i q)
    have p := congrArg (fun u ↦ u * x j) t
    simp only [act,inv_mul_cancel_right] at p
    refine ⟨crossingSign (a j) (a i),?_⟩
    simp only [List.map_cons,List.prod_cons]
    rw [← mul_assoc,p,mul_assoc,mul_assoc]
  | trans _ _ p q =>
    obtain ⟨z,u⟩ := p
    obtain ⟨w,v⟩ := q
    exact ⟨z*w,by rw [u,v,map_mul,mul_assoc]⟩

end Onsiteability
