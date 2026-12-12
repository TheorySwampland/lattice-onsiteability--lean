import Onsiteability.WordTransport

/-! # Exact removal of the common exterior in a disjoint layer -/

noncomputable section
namespace Onsiteability.Parallel
open scoped Classical

variable {ι κ τ : Type} {C : Finset ι} {D : Finset κ} {u x : ι → U} {v y : κ → U}
  {l : List ι} {w A B : U} {s : τ → ι} {t : τ → κ} {k : List τ}

theorem take_first (h : l.Nodup) (m : ∀ i ∈ l, i ∈ C)
    (a : ∀ i ∈ C, ∀ j ∈ C, Commute (u i) (u j)) :
    over C u = (l.map u).prod * ((C.toList.filter fun i ↦ i ∉ l).map u).prod := by
  let r := C.toList.filter fun i ↦ i ∉ l
  have n : (l ++ r).Nodup := List.nodup_append.mpr
    ⟨h,(Finset.nodup_toList _).filter _,fun i hi j hj e ↦
      (of_decide_eq_true (List.mem_filter.mp hj).2) (e ▸ hi)⟩
  have p : C.toList.Perm (l ++ r) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) n).mpr fun i ↦ ?_
    by_cases g : i ∈ l
    · simp [g,m i g]
    simp [r,g]
  have c : (C.toList.map u).Pairwise Commute :=
    List.pairwise_map.mpr ((List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
      fun {_ _} hi hj _ ↦ a _ (Finset.mem_toList.mp hi) _ (Finset.mem_toList.mp hj))
  rw [over,(p.map u).prod_eq' c,List.map_append,List.prod_append]

theorem trim (h : l.Nodup) (m : ∀ i ∈ l, i ∈ C)
    (a : ∀ i ∈ C, ∀ j ∈ C, Commute (u i) (u j))
    (b : ∀ i ∈ C, ∀ j ∈ C, Commute (x i) (x j))
    (r : ∀ i ∈ C, i ∉ l → u i = x i ∧ Commute (u i) A) :
    over C u * A * (over C x)⁻¹ = (l.map u).prod * A * (l.map x).prod⁻¹ := by
  let z := C.toList.filter (fun i ↦ i ∉ l)
  have k (i) (hi : i ∈ z) := r i (Finset.mem_toList.mp (List.mem_filter.mp hi).1)
    (of_decide_eq_true (List.mem_filter.mp hi).2)
  have e : z.map x = z.map u := List.map_congr_left fun i hi ↦ (k i hi).1.symm
  have g : Commute (z.map u).prod A := by
    apply Commute.list_prod_left
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (k i hi).2
  rw [take_first h m a,take_first h m b,e,mul_inv_rev,mul_assoc _ _ A,g.eq]
  group

theorem move_list (a : ∀ i ∈ k, act w (u (s i)) = v (t i)) :
    act w ((k.map s).map u).prod = ((k.map t).map v).prod := by
  change MulAut.conj w _ = _
  rw [map_list_prod,List.map_map,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i hi ↦ a i hi)

theorem in_list {R : Region} (h : ∀ i ∈ l, LocalEven R (u i)) :
    LocalEven R (l.map u).prod := by
  apply local_product
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact h i hi

end Onsiteability.Parallel
