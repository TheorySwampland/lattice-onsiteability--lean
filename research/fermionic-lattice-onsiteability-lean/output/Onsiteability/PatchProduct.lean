import Onsiteability.QuantumReduction

/-! # From the tile product to the site product with no residual phase -/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem Parallel.over_partition {ι κ : Type} [DecidableEq κ] {A : Finset ι} {B : Finset κ}
    {patch : ι → Finset κ} {t : κ → Region} {u : κ → U}
    (p : A.biUnion patch = B) (d : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (patch i) (patch j))
    (s : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (t i) (t j)) (h : ∀ i ∈ B, LocalEven (t i) (u i)) :
    over A (fun i ↦ over (patch i) u) = over B u := by
  let k := fun i ↦ (patch i).toList
  have n : (A.toList.flatMap k).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ ↦ Finset.nodup_toList _,?_⟩
    apply (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList A)).imp_of_mem
    intro i j hi hj b a e f
    exact Finset.disjoint_left.mp (d i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) b)
      (Finset.mem_toList.mp e) (Finset.mem_toList.mp f)
  have e : B.toList.Perm (A.toList.flatMap k) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) n).mpr fun i ↦ ?_
    rw [← p]
    simp only [k,List.mem_flatMap,Finset.mem_toList,Finset.mem_biUnion]
  have c : (B.toList.map u).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply (disjoint_list s).imp_of_mem
    intro i j hi hj z
    exact (h i (Finset.mem_toList.mp hi)).commute (h j (Finset.mem_toList.mp hj)) (Prod.disjoint_iff.mp z)
  refine Eq.trans ?_ ((e.map u).prod_eq' c).symm
  unfold over
  generalize A.toList = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih]
    rfl

namespace Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

theorem Mesh.ref_product (S : Mesh s f D j r k m pn v R X M) (g : G) :
    S.T g = onsiteProduct (torus (2*n*M)).toList S.ref g := by
  rw [(S.ref_all g).1]
  simp_rw [fun i ↦ (S.ref_tile i).2.1 g]
  exact Parallel.over_partition (tiled pn S.positive) (fun _ _ _ _ h ↦ tiled_apart pn h)
    (fun i _ k _ ↦ (geo f.cell D).separated i k) (fun i a ↦ ((S.data.2.1 i a).1.1 g))

end Face
end Onsiteability
