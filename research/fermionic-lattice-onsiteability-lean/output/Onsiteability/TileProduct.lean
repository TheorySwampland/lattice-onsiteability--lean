import Onsiteability.UnchangedControls

/-! # Exact phase of each transported onsite reference product -/

noncomputable section
namespace Onsiteability.Face.Reset
open Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {w : U} {i : Grid M} {o : Grid N} {c : Cell}

theorem image_product {A : Finset Site} {p : Site → Site}
    {v : Site → U} (t : Site → U) (w : U) (m : Set.InjOn p A)
    (h : ∀ x ∈ A, v (p x) = act w (t x))
    (k : ∀ i ∈ A.image p, ∀ j ∈ A.image p, i ≠ j → Commute (v i) (v j)) :
    Parallel.over (A.image p) v = act w (Parallel.over A t) := by
  have y : (A.image p).toList.Perm (A.toList.map p) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList A).map_on (fun _ hx _ hy ↦ m (Finset.mem_toList.mp hx)
        (Finset.mem_toList.mp hy)))).mpr (fun _ ↦ by simp)
  have b : ((A.image p).toList.map v).Pairwise Commute := List.pairwise_map.mpr
    ((List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
      fun {_ _} hi hj ↦ k _ (Finset.mem_toList.mp hi) _ (Finset.mem_toList.mp hj))
  rw [Parallel.over,(y.map v).prod_eq' b,List.map_map]
  change _ = MulAut.conj w (A.toList.map t).prod
  rw [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun _ hx ↦ h _ (Finset.mem_toList.mp hx))

variable (P : Mesh s f D j r k m pn v R X M)

theorem tile_ref (i : Grid M) (g : G) :
    P.P i g = act (P.W i) (onsiteProduct (square n).toList R g) := by
  rw [(P.ref_tile i).2.1]
  refine image_product (v := fun x ↦ P.ref x g) (fun x ↦ R x g) (P.W i)
    (place_inj i P.sub) (fun x hx ↦ ?_) (fun x hx y hy a ↦ ?_)
  · rw [(P.placement i x hx).2]
    rfl
  exact ((P.data.2.1 x (tile_sub pn P.positive i hx)).1.1 g).commute
    ((P.data.2.1 y (tile_sub pn P.positive i hy)).1.1 g)
    (Prod.disjoint_iff.mp ((geo f.cell D).separated x y a))

include P in
theorem template_ref (g : G) :
    (onsiteProduct (square n).toList R g).val ∈ localAlg ((square n).sup (enlarged f.cell D)) := by
  have h := ((P.ref_tile P.start).1.1 g).1
  rw [tile_ref] at h
  have m := (P.source P.start).2.2.1 _ h
  rwa [act_val,← conjugate_mul,inv_mul_cancel,conjugate_one] at m

end Onsiteability.Face.Reset
