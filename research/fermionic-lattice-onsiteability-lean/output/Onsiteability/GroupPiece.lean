import Onsiteability.GradedOrder

/-! # A component on any chosen block in its own fixed order -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {ι α β : Type} [Fintype ι] [Fintype β]

theorem group_order (e : α × β ≃ ι) (i : α) :
    ∃ l : List ι, (∀ z ∈ l, (e.symm z).1 ≠ i) ∧
      (Finset.univ : Finset ι).toList.Perm
        (((Finset.univ : Finset β).toList.map (fun j ↦ e (i,j))) ++ l) := by
  let k := (Finset.univ : Finset ι).toList
  let l := k.filter fun z ↦ decide ((e.symm z).1 ≠ i)
  let u := (Finset.univ : Finset β).toList.map fun j ↦ e (i,j)
  have left (z) : z ∈ u ↔ (e.symm z).1 = i := by
    unfold u
    rw [List.mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      rw [Equiv.symm_apply_apply]
    intro h
    exact ⟨(e.symm z).2,by simp,by rw [← h,Prod.mk.eta,Equiv.apply_symm_apply]⟩
  have right (z) : z ∈ l ↔ (e.symm z).1 ≠ i := by simp [l,k]
  have p : u.Nodup := (Finset.nodup_toList _).map
    (fun _ _ h ↦ congrArg Prod.snd (e.injective h))
  have r : (u++l).Nodup := by
    refine List.nodup_append.mpr ⟨p,(Finset.nodup_toList _).filter _,?_⟩
    intro x hx y hy t
    subst y
    exact (right x).mp hy ((left x).mp hx)
  refine ⟨l,fun z hz ↦ (right z).mp hz,?_⟩
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) r).mpr
  intro z
  rw [List.mem_append,left,right]
  simp
  exact Classical.em _

theorem Piece.group (e : α × β ≃ ι) (i : α) {A T : Region} {t : ι → Region}
    {x : ι → U} {a : ι → Bit} {u : U}
    (d : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (h : ∀ j, LocalDegree (t j) (x j) (a j))
    (left : ∀ j, t (e (i,j)) ≤ A) (right : ∀ i' j, i' ≠ i → t (e (i',j)) ≤ T)
    (p : ∃ s, u = phase s * Parallel.over Finset.univ x) :
    Piece A T u (Parallel.over Finset.univ (fun j ↦ x (e (i,j)))) (∏ j, a (e (i,j))) := by
  have g := LocalDegree.product (I := Finset.univ) (x := fun j ↦ x (e (i,j)))
    (a := fun j ↦ a (e (i,j))) (fun j _ ↦ (h _).mono (left j))
  obtain ⟨l,ext,order⟩ := group_order e i
  obtain ⟨s,rfl⟩ := p
  obtain ⟨z,m⟩ := Parallel.reorder d h order
  rw [List.map_append,List.prod_append,List.map_map] at m
  let b := Parallel.over Finset.univ fun j ↦ x (e (i,j))
  change Parallel.over Finset.univ x = phase z * (b * (l.map x).prod) at m
  have q : (l.map x).prod.val ∈ localAlg T := by
    refine list_mem fun j hj ↦ ?_
    have f := right _ (e.symm j).2 (ext j hj)
    rw [Prod.mk.eta,Equiv.apply_symm_apply] at f
    exact localAlg_mono f (h _).1
  refine ⟨g,?_⟩
  change (b⁻¹ * (phase s * Parallel.over Finset.univ x)).val ∈ localAlg T
  rw [m,← mul_assoc (phase s),← map_mul,← mul_assoc (phase _),
    (phase_central (s*z) b).eq,mul_assoc b,inv_mul_cancel_left]
  exact mul_mem (phase_local T _).1 q

end Onsiteability
