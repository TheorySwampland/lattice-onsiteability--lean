import Onsiteability.PhysicalScore

/-! # The exact inside and outside onsite products and the graded defect -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {n t : Site → Region} {A T : Finset Site} {Z : G → U} {Y : B → U}
  {V V' : G →* U} {w a : U} {R S : Region} {L r j k l m : ℕ} {b : Blocking L}
  {f : Family G} {D : Disk} {U₀ : Site → G →* U} {W : Circuit} {I : Arc}
  {P H Q : B → B → U}

theorem Registers.split [Fintype B] {p : ∀ i, Resolution (n i) B}
    (h : Registers e n T p U₀ Z) (sub : A ⊆ T) :
    ∃ V V' : G →* U, Onsite e (A.sup n) V ∧ Onsite e ((T \ A).sup n) V' ∧
      (∀ g, Implemented n A 0 1 (V g)) ∧ (∀ g, AgreesOn (V g) (Z g) (A.sup n)) ∧
      ∀ g, Z g = V g * V' g := by
  obtain ⟨V,m,v,q,e⟩ := h.select sub
  obtain ⟨V',m',_,_,e'⟩ := h.select (Finset.sdiff_subset (s := T) (t := A))
  refine ⟨V,V',m,m',v,q,fun g ↦ ?_⟩
  have hn : (A.toList ++ (T \ A).toList).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro i hi j hj a
    subst j
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2 (Finset.mem_toList.mp hi)
  have perm : T.toList.Perm (A.toList ++ (T \ A).toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn).mpr fun i ↦ ?_
    simp only [Finset.mem_toList,List.mem_append,Finset.mem_sdiff]
    exact ⟨fun t ↦ or_iff_not_imp_left.mpr fun a ↦ ⟨t,a⟩,
      fun z ↦ z.elim (fun a ↦ sub a) And.left⟩
  let u := fun i ↦ U₀ i g
  have comm : (T.toList.map u).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply (Parallel.disjoint_list (C := T) (fun i _ j _ ↦ h.sep i j)).imp_of_mem
    intro i j x y d
    exact ((h.sites i (Finset.mem_toList.mp x)).1 g).commute
      ((h.sites j (Finset.mem_toList.mp y)).1 g) (Prod.disjoint_iff.mp d)
  rw [h.product,e,e']
  change (T.toList.map u).prod = _
  rw [(perm.map u).prod_eq' comm,List.map_append,List.prod_append]
  rfl

theorem Face.packed_defect (v : Onsite e R V)
    (ag : ∀ g, AgreesOn (V g) (act w (Z g)) R)
    (loc : ∀ g, LocalEven R (act w (Y g))) (s : Section e) (g h : B) :
    defect s (regionParity R) (fun b ↦ act w (Y b) * V (lift s b)) g h =
      act w (residueDefect (Z ∘ lift s) Y g h) := by
  have e : act (V (lift s g)) (act w (Y h)) = act (act w (Z (lift s g))) (act w (Y h)) :=
    Subtype.ext (ag _ _ (loc h).1)
  have q := defect_lift s V g h
  rw [v.2] at q
  change defect s (regionParity R) (fun b ↦ act w (Y b) * (V ∘ lift s) b) g h = _
  rw [defect_change s _ (V ∘ lift s) (fun b ↦ act w (Y b))
    (fun b ↦ (loc b).commutes_parity),q,mul_one,Function.comp_apply,e,← Pentagon.act_interchange]
  simp only [residueDefect,Function.comp_apply,act_mul,Pentagon.act_inv]

end Onsiteability
