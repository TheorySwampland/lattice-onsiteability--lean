import Onsiteability.FacePadding

/-! # Combine disjoint equal-depth circuits layer by layer -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {t : Site → Region} {L r k : ℕ} {a b : Layer} {C D : Circuit}
  {A B : Finset Site}

theorem ValidLayer.side_by_side (h : ValidLayer t A L r a) (v : ValidLayer t B L r b)
    (d : Disjoint A B) : ValidLayer t (↑(A ∪ B : Finset Site)) L r (a ++ b) := by
  have x : ValidLayer t (↑(A ∪ B : Finset Site)) L r a :=
    h.enlarge (Finset.coe_subset.mpr Finset.subset_union_left)
  have y : ValidLayer t (↑(A ∪ B : Finset Site)) L r b :=
    v.enlarge (Finset.coe_subset.mpr Finset.subset_union_right)
  refine ⟨List.pairwise_append.mpr ⟨h.1,v.1,fun i hi j hj ↦ ?_⟩,fun g hg ↦
    (List.mem_append.mp hg).elim (x.2 g) (y.2 g)⟩
  exact d.mono (Finset.coe_subset.mp (h.2 i hi).2.1) (Finset.coe_subset.mp (v.2 j hj).2.1)

theorem ValidCircuit.side_by_side (g : Separated t) (d : Disjoint A B)
    (h : ValidCircuit t A L r C) (v : ValidCircuit t B L r D) (sz : C.length = D.length) :
    ∃ E : Circuit, E.length = C.length ∧ ValidCircuit t (↑(A ∪ B : Finset Site)) L r E ∧
      value E = value C * value D := by
  induction C generalizing D with
  | nil =>
    have : D = [] := List.length_eq_zero_iff.mp sz.symm
    subst D
    exact ⟨[],rfl,⟨Nat.zero_le _,by simp⟩,(one_mul _).symm⟩
  | cons a C ih =>
    cases D with
    | nil => simp at sz
    | cons b D =>
      have x : ValidCircuit t A L r C := ⟨le_trans (by simp) h.1,fun _ m ↦ h.2 _ (List.mem_cons_of_mem _ m)⟩
      have y : ValidCircuit t B L r D := ⟨le_trans (by simp) v.1,fun _ m ↦ v.2 _ (List.mem_cons_of_mem _ m)⟩
      have u := h.2 a (List.mem_cons_self ..)
      have w := v.2 b (List.mem_cons_self ..)
      obtain ⟨E,e,t',q⟩ := ih x y (by simpa using sz)
      refine ⟨(a++b)::E,by simp [e],⟨by simpa only [List.length_cons,e] using h.1,?_⟩,?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl|m
        · exact u.side_by_side w d
        exact t'.2 l m
      have eq : layerValue (a++b) = layerValue a * layerValue b := by simp [layerValue]
      change layerValue (a++b) * value E = (layerValue a * value C) * (layerValue b * value D)
      rw [eq,q,interchange (w.local_value.commute x.local_value (g.on_sets d.symm))]

namespace Parallel
variable {ι : Type} {S : ι → Finset Site} {u : ι → U}

theorem circuit_list (g : Separated t) (le : k ≤ r) {l : List ι}
    (d : l.Pairwise fun i j ↦ Disjoint (S i) (S j))
    (v : ∀ i ∈ l, ∃ C : Circuit, C.length = k ∧ ValidCircuit t (S i) L r C ∧ value C = u i) :
    ∃ C : Circuit, C.length = k ∧ ValidCircuit t (↑(l.toFinset.biUnion S)) L r C ∧
      value C = (l.map u).prod := by
  induction l with
  | nil =>
    refine ⟨List.replicate k [],by simp,⟨by simpa using le,?_⟩,?_⟩
    · intro a ha
      have e := List.eq_of_mem_replicate ha
      subst a
      simp [ValidLayer]
    simp [value,layerValue]
  | cons i l ih =>
    obtain ⟨p,h⟩ := List.pairwise_cons.mp d
    obtain ⟨C,m,b,x⟩ := v i (List.mem_cons_self ..)
    obtain ⟨D,y,a,z⟩ := ih h (fun j hj ↦ v j (List.mem_cons_of_mem _ hj))
    have sep : Disjoint (S i) (l.toFinset.biUnion S) := by
      refine Finset.disjoint_left.mpr fun w hw t ↦ ?_
      obtain ⟨j,hj,m'⟩ := Finset.mem_biUnion.mp t
      exact Finset.disjoint_left.mp (p j (List.mem_toFinset.mp hj)) hw m'
    obtain ⟨E,e,f,q⟩ := ValidCircuit.side_by_side g sep b a (m.trans y.symm)
    rw [List.toFinset_cons,Finset.biUnion_insert]
    exact ⟨E,e.trans m,f,by rw [q,x,z,List.map_cons,List.prod_cons]⟩

theorem circuit (g : Separated t) (le : k ≤ r) {I : Finset ι}
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (v : ∀ i ∈ I, ∃ C : Circuit, C.length = k ∧ ValidCircuit t (S i) L r C ∧ value C = u i) :
    ∃ C : Circuit, C.length = k ∧ ValidCircuit t (↑(I.biUnion S)) L r C ∧ value C = over I u := by
  have p := (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList I)).imp_of_mem
    (fun {i j} hi hj ↦ d i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj))
  simpa only [Finset.toList_toFinset,over] using
    circuit_list g le p (fun i hi ↦ v i (Finset.mem_toList.mp hi))

end Parallel
end Onsiteability
