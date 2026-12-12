import Onsiteability.CorrectionOrder
import Onsiteability.Select
import Onsiteability.Schedule

/-!
# Realization of a corrected word by local controlled gates

The linear order is the order of the colored schedule itself. All signs
are evaluated before passing to the operator sum over a sector. The depth
bound is the number of colors and is independent of the number of gates.
-/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture

variable {ι κ : Type} [Fintype ι] [DecidableEq κ]
  (keys : Finset κ) (key : ι → κ)

/-- The enumeration actually used when multiplying the scheduled gates. -/
def scheduleOrder : List ι :=
  keys.toList.flatMap (fun k ↦ (Finset.univ.filter fun i ↦ key i = k).toList)

theorem order_nodup : (scheduleOrder keys key).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ ↦ Finset.nodup_toList _,?_⟩
  apply (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList keys)).imp
  intro a b h i hi hj
  exact h (((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2).symm.trans
    (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2)

theorem order_perm (hk : ∀ i, key i ∈ keys) :
    (scheduleOrder keys key).Perm Finset.univ.toList := by
  refine (List.perm_ext_iff_of_nodup (order_nodup keys key) (Finset.nodup_toList _)).mpr ?_
  intro i
  simp only [scheduleOrder,List.mem_flatMap,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,
    true_and,iff_true]
  exact ⟨_,hk i,rfl⟩

theorem schedule_value (g : ι → Gate) :
    value (schedule keys key g) = ((scheduleOrder keys key).map fun i ↦ (g i).op).prod := by
  unfold value schedule scheduleOrder
  generalize keys.toList = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,ih]
    rw [layerValue,List.map_map]
    rfl

omit [Fintype ι] in
theorem prod_column {P : Op} {v w : ι → U} (l : List ι)
    (hc : ∀ i, Commute (w i).val P) (he : ∀ i, OnColumn P (v i) (w i)) :
    OnColumn P (l.map v).prod (l.map w).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hn : Commute (l.map w).prod.val P := by
      have hp (q : List ι) : Commute (q.map w).prod.val P := by
        induction q with
        | nil => exact Commute.one_left _
        | cons j q hj => exact (hc j).mul_left hj
      exact hp l
    exact (ih.left (v i)).trans ((he i).right _ hn)

variable {I : Type} [Fintype I] {R : Region} {n : Site → Region} {S : Set Site}
  {L r : ℕ} [DecidableEq ι] {K : Form ι} {u : ι → U}

/-- A single circuit with the required operator on every input sector. -/
theorem schedule_word (hk : ∀ i, key i ∈ keys) (hb : keys.card ≤ r)
    (supp : ι → Finset Site)
    (hv : ∀ i, Gate.Valid ⟨supp i,u i⟩ n S L r)
    (hd : ∀ i j, i ≠ j → key i = key j → Disjoint (supp i) (supp j))
    (h : Relations K u) (p : Resolution R I) (a : I → ι → F₂)
    (hc : ∀ i j, Commute (u i).val (p.P j))
    (ht : ∀ l i, p.distinguishes (fun j ↦ corrected K u l i (a j)) ((supp i).sup n)) :
    ∃ C, ValidCircuit n S L r C ∧ ∀ j, OnColumn (p.P j) (value C) (product K u (a j)) := by
  let l := scheduleOrder keys key
  have hm (i) : p.preserves (fun j ↦ corrected K u l i (a j)) :=
    fun j k ↦ corrected_commute K u (hc i k) _ _
  let g (i : ι) : Gate := ⟨supp i,Resolution.select (hm i)⟩
  have hg (i) : (g i).Valid n S L r := by
    obtain ⟨hn,hs,hw,ho⟩ := hv i
    exact ⟨hn,hs,hw,Resolution.select_local (hm i) (fun _ ↦ corrected_local K u ho _ _) (ht l i)⟩
  refine ⟨schedule keys key g,schedule_valid keys key g hb hg hd,fun j ↦ ?_⟩
  have hp := prod_column (v := fun i ↦ (g i).op) (w := fun i ↦ corrected K u l i (a j))
    l (fun i ↦ corrected_commute K u (hc i j) l _) (fun i ↦ Resolution.select_right (hm i) j)
  rw [corrected_prod K u (order_nodup keys key),h.perm (order_perm keys key hk)] at hp
  rw [schedule_value]
  exact hp

end Onsiteability
