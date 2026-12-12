import Onsiteability.BlockGeometry

/-!
# A single coherent schedule for a family of disjoint physical factors

The selected unitaries may depend on overlapping label windows. Only
the fixed-label physical supports have to be disjoint for reordering.
-/

noncomputable section
namespace Onsiteability
open SignWord

variable {I ι κ : Type} [Fintype I] [Fintype ι] [DecidableEq κ]
  {A : Region} {R : ι → Region} {L r : ℕ} {net : Site → Region} {S : Set Site}

theorem disjoint_order (l : List ι) (perm : l.Perm Finset.univ.toList)
    (v : ι → U) (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (h : ∀ i, LocalEven (R i) (v i)) :
    (l.map v).prod = Parallel.over Finset.univ v := by
  apply (perm.map v).prod_eq'
  rw [List.pairwise_map]
  refine List.pairwise_of_forall fun i j ↦ ?_
  by_cases t : i = j
  · subst j
    exact Commute.refl _
  exact (h i).commute (h j) (Prod.disjoint_iff.mp (d i j t))

theorem schedule_selection (keys : Finset κ) (key : ι → κ)
    (hk : ∀ i, key i ∈ keys) (hb : keys.card ≤ r)
    (supp : ι → Finset Site)
    (m : ∀ i, (supp i).Nonempty ∧ (supp i : Set Site) ⊆ S ∧ Small L r (supp i))
    (hd : ∀ i j, i ≠ j → key i = key j → Disjoint (supp i) (supp j))
    (p : Resolution A I) (u : ι → I → U)
    (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (h : ∀ i j, LocalEven (R i) (u i j))
    (s : ∀ i, R i ≤ (supp i).sup net)
    (c : ∀ i, p.preserves (u i)) (q : ∀ i, p.distinguishes (u i) ((supp i).sup net)) :
    ∃ C, ValidCircuit net S L r C ∧
      ∀ j, OnColumn (p.P j) (value C) (Parallel.over Finset.univ fun i ↦ u i j) := by
  let g := fun i ↦ (⟨supp i,Resolution.select (c i)⟩ : Gate)
  have hg (i) : (g i).Valid net S L r :=
    ⟨(m i).1,(m i).2.1,(m i).2.2,Resolution.select_local (c i)
      (fun j ↦ (h i j).mono (s i)) (q i)⟩
  refine ⟨schedule keys key g,schedule_valid keys key g hb hg hd,fun j ↦ ?_⟩
  have e := prod_column (v := fun i ↦ (g i).op) (w := fun i ↦ u i j)
    (scheduleOrder keys key) (fun i ↦ c i j j) (fun i ↦ Resolution.select_right (c i) j)
  rw [disjoint_order _ (order_perm keys key hk) _ d (fun i ↦ h i j)] at e
  rw [schedule_value]
  exact e

end Onsiteability
