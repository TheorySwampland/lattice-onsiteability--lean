import Onsiteability.CommonNet

/-! # A single even bosonic change of coordinates for the whole disk -/

noncomputable section
namespace Onsiteability.CommonDevice

variable {D : Disk} {d : Cut} {r R n : ℕ} {c : Cell}

/-- The coordinate change acts only on auxiliary bosons. The equalities
on all physical inputs also cover odd operators in the disk core. -/
theorem exchange_cut (hd : d.Valid D r) (hr : r ≤ R) (hn : 0 < n) (c : Cell) :
    ∃ w : U, BosonChange w ∧
      (∀ S : Finset Site, ∀ X ∈ localAlg (S.sup c.net), conjugate w X = X) ∧
      ∀ i ∈ D.outer r, Carries w (raw d D r n c i) ((outerCut D r n).net D R c i) ∧
        Carries w ((outerCut D r n).net D R c i) (raw d D r n c i) := by
  let l := fun i ↦ input r n (base d D r i) i
  let t := output r n
  have geo : Geometric (l ⊔ t) := fun x ↦ located x r n _
  obtain ⟨w,hw,hh,v⟩ := exchange_all (A := D.collar r) geo.separated
    (fun i _ ↦ exchange i (base_bound hd i) hn)
  have m (S : Finset Site) : (S.sup (l ⊔ t)).1 = ∅ := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S _ ih =>
      rw [Finset.sup_insert]
      change (∅ : Finset Address) ∪ (S.sup (l ⊔ t)).1 = ∅
      rw [ih,Finset.empty_union]
  have u : BosonChange w :=
    ⟨hh,((D.collar r).sup (l ⊔ t)).2,hw.mono ⟨(m _).le,le_rfl⟩⟩
  have hf (T : Finset Site) (X) (hx : X ∈ localAlg (T.sup c.net)) : conjugate w X = X :=
    hw.fixes (Prod.disjoint_iff.mp (Finset.disjoint_sup_left.mpr fun i _ ↦
      Finset.disjoint_sup_right.mpr fun j _ ↦ apart_physical i r n (base d D r i) c j)) hx
  refine ⟨w,u,hf,fun i hi ↦ ?_⟩
  have k : Carries w (c.net i) (c.net i) := Carries.fixed (by simpa using hf {i})
  rw [outer_net hr]
  by_cases h : i ∈ D.collar r
  · obtain ⟨f,b⟩ := carries i u (base_bound hd i) (v _ h).1 (v _ h).2
    rw [raw_belt h,ite_eq_left h]
    exact ⟨k.sup f,k.sup b⟩
  · rw [raw_core hd hi h,ite_eq_right h,sup_bot_eq]
    exact ⟨k,k⟩

theorem parity (hd : d.Valid D r) (hr : r ≤ R) (n : ℕ) (c : Cell) :
    (outerCut D r n).P D R c = regionParity ((D.outer r).sup (raw d D r n c)) := by
  have m (S : Finset Site) (h : S ⊆ D.outer r) :
      (S.sup (raw d D r n c)).1 = (S.sup ((outerCut D r n).net D R c)).1 := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S _ ih =>
      rw [Finset.sup_insert,Finset.sup_insert,Prod.fst_sup,Prod.fst_sup,
        mode_eq hd hr n c (h (Finset.mem_insert_self ..)),ih (fun _ hi ↦ h (Finset.mem_insert_of_mem hi))]
  change regionParity ((D.outer r).sup ((outerCut D r n).net D R c)) = _
  rw [regionParity,regionParity,m _ (Finset.Subset.refl _)]

end Onsiteability.CommonDevice
