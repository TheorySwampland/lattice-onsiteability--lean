import Onsiteability.DefectSpread

/-!
# Changing the common bound without activating dormant devices

Keep exactly the old devices on the old belt. At every newly active
site the initial padding is empty. This makes the inclusion of the old
disk algebra literal before the new modes are supplied.
-/

noncomputable section
namespace Onsiteability

variable {D : Disk} {r R : ℕ} {d : Cut}

theorem Disk.Large.lower (h : D.Large R) (hr : r ≤ R) : D.Large r := by
  unfold Large buffer at *
  refine le_trans ?_ h
  gcongr

theorem Disk.core_antitone (hr : r ≤ R) : D.core R ⊆ D.core r :=
  D.mono (neg_le_neg (by exact_mod_cast hr))

theorem Disk.collar_mono (hr : r ≤ R) : D.collar r ⊆ D.collar R :=
  Finset.sdiff_subset_sdiff (D.mono (by exact_mod_cast hr)) (core_antitone hr)

theorem Cut.belt_mono (hr : r ≤ R) : d.belt D r ⊆ d.belt D R :=
  Finset.inter_subset_inter (Finset.Subset.refl _) (Disk.collar_mono hr)

theorem Cut.inner_subset (h : d.Valid D r) (hr : r+6 ≤ R) : innerBand D r ⊆ d.belt D R := by
  intro x hx
  exact Finset.mem_inter.mpr ⟨h.1 (Finset.mem_sdiff.mp hx).1,
    Disk.collar_mono hr (d.wide_sub D r (Finset.mem_union_right _ hx))⟩

def Cut.retain (d : Cut) (D : Disk) (r : ℕ) : Cut :=
  ⟨d.inside, fun i ↦ if i ∈ d.belt D r then d.pad i else none⟩

theorem Cut.retain_valid (h : d.Valid D r) (hr : r ≤ R) : (d.retain D r).Valid D R := by
  refine ⟨(Disk.core_antitone hr).trans h.1,h.2.1.trans (D.mono (by exact_mod_cast hr)),
    fun x _ t ht ↦ ?_⟩
  rw [retain] at ht
  change (if x ∈ d.belt D r then d.pad x else none) = some t at ht
  split at ht
  · next hx => exact (h.2.2 x hx t ht).trans hr
  · cases ht

theorem Cut.retain_net (d : Cut) (D : Disk) (c : Cell) (hr : r ≤ R) :
    (d.retain D r).net D R c = d.net D r c := by
  funext x
  change (c.net x ⊔ if x ∈ d.belt D R then
    (if x ∈ d.belt D r then d.pad x else none).elim ⊥ (fun a ↦ a.region x 1) else ⊥) = _
  rw [Cut.net]
  by_cases h : x ∈ d.belt D r
  · rw [ite_eq_left (belt_mono hr h),ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    split <;> rfl

theorem Cut.retain_empty (d : Cut) (D : Disk) (r : ℕ) :
    ∀ i ∈ innerBand D r, (d.retain D r).pad i = none :=
  fun _ hi ↦ ite_eq_right (Finset.disjoint_right.mp (d.inner_disjoint D r) hi)

theorem After.Available.retain {x : Bool} (h : After.Available x d) :
    After.Available x (d.retain D r) := by
  intro i t ht
  change (if i ∈ d.belt D r then d.pad i else none) = some t at ht
  split at ht
  · exact h i t ht
  · cases ht

theorem DiskQCA.widen {u : U} {n : Site → Region} {A : Finset Site}
    (hu : DiskQCA n A r u) (hr : r ≤ R) : DiskQCA n A R u :=
  ⟨hu.1,hu.2.1.widen (Nat.mul_le_mul hr hr),hu.2.2.widen (Nat.mul_le_mul hr hr)⟩

theorem ValidCircuit.widen {n : Site → Region} {A : Set Site} {L : ℕ} {C : Circuit}
    (h : ValidCircuit n A L r C) (hr : r ≤ R) : ValidCircuit n A L R C :=
  ⟨h.1.trans hr,fun _ hl ↦ (h.2 _ hl).mono hr⟩

end Onsiteability
