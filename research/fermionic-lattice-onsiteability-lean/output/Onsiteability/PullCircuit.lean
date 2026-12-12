import Onsiteability.BulkComparison

/-!
# Pull a circuit back using just the gates of the change of basis near its support

The same change can be cut to different neighborhoods for the three sectors.
Each resulting circuit implements the exact global conjugate.
-/

noncomputable section
namespace Onsiteability

variable {n m : Site → Region} {A S T : Finset Site} {L j k r : ℕ} {W C : Circuit} {u : U}

theorem Implemented.restrict_change (a : Implemented n S 0 k u)
    (g : Separated n) (w : ValidCircuit n A 0 j W) (s : S ⊆ A)
    (p : patch A S (j*j) ⊆ T) (h : ∀ x ∈ T, n x ≤ m x) :
    Implemented m T 0 (j+k+j) (act (value W)⁻¹ u) := by
  obtain ⟨C,a,rfl⟩ := a
  have e : S ⊆ T := (patch_base s _).trans p
  have c := cutoff_valid w.adj T
  let H := cutoff T (adjCircuit W)
  have h₀ : conjugate (value (adjCircuit W)) (value C).val = conjugate (value H) (value C).val :=
    (w.adj.patch g (Finset.Subset.refl _) (j := 0) (S := S) (X := T)
      (fun _ hx _ ↦ p (by simpa using hx))
      (localAlg_mono (Finset.sup_mono (patch_base s 0)) a.local_value.1)).2
  rw [adjCircuit_value] at h₀
  refine ⟨H ++ C ++ adjCircuit H,((c.chain (a.enlarge (Finset.coe_subset.mpr e))).chain
    c.adj).grow h,?_⟩
  rw [value_append,value_append,adjCircuit_value]
  exact Subtype.ext h₀.symm

theorem Blocking.pull_sector {b : Blocking L} {D : Disk} {c : Cell}
    (a : Implemented (b.net c) S 0 k u) (w : ValidCircuit (b.net c) (b.inside D) 0 j W)
    (s : S ⊆ b.inside D) (p : patch (b.inside D) S (j*j) ⊆ T)
    (h : T ⊆ (b.cut D).belt D r) :
    Implemented ((b.cut D).net D r c) T 0 (j+k+j) (act (value W)⁻¹ u) :=
  a.restrict_change (b.net_geometric c).separated w s p
    fun _ hx ↦ le_of_eq (belt_same (c := c) (h hx)).symm

end Onsiteability
