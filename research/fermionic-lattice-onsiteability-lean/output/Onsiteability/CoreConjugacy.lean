import Onsiteability.PullCircuit

/-!
# Cutting a change of basis on an enlarged disk

Only the calculated action on the image of the enlarged core is used.
The cutoff is also tested on the output of the original action.
-/

noncomputable section
namespace Onsiteability

variable {n m : Site → Region} {A S T : Finset Site} {L j k r : ℕ} {W C : Circuit} {u : U}
variable {D : Disk}

theorem FitsDisk.cut {D : Disk} (f : FitsDisk D L r) (a : A ⊆ D.sites 0)
    (c : ValidCircuit n (torus L) L j C) (t : j ≤ r) : ValidCircuit n A 0 j (cutoff A C) := by
  obtain ⟨k,v,l⟩ := f
  exact (cutoff_valid c A).unroll (a.trans v) (by omega)

theorem FitsDisk.insideCore (D : Disk) (r : ℕ) :
    D.core (margin r) ⊆ D.sites (-(2*r:ℝ)) := by
  apply D.mono
  unfold margin
  push_cast
  nlinarith

theorem core_conjugacy (g : Geometric n) (f : FitsDisk D L r) (a : A ⊆ D.sites 0)
    (h : D.sites (-(2*r:ℝ)) ⊆ A)
    (w : ValidCircuit n (torus L) L j W) (t : ValidCircuit n (torus L) L k C)
    (room : j+k ≤ r)
    (law : ∀ X ∈ localAlg ((patch A (D.core (margin r)) (j*j)).sup n),
      conjugate u X = conjugate (act (value W) (value C)) X)
    (X : Op) (hx : X ∈ localAlg ((D.core (margin r)).sup n)) :
    conjugate (act (value (cutoff A W))⁻¹ u) X = conjugate (value C) X := by
  have m := cutoff_on_disk g.separated f h ((w.chain t).widen room) hx
  have y := cutoff_on_disk g.separated f h (w.widen (by omega)) hx
  have z := cutoff_on_disk g.separated f h (t.widen (by omega)) hx
  rw [value_append,cutoff_append,value_append,conjugate_mul,conjugate_mul,← z] at m
  have cut := (diskQCA_of_circuit g (f.cut a w (by omega))).both
  have s := cut.forward.patch g cut.localEven ((FitsDisk.insideCore D r).trans h) X hx
  rw [act,inv_inv,conjugate_mul,conjugate_mul,law _ s,← y,← conjugate_mul (act _ _),
    Pentagon.act_move,conjugate_mul,m,← conjugate_mul,inv_mul_cancel,conjugate_one]

end Onsiteability
