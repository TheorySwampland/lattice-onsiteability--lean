import Onsiteability.ExcessDensity

/-! # Exact agreement on all observables of the covered core -/

noncomputable section
namespace Onsiteability.Plaquette
open Density Interaction Face
open scoped Classical

variable {G B : Type} [Group G] [Group B] [Fintype B] {e : Extension G B} {s : Section e}
  {L n N d k : ℕ} {net : Site → Region} {A S M : Finset Site}
  {p : ∀ i, Resolution (net i) B}
  {P : Resolution ((torus L).sup net) (torus L → B)}
  {Q : Resolution (A.sup net) (A → B)}
  {X Y : G → U} {V : G →* U} {v : B → Density.Rule (Grid d → B) Angle}

omit [Fintype B] in
theorem input_disk {C I : Type} [Fintype I] [MulAction B C]
    {R : Region} {u : Resolution R I} {x : I → Config C}
    (mov : Shifts u x (V ∘ lift s)) (M : Finset Site) (d : ℕ)
    (f : B → Density.Rule C Angle) (g : B) :
    scalarDisk u x s V M d f g =
      V (lift s g) * readGate u x (fun y ↦ faceSum M d y (bulkRule d f g)) := by
  have h := ((read_values u x (fun y ↦ faceSum M d y (bulkRule d f g))).moved mov g).gate
  unfold scalarDisk
  change act (V (lift s g)) _ = readGate u x (bulkAngle M d f g) at h
  rw [← h,act,inv_mul_cancel_right]

theorem scalar_core [NeZero N] (vol : 0 < L) (eq : L = 2*n*d*d*N)
    (m : A ⊆ torus L) (o : A) (ss : S ⊆ A) (sep : Separated net)
    (gP : IsPattern p P) (gQ : IsPattern p Q)
    (mov : Shifts Q (fun x ↦ coarse d (fine o (2*n) x)) (V ∘ lift s))
    (ref : ∀ g, Cut.AgreesOn (V g) (Y g) (A.sup net))
    (dep : ∀ g, Depends k (bulkRule d v g))
    (fit : ∀ z ∈ M, FitsAnchor A (2*n*d) (2*n*d) k (shift d z))
    (cover : Covers S M (2*n*d*d) (2*n*d+2*n*d*k))
    {t : B → Angle}
    (cols : ∀ g, InputPhase P (X (lift s g)) (Y (lift s g))
      (fun x ↦ t g + total (d*N) (coarseTorus vol n d x) (v g))) (g : B) :
    Cut.AgreesOn (scalarDisk Q (fun x ↦ coarse d (fine o (2*n) x)) s V M d v g)
      (X (lift s g)) (S.sup net) := by
  rw [input_disk mov]
  have z := read_values Q (fun x ↦ coarse d (fine o (2*n) x))
    (fun y ↦ faceSum M d y (bulkRule d v g))
  exact gP.compare sep (outer_total vol eq m o (v g) (dep g) fit cover (t g)) (cols g)
    (fun i ↦ gP.eigen gQ m (z (restrict m i))) z.local (ref _) ss

end Onsiteability.Plaquette
