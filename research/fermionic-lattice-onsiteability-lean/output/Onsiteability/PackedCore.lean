import Onsiteability.SectorTrial

/-! # Recovering the physical core action through the inverse circuit -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {n t : Site → Region} {A T : Finset Site} {Z : G → U} {Y : B → U}
  {V V' : G →* U} {w a : U} {R S : Region} {L r j k l m : ℕ} {b : Blocking L}
  {f : Family G} {D : Disk} {U₀ : Site → G →* U} {W : Circuit} {I : Arc}
  {P H Q : B → B → U}
open Plaquette Density.Texture
variable {d q : ℕ} {c : B → B → Bits B} {z : G →* U} {x : ℝ}

theorem Blocking.packed_core {X : G → U} (fit : FitsDisk D L r)
    (back : ∀ i ∈ b.inside D, Carries w⁻¹ (b.net f.cell i) (n i))
    (inp : ∀ g, f.op L g * b.product U₀ g = act w (X g))
    (ag : ∀ g, AgreesOn (V g) (act w (Z g)) ((b.inside D).sup (b.net f.cell)))
    (stat : ∀ g, Mobile n (torus L) L 0 (Z (lift s g)))
    (room : m+2*(j*j) ≤ margin r)
    (rel : ∀ g, AgreesOn (Y g)
      ((value W)⁻¹ * X (lift s g) * value W * (Z (lift s g))⁻¹) ((D.core m).sup n)) :
    b.CoreAction s f U₀ D (recodeCircuit w (adjCircuit W)) r j
      (fun g ↦ act w (Y g) * V (lift s g)) := by
  let A := patch (b.inside D) (D.core (margin r)) (j*j)
  have sub : A ⊆ b.inside D := fun _ h ↦ (mem_patch.mp h).1
  have cv : Carries w⁻¹ (A.sup (b.net f.cell)) (A.sup n) :=
    Carries.aggregate (fun i hi ↦ back i (sub hi))
  have inc : A ⊆ D.core m := D.inner_patch room
  intro g E h
  have v := (stat g).keeps ((D.core_sub m).trans fit.subset) _
    (localAlg_mono (Finset.sup_mono inc) (cv _ h))
  rw [Face.packed_input w (inp _),conjugate_mul,ag _ _ (localAlg_mono (Finset.sup_mono sub) h),
    ← conjugate_mul,← act_mul,conjugate_act,conjugate_act,conjugate_mul,rel g _ v,
    ← conjugate_mul _ (Z (lift s g)),inv_mul_cancel_right]

end Onsiteability
