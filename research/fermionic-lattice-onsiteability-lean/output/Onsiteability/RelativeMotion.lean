import Onsiteability.GradedProduct

/-! # The exact relative group law and its uniform physical propagation bound -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette SignWord
open scoped Classical
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {M N D j r k m n b a d : ℕ}
  {pn : 0 < n} {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {V : VertexRule B} {α : VertexPhase B}
  {u t : B → Bits B} {c : B → B → Bits B}
variable {W : Circuit} {L : Setup S q b C N} {p : Letters e (2*n*N) I}

def relativeCost (n m : ℕ) := initialCost n * initialCost n + m + initialCost n * initialCost n

omit [Fintype B] in
theorem relative_law {A T : G →* U} {w : U} (s : Section e)
    (common : A (parity e) = T (parity e)) (wp : Commute (T (parity e)) w)
    (g h : B) :
    residueDefect (T ∘ lift s) (fun g ↦ w⁻¹ * A (lift s g) * w * (T (lift s g))⁻¹) g h = 1 := by
  have h₀ := output_mul s (C := fun _ : B ↦ w) common (fun _ ↦ wp) g h 1
  change output s A T (fun _ : B ↦ w) g 1 *
    act (T (lift s g)) (output s A T (fun _ : B ↦ w) h (g⁻¹ • (1 : B))) *
    (output s A T (fun _ : B ↦ w) (g*h) 1)⁻¹ = 1
  rw [← h₀,mul_inv_cancel]

namespace Setup
variable (L : Setup S q b C N) (p : Letters e (2*n*N) I)

theorem register_motion (g : G) :
    Mobile (recorded f.cell D B) (torus (2*n*N)) (2*n*N) 0 (p.action g) :=
  product_motion (recorded_geo _ _ _).separated
    (fun i _ a ↦ ((p.onsite i).1.1 a).mono le_sup_right) p.product g

theorem target_motion (g : G) :
    Mobile (recorded f.cell D B) (torus (2*n*N)) (2*n*N) 0 (L.target p g) :=
  ((L.pad.stationary g).extend (recorded_geo _ _ _).separated
    (fun _ _ ↦ le_sup_left)).mul (register_motion (f := f) (D := D) p g)

theorem extended_motion (g : G) :
    Mobile (recorded f.cell D B) (torus (2*n*N)) (2*n*N) m (L.extended p g) := by
  have h := ((L.pad.motion g).extend (recorded_geo f.cell D B).separated
    (fun _ _ ↦ le_sup_left)).mul (register_motion (f := f) (D := D) p g)
  rw [Nat.add_zero] at h
  exact h

variable (hw : ValidCircuit (recorded f.cell D B) (torus (2*n*N)) (2*n*N) (initialCost n) W)
include hw

theorem relative_motion (g : B) :
    Mobile (recorded f.cell D B) (torus (2*n*N)) (2*n*N) (relativeCost n m) (L.relative p W g) := by
  have w := hw.mobile (recorded_geo _ _ _).separated
  have h := ((w.inv.mul (L.extended_motion p (lift s g))).mul w).mul (L.target_motion p (lift s g)).inv
  rw [Nat.add_zero] at h
  exact h

theorem relative_group (g h : B) :
    residueDefect (L.target p ∘ lift s) (L.relative p W) g h = 1 := by
  have a := onsite_pair L.pad.input p.genuine (register_sep ..)
  have b := onsite_pair L.pad.ref p.genuine (register_sep ..)
  have t := hw.local_value.commutes_parity
  rw [recorded,Finset.sup_sup] at t
  exact relative_law s (a.2.trans b.2.symm) (by rw [b.2]; exact t) g h

end Setup
end Onsiteability.Face
