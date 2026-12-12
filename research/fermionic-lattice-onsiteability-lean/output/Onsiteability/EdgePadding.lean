import Onsiteability.EdgeParallel

/-!
# A common genuine action on every new graded edge slot

The site representation can be fixed before the torus size. Tensor the
input and reference with the very same product, including its parity.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

theorem fresh_regions (c : Cell) (D : ℕ) (B : Type) (I K : Finset Site) :
    Disjoint (I.sup (enlarged c D)) (K.sup (RegularNet.slot B 2)) :=
  Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦
    balanced_fresh ..

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}

structure CommonPad (e : Extension G B) (c : Cell) (D L m : ℕ) (q : Site → G →* U)
    (A T Q A' T' : G →* U) : Prop where
  slot : Onsite e ((torus L).sup (RegularNet.slot B 2)) Q
  product : ∀ g, Q g = onsiteProduct (torus L).toList q g
  input : Onsite e ((torus L).sup (balanced c D B)) A'
  ref : Onsite e ((torus L).sup (balanced c D B)) T'
  input_eq : ∀ g, A' g = A g * Q g
  ref_eq : ∀ g, T' g = T g * Q g
  motion : ∀ g, Mobile (balanced c D B) (torus L) L m (A' g)
  stationary : ∀ g, Mobile (balanced c D B) (torus L) L 0 (T' g)

theorem GridEquations.pad (eq : GridEquations s f n D j r k m Y v R A T P)
    (h : ∀ x, Onsite e (RegularNet.slot B 2 x) (q x)) :
    ∃ (Q A' T' : G →* U), CommonPad e f.cell D (2*n*N) m q A T Q A' T' := by
  let L := 2*n*N
  have c := (RegularNet.geometric B 2).separated
  obtain ⟨Q,t,u⟩ := assemble_finset (S := torus L) (fun i _ l _ ↦ c i l) (fun i _ ↦ h i)
  have g := (balanced_geo f.cell D B).separated
  have a (x) : Mobile (balanced f.cell D B) (torus L) L 0 (Q x) :=
    product_motion g (fun i _ y ↦ ((h i).1 y).mono le_sup_right) u x
  obtain ⟨ai,_,am,_,tr,_,tm,_⟩ := eq
  have z := fresh_regions f.cell D B (torus L) (torus L)
  have i := onsite_pair ai t z
  have l := onsite_pair tr t z
  rw [← Finset.sup_sup] at i l
  exact ⟨Q,_,_,t,u,i,l,fun _ ↦ rfl,fun _ ↦ rfl,
    fun x ↦ ((am x).extend g (fun _ _ ↦ le_sup_left)).mul (a x),
    fun x ↦ ((tm x).extend g (fun _ _ ↦ le_sup_left)).mul (a x)⟩

namespace CommonPad
variable {c : Cell} {L : ℕ} {u : U} (p : CommonPad e c D L m q A T Q A' T')
include p

theorem commutes (g : G) (l : LocalEven ((torus L).sup (enlarged c D)) u) :
    Commute (Q g) u :=
  (p.slot.1 g).commute l (Prod.disjoint_iff.mp (fresh_regions ..).symm)

theorem reference_act (g : G) (l : LocalEven ((torus L).sup (enlarged c D)) u) :
    act (T' g) u = act (T g) u := by
  rw [p.ref_eq,act_ignore (p.commutes g l)]

theorem cancel (g : G) (l : LocalEven ((torus L).sup (enlarged c D)) u) :
    A' g * u * (T' g)⁻¹ = A g * u * (T g)⁻¹ := by
  rw [p.input_eq,p.ref_eq,mul_inv_rev,mul_assoc (A g), (p.commutes g l).eq]
  group

end CommonPad
end Onsiteability.Face
