import Onsiteability.LabelDefect

/-! # The scalar disk operator and its entire multiplication defect -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}
variable {d : ℕ} {M : Finset Point} {v : B → Density.Rule L Angle}
  {a b : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}

def bulkAngle (M : Finset Point) (d : ℕ) (v : B → Density.Rule L Angle) (g : B) (y : Config L) :=
  faceSum M d (g⁻¹ • y) (square (move ex) (move ey) d (v g))

def scalarDisk (p : Resolution R I) (x : I → Config L) (s : Section e) (V : G →* U)
    (M : Finset Point) (d : ℕ) (v : B → Density.Rule L Angle) (g : B) :=
  readGate p x (bulkAngle M d v g) * V (lift s g)

def sectorAngle (M : Finset Point) (d : ℕ) (a b : B → B → Density.Rule L Angle) (J : Mask)
    (g h : B) (y : Config L) :=
  arcSum M J d ((g*h)⁻¹ • y) (a g h) (b g h)

def sectorGate (p : Resolution R I) (x : I → Config L)
    (M : Finset Point) (d : ℕ) (a b : B → B → Density.Rule L Angle) (J : Mask) (g h : B) :=
  readGate p x (sectorAngle M d a b J g h)

theorem bulk_coboundary (h : Density.BlockLift d v a b c)
    (M : Finset Point) (g k : B) (y : Config L) :
    bulkAngle M d v g y + bulkAngle M d v k (g⁻¹ • y) + -bulkAngle M d v (g*k) y =
      sectorAngle M d a b (fun _ ↦ true) g k y := by
  have p := defect_phase h M ((g*k)⁻¹ • y) g k
  rw [show k • (g*k)⁻¹ • y = g⁻¹ • y by rw [mul_inv_rev,mul_smul,smul_inv_smul]] at p
  simp only [bulkAngle,sectorAngle,← mul_smul,← mul_inv_rev]
  rw [← p]
  abel

theorem scalarDisk_shifts (z : Shifts p x (V ∘ lift s))
    (M : Finset Point) (d : ℕ) (v : B → Density.Rule L Angle) :
    Shifts p x (scalarDisk p x s V M d v) :=
  z.diagonal fun g ↦ (read_values p x (bulkAngle M d v g)).diagonal

theorem scalarDisk_defect (hy : Onsite e T V) (l : R ≤ T)
    (z : Shifts p x (V ∘ lift s)) (h : Density.BlockLift d v a b c)
    (M : Finset Point) (g k : B) :
    defect s (regionParity T) (scalarDisk p x s V M d v) g k =
      sectorGate p x M d a b (fun _ ↦ true) g k := by
  have y := diagonal_defect hy l z (fun i ↦ read_values p x (bulkAngle M d v i)) g k
  have m := funext (bulk_coboundary h M g k)
  rw [m] at y
  exact y.gate

end Onsiteability.Plaquette
