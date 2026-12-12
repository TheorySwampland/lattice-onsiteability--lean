import Onsiteability.PlaquetteSchedule

/-! # Turn a local readout into actual operators on selected cells -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L} {M : Finset Point}
  {net : Site → Region} {S : Finset Site} {d k q r : ℕ}
open Interaction

def Reads (p : Resolution R I) (x : I → Config L) (net : Site → Region) (q r : ℕ)
    (z : Point) :=
  ∀ i j, x i z ≠ x j z → ∃ Z ∈ localAlg ((window 0 r (shift q z)).sup net),
    IsEven Z ∧ p.P i * Z = p.P i ∧ Z * p.P j = 0

def ReadsAround (p : Resolution R I) (x : I → Config L) (net : Site → Region) (q r k : ℕ)
    (z : Point) := ∀ i ∈ box k, Reads p x net q r (z+i)

def FitsAnchor (S : Finset Site) (q r k : ℕ) (z : Point) :=
  window 0 (r+q*k) (shift q z) ⊆ S

theorem sample_ne {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (z : Point) {y w : Config L}
    (h : sample d (g • y) u z ≠ sample d (g • w) u z) :
    ∃ v ∈ box k, y (shift d z + v) ≠ w (shift d z + v) := by
  by_contra! same
  exact h (dep (translate (shift d z) (g • y)) (translate (shift d z) (g • w))
    (fun v hv ↦ congrArg (fun t : L ↦ g • t) (same v hv)))

theorem ReadsAround.detectable {z : Point} (read : ReadsAround p x net q r k z)
    (f : I → Angle)
    (test : ∀ i j, f i ≠ f j → ∃ v ∈ box k, x i (z+v) ≠ x j (z+v)) :
    p.Detectable ((window 0 (r+q*k) (shift q z)).sup net) f := by
  intro i j hij
  obtain ⟨v,hv,E⟩ := test i j hij
  obtain ⟨Z,hz,z₁,z₂,z₃⟩ := read v hv i j E
  rw [shift_add] at hz
  exact ⟨Z,localAlg_mono (Finset.sup_mono (window_enlarge (a := r) hv 0 q (shift q z))) hz,
    z₁,z₂,z₃⟩

theorem sample_local {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (z : Point) (read : ReadsAround p x net q r k (shift d z)) :
    LocalEven ((window 0 (r+q*k) (shift q (shift d z))).sup net)
      (readGate p x (fun y ↦ sample d (g • y) u z)) :=
  p.gate_on (S := (window 0 (r+q*k) (shift q (shift d z))).sup net)
    (f := fun i ↦ sample d (g • x i) u z)
    (read.detectable _ (fun i j ↦ sample_ne (d := d) (y := x i) (w := x j) dep g z))

theorem face_circuit {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (hq : 0 < q) (hd : 0 < d)
    (read : ∀ z ∈ M, ReadsAround p x net q r k (shift d z))
    (place : ∀ z ∈ M, FitsAnchor S q r k (shift d z)) :
    Implemented net S 0 (coloringBound (r+q*k))
      (readGate p x (fun y ↦ faceSum M d (g • y) u)) := by
  exact window_schedule (M := M) (net := net) (S := S) (r := r+q*k) (p := p) (x := x)
    (shift q ∘ shift d) ((shift_injective hq).comp (shift_injective hd))
    (fun z y ↦ sample d (g • y) u z) place (fun z hz ↦ sample_local dep g z (read z hz))

end Onsiteability.Plaquette
