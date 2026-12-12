import Onsiteability.PlaquetteSchedule

/-! # Turn a local readout into actual operators on selected cells -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}
variable {d : ℕ} {M : Finset Point} {v : B → Density.Rule L Angle}
  {a b : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}
variable {net : Site → Region} {S : Finset Site} {m k q r : ℕ}
open Interaction

def Reads (p : Resolution R I) (x : I → Config L) (net : Site → Region) (q r : ℕ)
    (z : Point) :=
  ∀ i j, x i z ≠ x j z → ∃ Z ∈ localAlg ((window 0 r (shift q z)).sup net),
    IsEven Z ∧ p.P i * Z = p.P i ∧ Z * p.P j = 0

def ReadsAround (p : Resolution R I) (x : I → Config L) (net : Site → Region) (q r k : ℕ)
    (z : Point) := ∀ i ∈ box k, Reads p x net q r (z+i)

def FitsAnchor (S : Finset Site) (q r k : ℕ) (z : Point) :=
  window 0 (r+q*k) (shift q z) ⊆ S

theorem sample_local {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (z : Point) (read : ReadsAround p x net q r k (shift d z)) :
    LocalEven ((window 0 (r+q*k) (shift q (shift d z))).sup net)
      (readGate p x (fun y ↦ sample d (g • y) u z)) := by
  apply p.gate_on
  intro i j hij
  have dh : ∃ v ∈ box k, x i (shift d z + v) ≠ x j (shift d z + v) := by
    by_contra! h
    apply hij
    apply dep
    intro v hv
    exact congrArg (fun t ↦ g • t) (h v hv)
  obtain ⟨v,hv,E⟩ := dh
  obtain ⟨Z,hz,z₁,z₂,z₃⟩ := read v hv i j E
  rw [shift_add] at hz
  exact ⟨Z,localAlg_mono (Finset.sup_mono (window_enlarge hv 0 q _)) hz,z₁,z₂,z₃⟩

theorem face_circuit {u : Density.Rule L Angle} (dep : Depends k u)
    (g : B) (hq : 0 < q) (hd : 0 < d)
    (read : ∀ z ∈ M, ReadsAround p x net q r k (shift d z))
    (place : ∀ z ∈ M, FitsAnchor S q r k (shift d z)) :
    Implemented net S 0 (coloringBound (r+q*k))
      (readGate p x (fun y ↦ faceSum M d (g • y) u)) := by
  exact window_schedule (shift q ∘ shift d) ((shift_injective hq).comp (shift_injective hd))
    (fun z y ↦ sample d (g • y) u z) place (fun z hz ↦ sample_local dep g z (read z hz))

end Onsiteability.Plaquette
