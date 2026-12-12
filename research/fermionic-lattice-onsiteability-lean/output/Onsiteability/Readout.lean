import Onsiteability.Tile
import Onsiteability.Schedule

/-!
# Realizing a finite-support primitive by an even circuit

The spectral resolution may come from any product of local bases. We only
use single-coordinate distinguishability and periodicity of the labels.
The proof constructs the entire scheduled circuit on the actual torus.
-/

noncomputable section
namespace Onsiteability

/-- Sectors carrying periodic label configurations on an m by m grid of
cells of physical side q. A difference of one coordinate can be measured
by an even test in the fixed window of radius r at that cell. -/
structure Readout (X I : Type) [Fintype I] (net : Site → Region) (L q m r : ℕ)
    extends Resolution ((torus L).sup net) I where
  label : I → Density.Config X
  periodic : ∀ i, Density.Periodic m (label i)
  test : ∀ z i j, label i z ≠ label j z →
    ∃ Z ∈ localAlg ((window L r (shift q z)).sup net),
      IsEven Z ∧ P i * Z = P i ∧ Z * P j = 0

/-- The diameter and depth needed for the uniform schedule. -/
def coloringBound (a : ℕ) : ℕ := max (2*a) (box a).card

namespace Readout

variable {X I : Type} [Fintype I] {net : Site → Region} {L q m r : ℕ}
  (p : Readout X I net L q m r)
  (f : Density.Rule X Angle) {k : ℕ}
  (hf : ∀ x y : Density.Config X, (∀ z ∈ box k, x z = y z) → Density.evaluate x f = Density.evaluate y f)

/-- Phase of one copy of a rule on an input sector. -/
def angle (z : Site) (i : I) : Angle := Density.evaluate (Density.translate z (p.label i)) f

/-- A gate is formed by the spectral sum. Its locality will be proved from the readout. -/
def gateAt (k : ℕ) (z : Site) : Gate :=
  ⟨window L (r + q*k) (shift q z), p.toResolution.gate (p.angle f z)⟩

include hf in
theorem detectable (z : Site) :
    p.toResolution.Detectable ((window L (r+q*k) (shift q z)).sup net) (p.angle f z) := by
  intro i j hij
  have hs : ∃ d ∈ box k, p.label i (z+d) ≠ p.label j (z+d) := by
    by_contra! he
    exact hij (hf _ _ he)
  obtain ⟨d,hd,he⟩ := hs
  obtain ⟨Z,hz,h₁,h₂,h₃⟩ := p.test _ i j he
  rw [shift_add] at hz
  exact ⟨Z, localAlg_mono (Finset.sup_mono (window_enlarge hd _ _ _)) hz,h₁,h₂,h₃⟩

include hf in
theorem gateAt_valid (hL : 0 < L) {t : ℕ} (ht : coloringBound (r+q*k) ≤ t) (z : Site) :
    (p.gateAt f k z).Valid net (torus L) L t := by
  refine ⟨window_nonempty _ _ _, Finset.coe_subset.mpr (window_subset hL _ _), ?_,
    p.toResolution.gate_on (p.detectable f hf z)⟩
  intro x hx y hy
  obtain ⟨s,ha,hb⟩ := window_small L (r+q*k) (shift q z) _ hx _ hy
  have hle : 2*(r+q*k) ≤ t := (le_max_left _ _).trans ht
  exact ⟨s,ha.trans hle,hb.trans hle⟩

/-- A single bounded circuit works for every sector. The color period
is fixed before the torus size. -/
theorem circuit {N n t : ℕ} (p : Readout X I net L q (N*n) r)
    (hf : ∀ x y : Density.Config X, (∀ z ∈ box k, x z = y z) → Density.evaluate x f = Density.evaluate y f)
    (hL : 0 < L) (hsize : L = q*N*n) (hd : 0 < q*N)
    (hperiod : 2*(r+q*k)+1 ∣ L) (ht : coloringBound (r+q*k) ≤ t) :
    ∃ C, ValidCircuit net (torus L) L t C ∧
      ∀ i, Eigen (value C) (p.P i) (Density.blocked N n (p.label i) f) := by
  let a := r+q*k
  let loc := fun i : Grid n ↦ shift N (gridPoint i)
  let center := fun i ↦ shift q (loc i)
  let key := fun i ↦ wrap (2*a+1) (center i)
  let gates := fun i ↦ p.gateAt f k (loc i)
  have he (i : Grid n) : center i = shift (q*N) (gridPoint i) := (shift_mul _ _ _).symm
  refine ⟨schedule (box a) key gates, ?_, ?_⟩
  · apply schedule_valid _ _ _ ((le_max_right _ _).trans ht) (fun i ↦ p.gateAt_valid f hf hL ht _)
    intro i j hn hc
    refine window_disjoint (p := center i) (q := center j) hperiod ?_ hc
    rw [he, he, hsize]
    exact (grid_injective hd).ne hn
  · intro j
    rw [Density.blocked_grid]
    exact schedule_eigen _ _ _ (fun i ↦ wrap_mem (by omega : 0 < 2*a+1) _)
      (fun i ↦ p.toResolution.diag_right (p.angle f (loc i)) j)

end Readout
end Onsiteability
