import Onsiteability.RimCircuit

/-! # Actual gates on each scalar arc and at both ends -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L} {M : Finset Point}
  {net : Site → Region} {S : Finset Site} {d m k q r : ℕ}
open Interaction
variable {a b : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {v : B → Density.Rule L Angle}

def arcCost (q r k : ℕ) := pairCost q r k + pairCost q r k

theorem sector_circuit (da : ∀ g h, Depends k (a g h)) (db : ∀ g h, Depends k (b g h))
    (hq : 0 < q) (hd : 0 < d) {J : Mask}
    (h : ∀ i ∈ [ex,ey], EdgeFits p x net S M J q d r k i) (g t : B) :
    Implemented net S 0 (arcCost q r k) (sectorGate p x M d a b J g t) := by
  unfold sectorGate sectorAngle arcSum
  simp only [flux_rim]
  exact implement_add (p := p) (x := x)
    (rim_circuit (da g t) (g*t)⁻¹ hq hd (h ex (by simp)))
    (rim_circuit (db g t) (g*t)⁻¹ hq hd (h ey (by simp)))

theorem end_local (dc : ∀ g h t, Depends k (c g h t)) {z : Point}
    (read : ReadsAround p x net q r k (shift d z))
    (fit : FitsAnchor S q r k (shift d z)) (g h t : B) :
    LocalEven (S.sup net) (readGate p x (endpoint d z c g h t)) :=
  (sample_local (dc g h t) (g*h*t)⁻¹ z read).mono (Finset.sup_mono fit)

theorem low_local (dc : ∀ g h t, Depends k (c g h t)) {l : ℤ}
    (read : ReadsAround p x net q r k (shift d (pole l)))
    (fit : FitsAnchor S q r k (shift d (pole l))) (g h t : B) :
    LocalEven (S.sup net) (lowGate p x d l c g h t) := by
  rw [lowGate,read_neg]
  exact (end_local dc read fit g h t).inv

def bulkRule (d : ℕ) (v : B → Density.Rule L Angle) (g : B) :=
  square (move ex) (move ey) d (v g)

theorem scalar_circuit {G : Type} [Group G] {e : Extension G B} (s : Section e) {V : G →* U}
    (dv : ∀ g, Depends k (bulkRule d v g))
    (hq : 0 < q) (hd : 0 < d)
    (read : ∀ z ∈ M, ReadsAround p x net q r k (shift d z))
    (fit : ∀ z ∈ M, FitsAnchor S q r k (shift d z))
    (act : ∀ g, Implemented net S 0 m (V g)) (g : B) :
    Implemented net S 0 (coloringBound (r+q*k)+m) (scalarDisk p x s V M d v g) := by
  obtain ⟨C,a,b⟩ := face_circuit (dv g) g⁻¹ hq hd read fit
  obtain ⟨E,f,t⟩ := act (lift s g)
  exact ⟨_,a.chain f,by rw [value_append,b,t]; rfl⟩

end Onsiteability.Plaquette
