import Onsiteability.SectorReading

/-! # A genuine reference times a diagonal cochain, evaluated on every column -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}

def readGate (p : Resolution R I) (x : I → Config L) (f : Config L → Angle) :=
  p.gate (fun i ↦ f (x i))

theorem read_values (p : Resolution R I) (x : I → Config L) (f : Config L → Angle) :
    Values p x (readGate p x f) f := fun i ↦ p.diag_right _ i

theorem Values.gate (h : Values p x u f) : u = readGate p x f :=
  h.unique (read_values p x f)

theorem Values.fixed (h : Values p x u f) (i : I) : conjugate u (p.P i) = p.P i := by
  rw [h.gate]
  apply Cut.ad_fixed
  change p.diag _ * p.P i = p.P i * p.diag _
  rw [p.diag_right,p.diag_left]

theorem Values.local (h : Values p x u f) : LocalEven R u := by
  rw [h.gate]
  exact p.gate_local _

theorem Shifts.diagonal (y : Shifts p x D) (a : ∀ g, Diagonal p x (A g)) :
    Shifts p x (fun g ↦ A g * D g) := by
  intro g i
  obtain ⟨j,t,e⟩ := y g i
  obtain ⟨_,v⟩ := a g
  exact ⟨j,t,by rw [conjugate_mul,e,v.fixed]⟩

theorem diagonal_defect (hy : Onsite e T V) (h : R ≤ T) (z : Shifts p x (V ∘ lift s))
    {a : B → Config L → Angle} (v : ∀ g, Values p x (A g) (a g)) (g k : B) :
    Values p x (defect s (regionParity T) (fun i ↦ A i * (V ∘ lift s) i) g k)
      (fun y ↦ a g y + a k (g⁻¹ • y) + -a (g*k) y) := by
  have c (g : B) : Commute (regionParity T) (A g) := ((v g).local.mono h).commutes_parity
  rw [defect_change s _ (V ∘ lift s) A c,← hy.2,defect_lift,mul_one]
  exact ((v g).mul ((v k).moved z g)).mul (v (g*k)).inv

end Onsiteability.Plaquette
