import Onsiteability.ScalarColumns

/-! # Using the vanishing witness on a cofinal family of scalar tests -/

noncomputable section
namespace Onsiteability
open Density Plaquette OddEndpoint

variable {G B L : Type} [Group G] [Group B] [MulAction B L]
  {e : Extension G B} {s : Section e} {f : Family G}
  {v : B → Density.Rule L Angle} {a b a' b' : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {t : IntervalChoice B}
  {u : Restriction B} {D : Disk} {r d : ℕ} {I : Arc} {m : Cell}

/-- Sufficiently large tests with a common margin chosen before their radii. -/
def CofinalTest (s : Section e) (f : Family G)
    (P : IntervalChoice B → Restriction B → Disk → ℕ → Arc → Prop) : Prop :=
  ∀ r₀ : ℕ, ∃ r ≥ r₀, ∀ N ≥ r, ∃ (D : Disk) (u : Restriction B) (I : Arc)
    (t : IntervalChoice B), D.Large N ∧ u.Agrees D r f s ∧ u.BoundaryValid D r f s ∧
      D.Long N I ∧ t.Factors u D r I f.cell ∧ P t u D r I

theorem Vanishing.measured_scalar [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) (w : Density.BlockLift d v a b c) (l : Lifts v a' b' c) (o : L)
    (q : CofinalTest s f (fun t u D r I ↦ t.ScalarColumns u D r I f.cell d a b c)) :
    InImage s (strong o c) := by
  obtain ⟨r₀,y⟩ := z.measurements he h
  obtain ⟨r,hr,t⟩ := q r₀
  obtain ⟨N,w₀,A⟩ := y r hr
  obtain ⟨D,u,I,t,hD,a,b,hI,k,j⟩ := t N w₀
  obtain ⟨ev,_,eq⟩ := j.measure w l o
  exact InImage.of_negative_measurement eq ((A D hD u a b I hI t k).2 ev)

end Onsiteability
