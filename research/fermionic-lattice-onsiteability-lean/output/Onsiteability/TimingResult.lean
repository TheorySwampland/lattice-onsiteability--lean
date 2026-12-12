import Onsiteability.AtlasResult
import Onsiteability.Bare
import Onsiteability.SplitSpectator

/-! # One-way consequences at the other stabilization times -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] [Finite G] [Finite B]
  {e : Extension G B} {s : Section e} {f : Family G}

/-- The defect is computed before introducing any extra fermions.
The effective action on the enlarged collar uses the full grading. -/
theorem After.sufficiency {allowBoson : Bool} (he : Central e) (hf : Admissible e f)
    (z : After.Vanishing allowBoson s f) : StablyOnsite e f :=
  Onsiteability.sufficiency G B e he s f hf z.col

/-- The native test is sufficient without auxiliary collar factors. -/
theorem Bare.sufficiency (he : Central e) (hf : Admissible e f)
    (z : Bare.Vanishing s f) : StablyOnsite e f :=
  After.sufficiency he hf z.after

/-- Spectator padding is covered when the selected section itself is multiplicative. -/
theorem Late.sufficiency_of_split (he : Central e) (hf : Admissible e f)
    (hs : ∀ g h, omega s g h = 1) (z : Late.Vanishing s f) : StablyOnsite e f :=
  After.sufficiency he hf (Late.Vanishing.after_of_split he hs z)

end Onsiteability
