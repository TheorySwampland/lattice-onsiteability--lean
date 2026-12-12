import Onsiteability.TextureFlux
import Onsiteability.Normalize

/-!
# The square-lattice sign density realizes the endpoint correction

Both lifts are finite-coordinate functions. The last equality is an
identity of cochains with the same arguments as the four-operator computed
in OddEndpoint.four. The group law here is for the density, independently
of the question of realizing its ordered edge word by an even circuit.
-/

noncomputable section
namespace Onsiteability.Density.Texture

variable {B G L : Type} [Group B] [Group G] [MulAction B L]
  {e : Extension G B} (s : Section e) (q : L → B)
  (hq : ∀ g a, q (g • a) = g * q a) (χ : B → B → Bit)

def density (g : B) : Rule L Angle := liftSign (sigma q χ (omega s) g)

def firstLift (p : Point) (g h : B) : Rule L Angle := liftSign (flux q χ (omega s) p g h)

def lastLift (g h k : B) : Rule L Angle := liftSign (second q χ (omega s) g h k)

theorem density_self (g : B) : -density s q χ g = density s q χ g := by
  rw [density,← map_neg,field_minus]

theorem sign_class (g h k l : B) :
    sign ((coeff χ g h + coeff (omega s) g h) * coeff χ k l) =
      Additive.ofMul (OddEndpoint.correction s χ g h k l) := by
  unfold coeff OddEndpoint.correction
  rw [add_mul,map_add,sign_pair,sign_pair,ofMul_mul]

variable {χ}
include hq

theorem lifts (he : Central e) (hχ : OddEndpoint.Closed χ) :
    Lifts (density s q χ) (firstLift s q χ ey) (firstLift s q χ ex) (lastLift s q χ) := by
  have hw := omega_cocycle s he
  constructor
  · intro g h
    have h := congrArg (liftSign (L := L)) (sigma_law q hq hχ hw g h)
    simpa only [d₁,density,firstLift,div,liftSign_diff,liftSign_pull,map_add,map_sub] using h
  · intro g h k
    have hh (p : Point) : d₂ pull (firstLift s q χ p) g h k =
        liftSign (diff p (second q χ (omega s) g h k)) := by
      rw [← flux_law q hq hχ hw]
      simp only [d₂,firstLift,liftSign_pull,map_add,map_sub]
    refine ⟨0,0,?_,?_⟩
    · rw [hh,lastLift,liftSign_diff,← map_add,field_plus,map_zero,map_zero]
    · rw [hh,lastLift,liftSign_diff,sub_self,map_zero]

theorem last_coboundary (he : Central e) (hχ : OddEndpoint.Closed χ) (g h k l : B) :
    d₃ pull (lastLift s q χ) g h k l =
      const L (Additive.ofMul (OddEndpoint.correction s χ g h k l)) := by
  have ht : d₃ pull (lastLift s q χ) g h k l =
      liftSign (d₃ pull (second q χ (omega s)) g h k l) := by
    simp only [d₃,lastLift,liftSign_pull,map_add,map_sub]
  rw [ht,second_law q hq hχ (omega_cocycle s he),← sign_class]
  rfl

theorem exact_class (he : Central e) (hχ : OddEndpoint.Closed χ) (o : L) (g h k l : B) :
    strong o (lastLift s q χ) g h k l =
      Additive.ofMul (OddEndpoint.correction s χ g h k l) := by
  rw [strong,last_coboundary s q hq he hχ,evaluate_const]

end Onsiteability.Density.Texture
