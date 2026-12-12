import Onsiteability.TextureField

/-!
# A fixed binary phase density and its first lift

Formula (6) is evaluated at the output of the label permutation. Pulling
back to the input acts on the edge fields in its first term. It does not
act on the input-label rotation sign. The curl is invariant.
-/

noncomputable section
namespace Onsiteability.Density.Texture

variable {B L : Type} [Group B] [MulAction B L]
  (q : L → B) (hq : ∀ g a, q (g • a) = g * q a) (χ ω : B → B → Bit)

/-- The polar part from the ordered product of edge gates. -/
def word (g : B) : Bits L :=
  (pull g (edge q χ ex) + pull g (edge q χ ey)) ⊙ diff ex (diff ey (point q χ g)) +
    diff ex (point q χ g) ⊙ diff ey (point q χ g)

/-- Contribution of conjugating the site Majoranas by the representation. -/
def rotation (g : B) : Bits L := point q ω g ⊙ curl q χ

def sigma (g : B) : Bits L := word q χ g + rotation q χ ω g

def gateFlux (p : Point) (g h : B) : Bits L :=
  pull h (point q χ g) ⊙ diff p (point q χ h)

def parityFlux (p : Point) (g h : B) : Bits L :=
  const L (coeff ω g h) ⊙ edge q χ p

def flux (p : Point) (g h : B) : Bits L :=
  gateFlux q χ p g h + parityFlux q χ ω p g h

def second (g h k : B) : Bits L :=
  const L (coeff χ g h + coeff ω g h) ⊙ point q χ k

/-- The ring calculation before the two-torsion identity is used. -/
theorem word_change (a b u w : Bits L) :
    ((a+b) ⊙ diff ex (diff ey w) + diff ex w ⊙ diff ey w) -
      ((a + diff ex u + (b + diff ey u)) ⊙ (diff ex (diff ey u) + diff ex (diff ey w)) +
        (diff ex u + diff ex w) ⊙ (diff ey u + diff ey w)) +
      ((a + diff ex u + (b + diff ey u)) ⊙ diff ex (diff ey u) +
        diff ex u ⊙ diff ey u) =
    diff ex (u ⊙ diff ey w) + diff ey (u ⊙ diff ex w) := by
  rw [← polarization,← field_minus ((diff ex u + diff ey u) ⊙ diff ex (diff ey w) + _)]
  apply rule_ext
  intro x
  simp only [map_add,map_neg,map_sub,eval_prod]
  ring

variable {χ ω}
include hq

theorem point_diff (hχ : OddEndpoint.Closed χ) (p : Point) (g h : B) :
    diff p (point q χ (g*h)) = diff p (pull h (point q χ g)) + diff p (point q χ h) := by
  have hh := congrArg (diff p) (point_law q hq hχ g h)
  rw [d₁,map_add,map_sub,diff_const,sub_add_eq_add_sub,sub_eq_zero] at hh
  exact hh.symm.trans (add_comm _ _)

theorem edge_double (hχ : OddEndpoint.Closed χ) (g h : B) (p : Point) :
    pull (g*h) (edge q χ p) = pull h (edge q χ p) + diff p (pull h (point q χ g)) := by
  rw [mul_pull,end_mul,edge_pull q hq hχ g,map_add,pull_diff]

theorem word_law (hχ : OddEndpoint.Closed χ) (g h : B) :
    d₁ pull (word q χ) g h =
    diff ex (gateFlux q χ ey g h) + diff ey (gateFlux q χ ex g h) := by
  simp only [d₁,word,map_add,pull_prod,pull_diff,← end_mul (pull h) (pull g),← mul_pull,
    edge_double q hq hχ g h,point_diff q hq hχ _ g h]
  exact word_change _ _ _ _

theorem rotation_law (hχ : OddEndpoint.Closed χ) (hw : OddEndpoint.Closed ω) (g h : B) :
    d₁ pull (rotation q χ ω) g h =
    diff ex (parityFlux q χ ω ey g h) + diff ey (parityFlux q χ ω ex g h) := by
  change d₁ pull (rotation q χ ω) g h =
    diff ex (const L (coeff ω g h) ⊙ edge q χ ey) +
    diff ey (const L (coeff ω g h) ⊙ edge q χ ex)
  rw [diff_const_prod,diff_const_prod,← point_law q hq hw,d₁,d₁,rotation,rotation,
    rotation,pull_prod,curl_invariant q hq hχ]
  apply rule_ext
  intro x
  simp only [curl,map_add,map_sub,eval_prod]
  ring

theorem sigma_law (hχ : OddEndpoint.Closed χ) (hw : OddEndpoint.Closed ω) (g h : B) :
    d₁ pull (sigma q χ ω) g h =
    diff ex (flux q χ ω ey g h) + diff ey (flux q χ ω ex g h) := by
  have he : d₁ pull (sigma q χ ω) g h =
      d₁ pull (word q χ) g h + d₁ pull (rotation q χ ω) g h := by
    simp only [d₁,sigma,map_add]
    abel
  rw [he,word_law q hq hχ,rotation_law q hq hχ hw,flux,flux,map_add,map_add,add_add_add_comm]

end Onsiteability.Density.Texture
