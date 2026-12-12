import Onsiteability.TextureDensity

/-!
# Second spatial lift and the exact comparison class

Use the right action on input fields throughout. The second lift is the
binary cup product (χ + ω) ∪ t. Its third coboundary is literally constant
on all fields, before passing to cohomology.
-/

noncomputable section
namespace Onsiteability.Density.Texture

variable {B L : Type} [Group B] [MulAction B L] (q : L → B)
  (hq : ∀ g a, q (g • a) = g * q a) {χ ω : B → B → Bit}

theorem coeff_cycle (hw : OddEndpoint.Closed ω) (g h k : B) :
    coeff ω h k - coeff ω (g*h) k + coeff ω g (h*k) = coeff ω g h := by
  rw [sub_add_eq_add_sub,← coeff_law hw,add_sub_cancel_right]

include hq

theorem point_sum (hχ : OddEndpoint.Closed χ) (g h : B) :
    point q χ (g*h) = pull h (point q χ g) + point q χ h - const L (coeff χ g h) := by
  rw [← point_law q hq hχ g h,d₁]
  abel

theorem gateFlux_law (hχ : OddEndpoint.Closed χ) (p : Point) (g h k : B) :
    d₂ pull (gateFlux q χ p) g h k =
    const L (coeff χ g h) ⊙ diff p (point q χ k) := by
  simp only [d₂,gateFlux,point_sum q hq hχ g h,point_diff q hq hχ p h k,
    map_sub,map_add,pull_const,pull_prod,pull_diff,← end_mul (pull k) (pull h),← mul_pull]
  apply rule_ext
  intro x
  simp only [map_sub,map_add,eval_prod]
  ring

theorem parityFlux_law (hχ : OddEndpoint.Closed χ) (hw : OddEndpoint.Closed ω)
    (p : Point) (g h k : B) :
    d₂ pull (parityFlux q χ ω p) g h k =
    const L (coeff ω g h) ⊙ diff p (point q χ k) := by
  have he : d₂ pull (parityFlux q χ ω p) g h k =
      -(const L (coeff ω g h) ⊙ diff p (point q χ k)) := by
    simp only [d₂,parityFlux,pull_prod,pull_const,edge_pull q hq hχ]
    apply rule_ext
    intro x
    simp only [map_add,map_sub,map_neg,eval_prod,evaluate_const]
    rw [← sub_mul,← add_mul,coeff_cycle hw]
    ring
  exact he.trans (field_minus _)

theorem flux_law (hχ : OddEndpoint.Closed χ) (hw : OddEndpoint.Closed ω)
    (p : Point) (g h k : B) :
    d₂ pull (flux q χ ω p) g h k = diff p (second q χ ω g h k) := by
  unfold flux second
  rw [d₂_add,gateFlux_law q hq hχ,parityFlux_law q hq hχ hw,diff_const_prod]
  apply rule_ext
  intro x
  simp only [map_add,eval_prod,evaluate_const,add_mul]

theorem second_law (hχ : OddEndpoint.Closed χ) (hw : OddEndpoint.Closed ω) (g h k l : B) :
    d₃ pull (second q χ ω) g h k l =
    const L ((coeff χ g h + coeff ω g h) * coeff χ k l) := by
  have he : coeff χ h k + coeff ω h k - (coeff χ (g*h) k + coeff ω (g*h) k) +
      (coeff χ g (h*k) + coeff ω g (h*k)) = coeff χ g h + coeff ω g h := by
    rw [← coeff_cycle hχ g h k,← coeff_cycle hw g h k]
    abel
  have ht := point_law q hq hχ k l
  apply rule_ext
  intro x
  simp only [d₃,second,pull_prod,pull_const,map_add,map_sub,eval_prod,evaluate_const]
  rw [← sub_mul,← add_mul,he,← mul_sub,← mul_add]
  exact congrArg ((coeff χ g h + coeff ω g h) * ·) (congrArg (evaluate x) ht)

end Onsiteability.Density.Texture
