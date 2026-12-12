import Onsiteability.BinaryRule

/-!
# Free-label edge fields for the comparison texture

The label at a site is read before the permutation. Thus the rotated
Majorana sign is ω(g,b), and the edge difference is t(g,b') - t(g,b).
This convention makes the final formulas directly usable by Density.Lifts.
-/

noncomputable section
namespace Onsiteability.Density.Texture

variable {B L : Type} [Group B] [MulAction B L] (q : L → B)
  (hq : ∀ g a, q (g • a) = g * q a) (χ : B → B → Bit)

def coeff (g h : B) : F₂ := (χ g h).toAdd

def point (g : B) : Bits L :=
  ⟨fun x ↦ coeff χ g (q (x 0)),{0},fun _ _ h ↦ congrArg (fun a ↦ coeff χ g (q a)) (h 0 (by simp))⟩

def edge (p : Point) : Bits L :=
  ⟨fun x ↦ coeff χ (q (x 0)) ((q (x 0))⁻¹ * q (x p)), {0,p},by
    intro x y h
    dsimp only
    rw [h 0 (by simp),h p (by simp)]⟩

def curl : Bits L := diff ey (edge q χ ex) + diff ex (edge q χ ey)

omit [Group B] [MulAction B L] in
@[simp] theorem eval_point (g : B) (x : Config L) :
    evaluate x (point q χ g) = coeff χ g (q (x 0)) := rfl

omit [MulAction B L] in
@[simp] theorem eval_edge (p : Point) (x : Config L) :
    evaluate x (edge q χ p) = coeff χ (q (x 0)) ((q (x 0))⁻¹ * q (x p)) := rfl

variable {χ}

theorem coeff_law (hχ : OddEndpoint.Closed χ) (g h k : B) :
    coeff χ g h + coeff χ (g*h) k = coeff χ h k + coeff χ g (h*k) :=
  congrArg Multiplicative.toAdd (hχ g h k)

theorem coeff_edge (hχ : OddEndpoint.Closed χ) (g a b : B) :
    coeff χ (g*a) ((g*a)⁻¹ * (g*b)) =
      coeff χ a (a⁻¹*b) + (coeff χ g b - coeff χ g a) := by
  have hh := coeff_law hχ g a (a⁻¹*b)
  rw [mul_inv_cancel_left] at hh
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,← add_sub_assoc]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

include hq

theorem point_law (hχ : OddEndpoint.Closed χ) (g h : B) :
    d₁ pull (point q χ) g h = const L (coeff χ g h) := by
  apply rule_ext
  intro x
  simp only [d₁,map_add,map_sub,evaluate_pull,eval_point,Pi.smul_apply,hq,evaluate_const]
  have he := coeff_law hχ g h (q (x 0))
  rw [sub_add_eq_add_sub,← he,add_sub_cancel_right]

theorem edge_pull (hχ : OddEndpoint.Closed χ) (g : B) (p : Point) :
    pull g (edge q χ p) = edge q χ p + diff p (point q χ g) := by
  apply rule_ext
  intro x
  simp only [map_add,evaluate_pull,eval_edge,Pi.smul_apply,hq,diff_eval,eval_point,translate,add_zero]
  exact coeff_edge hχ _ _ _

theorem curl_invariant (hχ : OddEndpoint.Closed χ) (g : B) :
    pull g (curl q χ) = curl q χ := by
  rw [curl,map_add,pull_diff,pull_diff,edge_pull q hq hχ,edge_pull q hq hχ,
    map_add,map_add,diff_comm ey ex,add_add_add_comm,field_plus,add_zero]

end Onsiteability.Density.Texture
