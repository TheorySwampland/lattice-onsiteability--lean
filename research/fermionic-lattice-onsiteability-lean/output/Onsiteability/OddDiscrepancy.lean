import Onsiteability.Crossing

/-!
# Equation (60) on a genuine nonsplit disk

The total interval discrepancy is the identity. On the actual left half
one shared Majorana gives precisely the crossing sign, even when the chosen
section has a nontrivial multiplier.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) {V : G →* U} {R : Region} {x m y z t w : Address}

theorem even_lift (he : Central e) (hv : Onsite e R V) {u : U} (hu : LocalEven R u)
    (g h : B) : act (V (lift s g) * V (lift s h)) u = act (V (lift s (g*h))) u := by
  rw [← map_mul,lift_mul,(he.inl _ _).eq,map_mul,← parityPower_map,hv.2]
  apply act_ignore
  rcases bit_cases (omega s g h) with h | h
  · rw [h, parityPower_one]
    exact Commute.one_left _
  · rw [h,parityPower_odd]
    exact hu.commutes_parity

theorem rotated_commute (hx : SpinTwist V x z) (hy : SpinTwist V y w) (g : G) :
    Commute (pairGate x y) (act (V g) (pairGate x y)) := by
  rw [hy.rotate]
  exact ((hx.pair g x y).mul_left (hy.pair g x y)).symm.mul_right (Commute.refl _)

theorem rotated_cross (hx : SpinTwist V x z) (hm : SpinTwist V m t)
    (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m) (g : G) :
    pairGate x y * act (V g) (pairGate x m) = -(act (V g) (pairGate x m) * pairGate x y) := by
  rw [hm.rotate,← mul_assoc,((hx.pair g x y).mul_left (hm.pair g x y)).symm.eq,
    mul_assoc,pair_shared hxy hxm hym,mul_neg,mul_assoc (majoranaTwist _ _ _ * majoranaTwist _ _ _)]

variable (χ : B → B → Bit)

theorem total (he : Central e) (hv : Onsite e R V)
    (hx : SpinTwist V x z) (hy : SpinTwist V y w)
    (ix : x ∈ R.1) (iy : y ∈ R.1) (g h k l : B) :
    delta (V ∘ lift s) (cord χ x y) (cord χ x y) g h k l = 1 := by
  simp only [delta,cord,Function.comp_apply]
  rw [even_lift s he hv (power_local (pair_local ix iy) _),← act_act,power_act,
    power_fix (rotated_commute hx hy _),mul_inv_cancel]

theorem discrepancy (he : Central e) (hv : Onsite e R V)
    (hx : SpinTwist V x z) (hm : SpinTwist V m t)
    (ix : x ∈ R.1) (im : m ∈ R.1) (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m)
    (g h k l : B) :
    delta (V ∘ lift s) (cord χ x y) (cord χ x m) g h k l =
      phase (crossingSign (χ g h) (χ k l)) := by
  simp only [delta,cord,Function.comp_apply]
  rw [even_lift s he hv (power_local (pair_local ix im) _),← act_act,power_act,
    power_anticomm (rotated_cross hx hm hxy hxm hym _),mul_inv_cancel_right]

end Onsiteability.OddEndpoint
