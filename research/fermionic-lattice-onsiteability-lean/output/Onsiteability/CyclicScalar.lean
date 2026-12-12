import Onsiteability.FullScalar
import Onsiteability.Cyclic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Unconditional scalar class cancellation for cyclic quotients

For a full scalar model with a free label coordinate the degree-four test
is automatic if the finite quotient is cyclic. No statement here gives the
reduction of a general lattice action to this full scalar model.
-/

noncomputable section
namespace Onsiteability

/-- Division by a positive integer in the precise coefficient group of phases. -/
theorem angle_divisible (n : ℕ) (hn : 0 < n) (z : Angle) : ∃ w : Angle, n • w = z := by
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z.toMul.val).mp (CStarRing.norm_coe_unitary z.toMul)
  let u := Complex.exp (((t / n : ℝ) : ℂ) * Complex.I)
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_pow, Complex.ofReal_one]
  let w : Phase := ⟨u,(mul_comm _ _).trans hu,hu⟩
  refine ⟨Additive.ofMul w,Additive.toMul.injective ?_⟩
  rw [toMul_nsmul]
  apply Subtype.ext
  change (w^n).val = _
  have hpow : (w^n).val = w.val^n := map_pow (unitary ℂ).subtype w n
  rw [hpow]
  change u^n = z.toMul.val
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold u
  rw [← Complex.exp_natCast_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    ← mul_assoc, mul_div_cancel₀ _ hne, ht]

/-- A finite cyclic quotient has no remaining scalar obstruction in the
specified periodic full-label model. Parity and lifts are still exact. -/
theorem cyclic_scalar_onsite {G B X : Type} [Group G] [Group B] [MulAction B X]
    [Finite B] [IsCyclic B] {e : Extension G B} {F : Family G}
    {d : B → Density.Rule X Angle}
    (ha : Admissible e F) (hs : FullScalar e F d)
    (o : X) (base : X → B) (hbase : ∀ g x, base (g • x) = g * base x) :
    StablyOnsite e F := by
  classical
  let _ := Fintype.ofFinite B
  refine full_scalar_sufficient ha hs o base hbase (fun z a b c hl ↦ ?_)
  exact Density.Cyclic.primitive₄ (angle_divisible _ Fintype.card_pos) _ (hl.cocycle o)

end Onsiteability
