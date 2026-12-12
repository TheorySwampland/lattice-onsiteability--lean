import Onsiteability.IntervalDifference

/-!
# Change of the binary three-cocycle for different interval representatives

The degree of the quotient is read off from the operator itself.
No choice of phases of its two endpoint factors enters the formula.
-/

noncomputable section
namespace Onsiteability

variable {B : Type} [Group B]

/-- The binary coboundary in the order of the numerator of (45).
Inversion is the identity on the coefficient group. -/
def binaryBoundary (χ : B → B → Bit) (g h k : B) :=
  χ g h * χ (g*h) k * (χ h k * χ g (h*k))⁻¹

theorem binary_closed_iff {χ : B → B → Bit} :
    OddEndpoint.Closed χ ↔ ∀ g h k, binaryBoundary χ g h k = 1 := by
  simp only [OddEndpoint.Closed,binaryBoundary,mul_inv_eq_one]

theorem gamma_change {A : Type} [Group A] (D : B → A) (O P : B → B → A)
    (g h k : B) :
    gamma D (fun x y ↦ P x y * O x y) g h k =
      (P g h * act (O g h) (P (g*h) k)) * gamma D O g h k *
        (act (D g) (P h k) * act (act (D g) (O h k)) (P g (h*k)))⁻¹ := by
  unfold gamma act
  group

namespace IntervalChoice
variable {G : Type} [Group G] {e : Extension G B} {s : Section e} {F : Family G}
  {D : Disk} {I : Arc} {r : ℕ} {a b : Restriction B}
  {i j : IntervalChoice B} {χ : B → B → Bit} {d : B → B → B → Bit}

theorem degree_change (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hf : i.Factors a D r I F.cell) {P : B → B → U}
    (p : ∀ g h, ∃ x y : U, EndpointPair (a.cut.capRegion D r F.cell I.start)
      (a.cut.capRegion D r F.cell (I.start+I.length)) x y ∧ P g h = x*y)
    (hp : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start) (P g h) (χ g h))
    (v : ∀ g h k, EndDegree (a.cut.capRegion D r F.cell I.start)
      (gamma a.disk (i.interval a D r I) g h k) (d g h k)) (g h k : B) :
    EndDegree (a.cut.endpoint D r F.cell I.start)
      (gamma a.disk (fun x y ↦ P x y * i.interval a D r I x y) g h k)
      (d g h k * binaryBoundary χ g h k) := by
  have geo := a.cut.geometric F.cell D r
  have b₁ := (hp g h).inclusion hd hI (p g h)
  have b₂ := (hp (g*h) k).wider hd hI (p (g*h) k) (hf.interval_range g h) (by omega)
  have b₃ := (hp h k).wider hd hI (p h k) (ha.2 g).1.both (by omega)
  have b₄ := (hp g (h*k)).wider hd hI (p g (h*k))
    ((ha.2 g).1.both.act (hf.interval_range h k) geo) (by omega)
  have b₅ := (v g h k).inclusion hd hI (gamma_factors he hd hI ha hb hf g h k)
  rw [gamma_change,show d g h k * binaryBoundary χ g h k =
      χ g h * χ (g*h) k * d g h k * (χ h k * χ g (h*k))⁻¹ by
    unfold binaryBoundary; ac_rfl]
  exact ((b₁.mul b₂).mul b₅).mul (b₃.mul b₄).inv

theorem compare_degree (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (ha' : b.Agrees D r F s) (hb' : b.BoundaryValid D r F s)
    (ec : b.cut = a.cut) (ed : b.disk = a.disk)
    (hf : i.Factors a D r I F.cell) (hj : j.Factors b D r I F.cell)
    (p : ∀ g h, EndDegree (a.cut.capRegion D r F.cell I.start)
      (j.interval b D r I g h * (i.interval a D r I g h)⁻¹) (χ g h))
    (v : ∀ g h k, EndDegree (a.cut.capRegion D r F.cell I.start)
      (gamma a.disk (i.interval a D r I) g h k) (d g h k))
    {d' : B → B → B → Bit}
    (v' : ∀ g h k, EndDegree (b.cut.capRegion D r F.cell I.start)
      (gamma b.disk (j.interval b D r I) g h k) (d' g h k)) (g h k : B) :
    d' g h k = d g h k * binaryBoundary χ g h k := by
  have q := (v' g h k).inclusion hd hI (gamma_factors he hd hI ha' hb' hj g h k)
  rw [ec,ed] at q
  have w := degree_change he hd hI ha hb hf (difference_factors hd hI hb hb' ec ed hf hj) p v g h k
  simp only [inv_mul_cancel_right] at w
  exact q.unique w

end IntervalChoice
end Onsiteability
