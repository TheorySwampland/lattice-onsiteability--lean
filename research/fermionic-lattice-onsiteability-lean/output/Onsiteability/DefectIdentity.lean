import Onsiteability.SectionOffset
import Onsiteability.AutomaticSupport

/-! # The full disk defects have trivial total associator -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}

theorem gamma_defect (he : Central e) {d : B → U} {R : Region}
    (hd : ∀ g, LocalEven R (d g)) (g h k : B) :
    gamma d (defect s (regionParity R) d) g h k = 1 := by
  let O := defect s (regionParity R) d
  let P := kernelRep R
  have p (x y : B) : O x y = d x * d y * (d (x*y))⁻¹ * (P (omega s x y))⁻¹ := by
    unfold O defect
    rw [mul_inv_rev,← mul_assoc]
    rfl
  let W := fun x y ↦ d x * d y * (d (x*y))⁻¹
  have mv (x y : B) (b : Bit) : Commute (P b)⁻¹ (W x y) :=
    ((((hd x).mul (hd y)).mul (hd (x*y)).inv).commutes_kernel b).inv_left
  have v : W g h * W (g*h) k = act (d g) (W h k) * W g (h*k) := by
    unfold W act
    rw [mul_assoc g h k]
    group
  have α : act (d g) (P (omega s h k))⁻¹ = (P (omega s h k))⁻¹ := by
    have eq : Commute (d g) (P (omega s h k))⁻¹ :=
      ((hd g).commutes_kernel _).inv_left.symm
    rw [act,eq.eq,mul_inv_cancel_right]
  have β : (P (omega s g h))⁻¹ * (P (omega s (g*h) k))⁻¹ =
      (P (omega s h k))⁻¹ * (P (omega s g (h*k)))⁻¹ := by
    rw [← mul_inv_rev,← mul_inv_rev,← map_mul,← map_mul,mul_comm (omega s (g*h) k),
      mul_comm (omega s g (h*k)),omega_cocycle s he]
  have eq : O g h * O (g*h) k = act (d g) (O h k) * O g (h*k) := by
    have e (x y : B) : O x y = W x y * (P (omega s x y))⁻¹ := p x y
    rw [e,e,e,e,act_mul,α,interchange (mv (g*h) k _),interchange (mv g (h*k) _),β,v]
  exact mul_inv_eq_one.mpr eq

theorem Restriction.Agrees.full_associator (he : Central e) {D : Disk} {r : ℕ}
    {a : Restriction B} {F : Family G} (ha : a.Agrees D r F s) (g h k : B) :
    gamma a.disk (a.omegaBoundary D r F s) g h k = 1 :=
  gamma_defect he (fun x ↦ (ha.2 x).1.1.localEven) g h k

end Onsiteability
