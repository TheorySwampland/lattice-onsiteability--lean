import Onsiteability.RecodeCircuit
import Onsiteability.PentagonEdge

/-! # Covariance of the actual noncommutative disk and interval formulas -/

noncomputable section
namespace Onsiteability
open Pentagon

variable {A B G : Type} [Group A] [Group B] [Group G] {e : Extension G B}
  (w : A) (D : B → A) (O L : B → B → A) (Γ : B → B → B → A)

theorem recode_defect (s : Section e) {P : A} (h : act w P = P) (g k : B) :
    defect s P (fun b ↦ act w (D b)) g k = act w (defect s P D g k) := by
  have e (i : Bit) : act w (parityPower P i) = parityPower P i := by
    rcases bit_cases i with rfl|rfl <;> simp [h]
  rw [defect,defect,act_mul,act_mul,act_inv,act_mul,e]

theorem recode_gamma (g h k : B) :
    gamma (fun b ↦ act w (D b)) (fun a b ↦ act w (O a b)) g h k =
      act w (gamma D O g h k) := by
  simp only [gamma,act_mul w,act_inv w,act_interchange w]

theorem recode_delta (g h k l : B) :
    delta (fun b ↦ act w (D b)) (fun a b ↦ act w (O a b)) (fun a b ↦ act w (L a b)) g h k l =
      act w (delta D O L g h k l) := by
  simp only [delta,act_mul w,act_inv w,act_interchange w]

theorem recode_nu (g h k l : B) :
    nu (fun b ↦ act w (D b)) (fun a b ↦ act w (O a b)) (fun a b ↦ act w (L a b))
      (fun a b c ↦ act w (Γ a b c)) g h k l = act w (nu D O L Γ g h k l) := by
  simp only [nu,numerator,denominator,delta,act_mul w,act_inv w,act_interchange w]

theorem PlaneValue.fixed {F : Family G} {g : G} {X Y : Op} {u : U}
    (hv : PlaneValue F g X Y) (h : Admissible e F)
    (fix : ∀ S : Finset Site, ∀ Z ∈ localAlg (S.sup F.cell.net), conjugate u Z = Z)
    (hx : conjugate u X = X) : conjugate u Y = Y := by
  obtain ⟨N,m⟩ := hv
  obtain ⟨M,_,a⟩ := h
  obtain ⟨L,hL⟩ := compatible_large F.cell.positive (max N M)
  obtain ⟨v,z⟩ := max_le_iff.mp hL.2.1
  have hw : conjugate u (F.op L g).val = (F.op L g).val :=
    fix (torus L) _ ((a L ⟨hL.1,z,hL.2.2⟩).1 g).2.local_value.1
  rw [← m L ⟨hL.1,v,hL.2.2⟩,conjugate_apply (F.op L g),map_mul,map_mul,map_star,hw,hx]

end Onsiteability
