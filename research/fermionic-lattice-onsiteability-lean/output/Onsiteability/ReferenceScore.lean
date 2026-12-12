import Onsiteability.ZoneScore

/-! # A stationary reference has a well-defined parity sign on an enlarged cap -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}
open Plaquette
variable {D : Region} {T : Finset J} {w₀ : J → F₂}

theorem Cut.Normalizes.enlarge (s : Normalizes u S) (m : ∀ i, Normalizes u (K i))
    (T : Finset J) : Normalizes u (S ⊔ T.sup K) := by
  have h : Carries u (S ⊔ T.sup K) (S ⊔ T.sup K) :=
    s.carries.sup (Carries.family (fun i _ ↦ (m i).carries))
  have a : Carries u⁻¹ (S ⊔ T.sup K) (S ⊔ T.sup K) :=
    s.inv.carries.sup (Carries.family (fun i _ ↦ (m i).inv.carries))
  exact le_antisymm (image_le h) (le_image a)

theorem Cut.Normalizes.has_degree (s : Normalizes u S) (m : IsEven u.val) :
    ∃ b : F₂, EndDegree S u (Multiplicative.ofAdd b) := by
  rcases s.sign (preserves_even m) with h|h
  · have e : u * regionParity S * u⁻¹ = regionParity S := Subtype.ext h
    have c : Commute u (regionParity S) := mul_inv_eq_iff_eq_mul.mp e
    exact ⟨0,by rw [EndDegree,show Multiplicative.ofAdd (0 : F₂) = 1 from rfl,bitSign_one,map_one,
      one_mul,Pentagon.act_comm c.symm]⟩
  · have e : u * regionParity S * u⁻¹ = phase (-1) * regionParity S := by
      rw [phase_negative,neg_mul,one_mul]
      exact Subtype.ext h
    have b := mul_inv_eq_iff_eq_mul.mp e
    refine ⟨1,?_⟩
    change regionParity S * u * (regionParity S)⁻¹ = sg 1 * u
    rw [mul_inv_eq_iff_eq_mul,sg_one,neg_mul,one_mul,neg_mul,b,phase_negative,neg_mul,one_mul,
      neg_mul,neg_neg]

theorem boson_fixed {X : Op} (b : R.1 = ∅) (x : X ∈ localAlg R) (S : Region) :
    conjugate (regionParity S) X = X := by
  have d : Separate (S.1,∅) R := by simp [Separate,b]
  exact (regionParity_local (S.1,∅)).fixes d x

theorem Profile.with_target (h : Profile p K u a)
    (d : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (sub : T.sup K ≤ S) (off : ∀ i, i ∉ T → Disjoint S (K i))
    (bos : R.1 = ∅) (norm : Normalizes v S) (even : IsEven v.val)
    (x y : I) (m : conjugate v (p.P x) = p.P y) :
    conjugate (u*v) (p.P x) = p.P y ∧ ∃ z, ColumnGrade S (p.P x) (u*v) z := by
  obtain ⟨b,e⟩ := norm.has_degree even
  have f : ColumnGrade S (p.P x) v b := congrArg (fun a : U ↦ a.val * p.P x) e
  have t := h.cap d sub off (fun j ↦ boson_fixed bos (p.mem j) S) y
  exact ⟨by rw [conjugate_mul,m,h.fixed],_,t.mul f m⟩

end Onsiteability
