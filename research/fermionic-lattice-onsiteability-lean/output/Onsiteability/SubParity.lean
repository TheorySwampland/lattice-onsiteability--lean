import Onsiteability.KleinTransport

/-! # Internal and complementary parity operators in a finite region -/

noncomputable section
namespace Onsiteability.Cut

structure InternalParity (C : Algebra) (p : U) : Prop where
  mem : p.val ∈ C
  even : IsEven p.val
  square : p*p = 1
  pass : ∀ X ∈ C, p.val * X = grade X * p.val

variable {R A B : Region} {C : Algebra} {p s t : U}

theorem local_parity (R : Region) : InternalParity (localAlg R) (regionParity R) :=
  ⟨(regionParity_local R).1,(regionParity_local R).2,regionParity_square _,
    fun _ hx ↦ parity_pass hx⟩

theorem has_internal (c : C ≤ localAlg R) (hc : Graded C) {V : Region}
    (f : localAlg V ≃⋆ₐ[ℂ] C) : ∃ p, InternalParity C p := by
  obtain ⟨p,a,b,d,e⟩ := factor_parity c hc f
  exact ⟨p,a,b,d,e⟩

theorem involution_product (hs : s*s = 1) (ht : t*t = 1) (h : Commute s t) :
    (s*t)*(s*t) = 1 := by rw [mul_assoc,← mul_assoc t,h.symm.eq,mul_assoc s t,ht,mul_one,hs]

theorem even_product (hs : IsEven s.val) (ht : IsEven t.val) : IsEven (s*t).val := by
  change grade (s.val*t.val) = s.val*t.val
  rw [map_mul,hs,ht]

theorem odd_product (hs : IsEven s.val) (ht : IsOdd t.val) : IsOdd (s*t).val := by
  change grade (s.val*t.val) = -(s.val*t.val)
  rw [map_mul,hs,ht,mul_neg]

namespace InternalParity

variable (c : C ≤ localAlg R) (h : InternalParity C p)
include c h

theorem localEven : LocalEven R p := ⟨c h.mem,h.even⟩

theorem remainder : LocalEven R (regionParity R * p) :=
  (regionParity_local R).mul (h.localEven c)

theorem remainder_square : (regionParity R * p) * (regionParity R * p) = 1 :=
  involution_product (regionParity_square R) h.square (h.localEven c).commutes_parity

theorem remainder_commute (X : Op) (hx : X ∈ C) :
    Commute (regionParity R * p).val X := by
  change (regionParity R).val * p.val * X = X * ((regionParity R).val * p.val)
  rw [mul_assoc,h.pass X hx,← mul_assoc,← pass_parity (c hx),mul_assoc]

theorem joint (ra : Disjoint R A) :
    InternalParity (C ⊔ localAlg A) (p*regionParity A) := by
  have hp := h.localEven c
  have hc : Commute p (regionParity A) :=
    hp.commute (regionParity_local A) (Prod.disjoint_iff.mp ra)
  have l := show C ≤ C ⊔ localAlg A from le_sup_left
  have r := show localAlg A ≤ C ⊔ localAlg A from le_sup_right
  refine ⟨mul_mem (l h.mem) (r (regionParity_local A).1),even_product h.even (regionParity_local A).2,
    involution_product h.square (regionParity_square _) hc,fun X hx ↦ ?_⟩
  have main {Y : Op} (hy : Y ∈ C) :
      (p*regionParity A).val * Y = grade Y * (p*regionParity A).val := by
    change p.val * (regionParity A).val * Y = grade Y * (p.val * (regionParity A).val)
    rw [mul_assoc,(parity_external ra.symm (c hy)).eq,← mul_assoc,h.pass Y hy,mul_assoc]
  have aux {Y : Op} (hy : Y ∈ localAlg A) :
      (p*regionParity A).val * Y = grade Y * (p*regionParity A).val := by
    change p.val * (regionParity A).val * Y = grade Y * (p.val * (regionParity A).val)
    rw [mul_assoc,parity_pass hy,← mul_assoc,(external ra hp.1 hp.2 (graded_local A Y hy)).eq,mul_assoc]
  suffices Crosses grade (p*regionParity A).val X from this.1
  apply crosses_adjoin _ _ _ (le_adjoin C (localAlg A) hx)
  rintro Y (hy|hy)
  · exact ⟨main hy,main (star_mem hy)⟩
  · exact ⟨aux hy,aux (star_mem hy)⟩

theorem twist_commute (rb : Disjoint R B) (ht : t.val ∈ localAlg B) (ho : IsOdd t.val)
    (X : Op) (hx : X ∈ C) : Commute (p*t).val X := by
  have e := ((local_pair rb) _ ht X (c hx)).2 ho
  have a : p.val * grade X = X * p.val := by
    have e' := congrArg grade (h.pass X hx)
    rw [map_mul,map_mul,h.even,twice (c hx)] at e'
    exact e'
  change p.val * t.val * X = X * (p.val * t.val)
  rw [mul_assoc,e,← mul_assoc,a,mul_assoc]

end InternalParity
end Onsiteability.Cut
