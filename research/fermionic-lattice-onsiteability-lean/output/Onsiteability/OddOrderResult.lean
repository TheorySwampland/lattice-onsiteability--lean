import Onsiteability.ScalarResult

/-! # The disk-level equivalence for every finite quotient of odd order -/

noncomputable section
namespace Onsiteability

open Face Density Density.Texture

variable {G B : Type} [Group G] [Group B] [Finite G] [Finite B]
  {e : Extension G B} {f : Family G}

/-- A quotient-only vanishing statement in degree three suffices.
The scalar comparison still uses the actual disk witness. -/
theorem atlas96_of_third (s : Section e) (he : Central e) (h : Admissible e f)
    (third : ∀ c : B → B → B → F₂, (∀ g h k l, d₃ Density.trivial c g h k l = 0) →
      ∃ a, ∀ g h k, c g h k = d₂ Density.trivial a g h k) :
    Vanishing s f ↔ StablyOnsite e f := by
  refine ⟨fun z ↦ ?_,necessity G B e he s f h⟩
  let _ := Fintype.ofFinite B
  obtain ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p⟩ := z.labelled_grid he h
  obtain ⟨x,y,c,l,_,closed,_⟩ := p.two_lifts h
  exact p.sufficient_of_third h he z ⟨x,y,c,l,(l.test 1).mpr (third _ closed)⟩

/-- The finite quotient need not be cyclic or abelian. -/
theorem atlas96_odd_order (s : Section e) (he : Central e)
    (h : Admissible e f) (odd : Odd (Nat.card B)) :
    Vanishing s f ↔ StablyOnsite e f := by
  refine ⟨fun z ↦ ?_,necessity G B e he s f h⟩
  let _ := Fintype.ofFinite B
  obtain ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p⟩ := z.labelled_grid he h
  obtain ⟨_,x,y,c,l,_⟩ := p.descent
  exact p.sufficient_of_third h he z ⟨x,y,c,l,l.odd_order 1 odd⟩

end Onsiteability
