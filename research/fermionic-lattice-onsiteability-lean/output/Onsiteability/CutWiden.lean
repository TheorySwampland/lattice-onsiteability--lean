import Onsiteability.CutComposition

/-!
# Widening the band and evaluating an untouched cut

A larger right band absorbs a full piece of the old middle region.
The corresponding change in the dimension cancels the enlarged denominator.
-/

noncomputable section
namespace Onsiteability.Cut

variable {u : U} {L I O V W : Region}

theorem edge_fixed (fix : ∀ X ∈ localAlg L, conjugate u X = X)
    (io : Disjoint I O) (v : V ≤ I) (w : W ≤ O) (hl : L = V ⊔ W) :
    edge u L I O = localAlg V := by
  have hm : image u (localAlg L) = localAlg L := by
    ext X
    rw [mem_image]
    constructor
    · rintro ⟨Y,hy,rfl⟩
      rw [fix _ hy]
      exact hy
    · exact fun hx ↦ ⟨X,hx,fix _ hx⟩
  rw [edge,support,hm,hl,← local_sup,sup_assoc,sup_eq_right.mpr (localAlg_mono w)]
  exact intersection (local_sup I O) (graded_local I) (graded_local O) (local_pair io)
    (localAlg_mono v) (graded_local V)

theorem ratio_fixed (fix : ∀ X ∈ localAlg L, conjugate u X = X)
    (io : Disjoint I O) (v : V ≤ I) (w : W ≤ O) (hl : L = V ⊔ W) :
    ratio u L I O V = 1 := by
  have e : (states V : ℚ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  rw [ratio,edge_fixed fix io v w hl,local_finrank,Nat.cast_pow,div_self (pow_ne_zero 2 e)]

namespace Segment

variable {K M A P R B J Q T : Region}
  {M' L' A' I' O' P' R' B' J' Q' T' : Region}
  {D E : Region}
  (h : Segment u K M L A I O P R B J Q T)
  (h' : Segment u K M' L' A' I' O' P' R' B' J' Q' T')
  (jj : J ≤ J') (ij : Disjoint J' I) (de : M = D ⊔ E) (dj : D ≤ J') (ej : Disjoint J' E)

include h h' jj ij de dj ej

theorem widen :
    edge u B' J' T' = edge u B J T ⊔ localAlg D := by
  have a := edge_graded h.first.preserves B J T
  have c : edge u B J T ⊔ localAlg D ≤ localAlg J' :=
    sup_le ((edge_le ..).trans (localAlg_mono jj)) (localAlg_mono dj)
  have d : edge u A I P ⊔ localAlg E ≤ localAlg (I ⊔ E) :=
    (sup_le_sup (edge_le ..) le_rfl).trans (local_sup I E).le
  rw [← h'.last_factor,h.interval,de,← local_sup,sup_comm (edge u A I P) (edge u B J T),
    sup_sup_sup_comm]
  exact intersect_disjoint (disjoint_sup_right.mpr ⟨ij,ej⟩) c d (a.sup (graded_local D))

theorem widen_ratio (vd : Disjoint V D) :
    ratio u B' J' T' (V ⊔ D) = ratio u B J T V := by
  have jd : Disjoint J D :=
    h.middle.mono le_sup_right (le_sup_left.trans de.ge)
  have e : (states D : ℚ) ≠ 0 := by exact_mod_cast (states_pos D).ne'
  rw [ratio,ratio,widen h h' jj ij de dj ej,
    dimension_disjoint jd (edge_le ..) le_rfl (edge_graded h.first.preserves B J T) (graded_local D),
    local_finrank,states_sup vd,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_pow,
    mul_div_mul_right _ _ (pow_ne_zero 2 e)]

end Segment
end Onsiteability.Cut
