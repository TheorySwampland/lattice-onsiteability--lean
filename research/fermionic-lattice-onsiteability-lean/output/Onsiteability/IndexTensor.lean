import Onsiteability.TraceTensor

/-!
# Stacking and ordinary matrix amplification for the actual cut test

For bounded-support even unitaries on two disjoint mixed systems, the
finite double overlap factors exactly. In particular the full cut test is
unchanged by adding any disjoint spectator registers. This is an assertion
about the raw finite-ring definition before passing to a QCA classification.
-/

noncomputable section
namespace Onsiteability

variable {R T A B P Q : Region} {u v w z : U}

theorem conjugate_tensor (hd : Disjoint R T) (hu : LocalEven R u) (hw : LocalEven T w)
    {X Y : Op} (hx : X ∈ localAlg R) (hy : Y ∈ localAlg T) :
    conjugate (u*w)⁻¹ (X*Y) = conjugate u⁻¹ X * conjugate w⁻¹ Y := by
  rw [mul_inv_rev,conjugate_mul,map_mul,hu.inv.fixes (Prod.disjoint_iff.mp hd) hy,map_mul,
    hw.inv.fixes (Prod.disjoint_iff.mp hd.symm) (hu.inv.ad_mem hx)]

namespace TraceBasis
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
  (a : TraceBasis A I) (b : TraceBasis B J) (p : TraceBasis P K) (q : TraceBasis Q M)

theorem overlap_tensor (hd : Disjoint R T) (ha : A ≤ R) (hb : B ≤ R) (hp : P ≤ T) (hq : Q ≤ T)
    (hu : LocalEven R u) (hv : LocalEven R v) (hw : LocalEven T w) (hz : LocalEven T z) :
    (a.tensor p (hd.mono ha hp)).overlap (b.tensor q (hd.mono hb hq))
      (R ⊔ T) (u*w) (v*z) = a.overlap b R u v * p.overlap q T w z := by
  have he (i : I) (j : J) (k : K) (l : M) :
      ‖normalizedTrace (R ⊔ T) (star (conjugate (u*w)⁻¹ (a.E i * p.E k)) *
        conjugate (v*z)⁻¹ (b.E j * q.E l))‖^2 =
      ‖normalizedTrace R (star (conjugate u⁻¹ (a.E i)) * conjugate v⁻¹ (b.E j))‖^2 *
      ‖normalizedTrace T (star (conjugate w⁻¹ (p.E k)) * conjugate z⁻¹ (q.E l))‖^2 := by
    have h₁ := localAlg_mono ha (a.mem i)
    have h₂ := localAlg_mono hb (b.mem j)
    have h₃ := localAlg_mono hp (p.mem k)
    have h₄ := localAlg_mono hq (q.mem l)
    rw [conjugate_tensor hd hu hw h₁ h₃,conjugate_tensor hd hv hz h₂ h₄,
      pairing_product hd (hu.inv.ad_mem h₁) (hv.inv.ad_mem h₂) (hw.inv.ad_mem h₃)
        (hz.inv.ad_mem h₄),norm_mul,mul_pow]
  simp only [overlap,tensor,Fintype.sum_prod_type,he]
  rw [Finset.sum_mul]
  refine Finset.sum_congr (M := ℝ) (s₁ := (Finset.univ : Finset I)) rfl ?_
  intro i _
  rw [Finset.sum_comm,Finset.sum_mul]
  simp only [Finset.mul_sum]

end TraceBasis

theorem normalizedOverlap_tensor (hd : Disjoint R T) (ha : A ≤ R) (hb : B ≤ R)
    (hp : P ≤ T) (hq : Q ≤ T) (hu : LocalEven R u) (hv : LocalEven R v)
    (hw : LocalEven T w) (hz : LocalEven T z) :
    normalizedOverlapSq (R ⊔ T) (A ⊔ P) (B ⊔ Q) (u*w) (v*z) =
      normalizedOverlapSq R A B u v * normalizedOverlapSq T P Q w z := by
  simpa only [TraceBasis.overlap_eq] using TraceBasis.overlap_tensor
    (TraceBasis.standard A) (TraceBasis.standard B) (TraceBasis.standard P)
    (TraceBasis.standard Q) hd ha hb hp hq hu hv hw hz

theorem overlapIndex_tensor (hd : Disjoint R T) (ha : A ≤ R) (hb : B ≤ R)
    (hp : P ≤ T) (hq : Q ≤ T) (hu : LocalEven R u) (hw : LocalEven T w) :
    overlapIndex (R ⊔ T) (A ⊔ P) (B ⊔ Q) (u*w) = overlapIndex R A B u * overlapIndex T P Q w := by
  have he₁ := normalizedOverlap_tensor hd ha hb hp hq hu (LocalEven.one _) hw (LocalEven.one _)
  have he₂ := normalizedOverlap_tensor hd ha hb hp hq (LocalEven.one _) hu (LocalEven.one _) hw
  rw [one_mul] at he₁ he₂
  rw [overlapIndex,overlapIndex,overlapIndex,he₁,he₂,← div_mul_div_comm,
    Real.sqrt_mul (div_pos (normalizedOverlap_pos _ _ _ _ _) (normalizedOverlap_pos _ _ _ _ _)).le]

/-- Extra registers can be allocated differently to the two windows and
to the rest of the ring. Their identity action contributes index one. -/
theorem overlapIndex_padding (hd : Disjoint R T) (ha : A ≤ R) (hb : B ≤ R)
    (hp : P ≤ T) (hq : Q ≤ T) (hu : LocalEven R u) :
    overlapIndex (R ⊔ T) (A ⊔ P) (B ⊔ Q) u = overlapIndex R A B u := by
  have h := overlapIndex_tensor hd ha hb hp hq hu (LocalEven.one T)
  have ht : overlapIndex T P Q 1 = 1 :=
    (indexOneAt_iff _ _ _ _).mp (indexOneAt_identity _ _ _)
  rwa [mul_one,ht,mul_one] at h

theorem indexOneAt_padding (hd : Disjoint R T) (ha : A ≤ R) (hb : B ≤ R)
    (hp : P ≤ T) (hq : Q ≤ T) (hu : LocalEven R u) :
    IndexOneAt (R ⊔ T) (A ⊔ P) (B ⊔ Q) u ↔ IndexOneAt R A B u := by
  rw [indexOneAt_iff,indexOneAt_iff,overlapIndex_padding hd ha hb hp hq hu]

end Onsiteability
