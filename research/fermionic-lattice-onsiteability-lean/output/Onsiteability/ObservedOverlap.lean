import Onsiteability.DropFactor
import Onsiteability.BandIntersection

/-! # Comparing trace-dual overlaps to the actual inverse-conjugation test -/

noncomputable section
namespace Onsiteability
open Cut

variable {R A B : Region} {u : U}

theorem Cut.acts_inside (hu : u.val ∈ localAlg R) (a : A ≤ R) : Carries u A R := by
  intro X hx
  rw [conjugate_apply]
  exact mul_mem (mul_mem hu (localAlg_mono a hx)) (star_mem hu)

theorem Cut.trace_inside (hu : u.val ∈ localAlg R) {X : Op} (hx : X ∈ localAlg R) :
    normalizedTrace R (conjugate u X) = normalizedTrace R X := by
  rw [normalizedTrace,patchTrace_conjugate hu hx,normalizedTrace]

namespace TraceBasis
variable {I J : Type} [Fintype I] [Fintype J] (p : TraceBasis A I) (q : TraceBasis B J)

def paired (a : A ≤ R) : DualBasis R (localAlg A) I where
  E := p.E
  F i := star (p.E i)
  left := p.mem
  right i := star_mem (p.mem i)
  dual i j := (normalizedTrace_restrict a (mul_mem (star_mem (p.mem i)) (p.mem j))).trans (p.orth i j)
  size := p.size.trans (local_finrank A).symm
  ambient := localAlg_mono a

def moved (a : A ≤ R) (hu : u.val ∈ localAlg R) :
    DualBasis R (Cut.image u (localAlg A)) I where
  E i := conjugate u (p.E i)
  F i := star (conjugate u (p.E i))
  left i := Cut.mem_image.mpr ⟨_,p.mem i,rfl⟩
  right i := star_mem (show conjugate u (p.E i) ∈ Cut.image u (localAlg A) from
    Cut.mem_image.mpr ⟨_,p.mem i,rfl⟩)
  dual i j := by
    rw [← map_star (conjugate u),← map_mul,trace_inside hu
      (localAlg_mono a (mul_mem (star_mem (p.mem i)) (p.mem j)))]
    exact (p.paired a).dual i j
  size := p.size.trans ((local_finrank A).symm.trans (image_dimension u _).symm)
  ambient := image_le (acts_inside hu a)

/-- The problem tests the inverse conjugation by u. -/
theorem measured (a : A ≤ R) (b : B ≤ R) (hu : (u⁻¹).val ∈ localAlg R) :
    (p.moved a hu).overlap (q.paired b) = (normalizedOverlapSq R A B u 1 : ℂ) := by
  rw [DualBasis.overlap_sum,← p.overlap_eq q,overlap,Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [inv_one,conjugate_one]
  let X := star (conjugate u⁻¹ (p.E i)) * q.E j
  change normalizedTrace R (star (q.E j) * conjugate u⁻¹ (p.E i)) * normalizedTrace R X =
    ((‖normalizedTrace R X‖ ^ 2 : ℝ) : ℂ)
  have hs : star X = star (q.E j) * conjugate u⁻¹ (p.E i) := by
    unfold X
    rw [star_mul,star_star]
  rw [← hs,normalizedTrace_star,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

end TraceBasis

theorem normalizedOverlap_swap (R A B : Region) (u v : U) :
    normalizedOverlapSq R A B u v = normalizedOverlapSq R B A v u := by
  rw [← TraceBasis.overlap_standard,← TraceBasis.overlap_standard,TraceBasis.overlap_swap]

end Onsiteability
