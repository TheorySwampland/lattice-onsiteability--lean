import Onsiteability.TraceBasis
import Onsiteability.Overlap

/-!
# Ordered products and basis-independent finite overlaps

The Hilbert-Schmidt pairing of two products of local operators factors
after one cyclic rotation in the full trace. This argument needs no
commutation of odd operators.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {A B R : Region}

theorem normalizedTrace_add (R : Region) (X Y : Op) :
    normalizedTrace R (X+Y) = normalizedTrace R X + normalizedTrace R Y := by
  rw [normalizedTrace,normalizedTrace,normalizedTrace,patchTrace_add,add_div]

def traceLinear (R : Region) : Op →ₗ[ℂ] ℂ where
  toFun := normalizedTrace R
  map_add' := normalizedTrace_add R
  map_smul' := normalizedTrace_smul R

theorem pairing_product (h : Disjoint A B) {X Y V W : Op}
    (hx : X ∈ localAlg A) (hy : Y ∈ localAlg A)
    (hv : V ∈ localAlg B) (hw : W ∈ localAlg B) :
    normalizedTrace (A ⊔ B) (star (X*V) * (Y*W)) =
      normalizedTrace A (star X * Y) * normalizedTrace B (star V * W) := by
  have h₁ := localAlg_mono (show A ≤ A ⊔ B from le_sup_left)
  have h₂ := localAlg_mono (show B ≤ A ⊔ B from le_sup_right)
  have hz := mul_mem (star_mem (h₁ hx)) (mul_mem (h₁ hy) (h₂ hw))
  rw [star_mul,mul_assoc,normalizedTrace_mul_comm (star_mem (h₂ hv)) hz,← mul_assoc (star X),
    mul_assoc (star X * Y),normalizedTrace_product le_sup_left le_sup_right h
      (mul_mem (star_mem hx) hy) (mul_mem hw (star_mem hv)),
    normalizedTrace_mul_comm hw (star_mem hv)]

theorem pairing_swap (R : Region) (X Y : Op) :
    ‖normalizedTrace R (star X * Y)‖ = ‖normalizedTrace R (star Y * X)‖ := by
  rw [← norm_star (normalizedTrace R _),← normalizedTrace_star,star_mul,star_star]

namespace TraceBasis
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
  (p : TraceBasis A I) (q : TraceBasis B J)

def tensor (h : Disjoint A B) : TraceBasis (A ⊔ B) (I × J) where
  E i := p.E i.1 * q.E i.2
  mem i := mul_mem (localAlg_mono le_sup_left (p.mem _)) (localAlg_mono le_sup_right (q.mem _))
  orth i j := by
    rw [pairing_product h (p.mem _) (p.mem _) (q.mem _) (q.mem _),p.orth,q.orth,Prod.ext_iff]
    split_ifs <;> simp_all
  size := by rw [Fintype.card_prod,p.size,q.size,states_sup h,mul_pow]

theorem trace_sum_one : (∑ i, ‖normalizedTrace A (p.E i)‖^2) = 1 := by
  have hh := p.represent_eval (traceLinear A) (one_mem (localAlg A))
  change normalizedTrace A (star _ * 1) = normalizedTrace A 1 at hh
  rw [mul_one,normalizedTrace_star,normalizedTrace_one] at hh
  have h0 := congrArg star hh
  rw [star_star,star_one] at h0
  have h := p.represent_norm (traceLinear A)
  change normalizedTrace A (p.represent (traceLinear A)) =
    ((∑ i, ‖normalizedTrace A (p.E i)‖^2 : ℝ) : ℂ) at h
  rw [h0] at h
  exact_mod_cast h.symm

/-- The overlap on two full families in any orthonormal bases. -/
def overlap (R : Region) (u v : U) : ℝ :=
  ∑ i, ∑ j, ‖normalizedTrace R
    (star (conjugate u⁻¹ (p.E i)) * conjugate v⁻¹ (q.E j))‖^2

theorem overlap_standard (R A B : Region) (u v : U) :
    (standard A).overlap (standard B) R u v = normalizedOverlapSq R A B u v := by
  simp only [overlap,normalizedOverlapSq,Fintype.sum_prod_type,standard]

theorem overlap_swap (R : Region) (u v : U) : p.overlap q R u v = q.overlap p R v u := by
  rw [overlap,overlap,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    congrArg (· ^ 2) (pairing_swap _ _ _)

def pairLinear (R : Region) (X : Op) (v : U) : Op →ₗ[ℂ] ℂ where
  toFun Y := normalizedTrace R (star X * conjugate v⁻¹ Y)
  map_add' _ _ := by rw [map_add,mul_add,normalizedTrace_add]
  map_smul' _ _ := by rw [map_smul,mul_smul_comm,normalizedTrace_smul]; rfl

theorem overlap_right (q' : TraceBasis B M) (R : Region) (u v : U) :
    p.overlap q R u v = p.overlap q' R u v :=
  Finset.sum_congr rfl fun i _ ↦ q.sum_norm_sq q' (pairLinear R (conjugate u⁻¹ (p.E i)) v)

theorem overlap_eq (R : Region) (u v : U) :
    p.overlap q R u v = normalizedOverlapSq R A B u v := by
  rw [← overlap_standard,p.overlap_right q (standard B),overlap_swap,
    overlap_right _ _ (standard A),overlap_swap]

/-- Two independent registers with identity actions have overlap one. -/
theorem overlap_disjoint (ha : A ≤ R) (hb : B ≤ R) (hd : Disjoint A B) :
    p.overlap q R 1 1 = 1 := by
  simp only [overlap,inv_one,conjugate_one]
  have he (i : I) (j : J) :
      ‖normalizedTrace R (star (p.E i) * q.E j)‖^2 =
      ‖normalizedTrace A (p.E i)‖^2 * ‖normalizedTrace B (q.E j)‖^2 := by
    rw [normalizedTrace_product ha hb hd (star_mem (p.mem i)) (q.mem j),normalizedTrace_star,
      norm_mul,norm_star,mul_pow]
  simp only [he,← Finset.mul_sum,q.trace_sum_one,mul_one,p.trace_sum_one]

end TraceBasis
end Onsiteability
