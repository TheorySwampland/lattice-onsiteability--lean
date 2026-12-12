import Onsiteability.NormalizedTrace
import Onsiteability.Regular

/-!
# Trace factorization across disjoint graded registers

The initial coefficient computation uses a factor which commutes in the
ordinary sense. We remove this restriction by averaging with the grading of
the second region inside the finite patch. Thus odd inputs are included.
-/

noncomputable section
namespace Onsiteability
open scoped Classical InnerProductSpace

variable {A B R : Region}

theorem patchTrace_add (R : Region) (X Y : Op) :
    patchTrace R (X+Y) = patchTrace R X + patchTrace R Y := map_add (patchFunctional R) _ _

theorem patchTrace_star (R : Region) (X : Op) : patchTrace R (star X) = star (patchTrace R X) := by
  rw [patchTrace,patchTrace,star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def,inner_conj_symm]

theorem normalizedTrace_star (R : Region) (X : Op) :
    normalizedTrace R (star X) = star (normalizedTrace R X) := by
  simp [normalizedTrace,patchTrace_star,star_div₀]

theorem normalizedTrace_mul_comm {X Y : Op} (hx : X ∈ localAlg R) (hy : Y ∈ localAlg R) :
    normalizedTrace R (X*Y) = normalizedTrace R (Y*X) := by
  rw [normalizedTrace,normalizedTrace,patchTrace_mul_comm hx hy]

theorem normalizedTrace_sum {ι : Type} (R : Region) (s : Finset ι) (f : ι → Op) :
    normalizedTrace R (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedTrace R (f i) := by
  simp only [normalizedTrace,patchTrace_sum,Finset.sum_div]

theorem normalizedTrace_smul (R : Region) (z : ℂ) (X : Op) :
    normalizedTrace R (z • X) = z * normalizedTrace R X := by
  rw [normalizedTrace,normalizedTrace,patchTrace_smul,mul_div_assoc]

theorem patchTrace_entry_product (ha : A ≤ R) {Y : Op} (hy : Y ∈ localAlg R)
    (hc : ∀ X ∈ localAlg A, Commute Y X) (a b : Label A) :
    (states A : ℂ) * patchTrace R (operatorUnit A a b * Y) =
      patchTrace A (operatorUnit A a b) * patchTrace R Y := by
  have he (i j : Label A) :
      patchTrace R (operatorUnit A i i * Y) = patchTrace R (operatorUnit A j j * Y) := by
    have hu := localAlg_mono ha (operatorUnit_mem A i j)
    rw [← operatorUnit_target A i j,mul_assoc,patchTrace_mul_comm hu (mul_mem (star_mem hu) hy),
      mul_assoc,(hc _ (operatorUnit_mem A i j)).eq,← mul_assoc,operatorUnit_source]
  by_cases h : a = b
  · subst b
    rw [patchTrace_diagonal,one_mul]
    calc
      _ = ∑ _ : Label A, patchTrace R (operatorUnit A a a * Y) := by simp [states,nsmul_eq_mul]
      _ = ∑ j : Label A, patchTrace R (operatorUnit A j j * Y) :=
        Finset.sum_congr rfl fun j _ ↦ he a j
      _ = _ := by rw [← patchTrace_sum,← Finset.sum_mul,operatorUnit_total,one_mul]
  · have hm := localAlg_mono ha (operatorUnit_mem A a b)
    have hp := localAlg_mono ha (operatorUnit_mem A a a)
    have hz : operatorUnit A a b * operatorUnit A a a = 0 := by
      rw [← operatorUnit_col A a b,mul_assoc,operatorUnit_orth (Ne.symm h),mul_zero]
    rw [trace_off_diagonal le_rfl h,zero_mul,← operatorUnit_row A a b,mul_assoc,
      patchTrace_mul_comm hp (mul_mem hm hy),mul_assoc,(hc _ (operatorUnit_mem _ _ _)).eq,
      ← mul_assoc,hz,zero_mul,patchTrace_zero,mul_zero]

theorem patchTrace_product_aux (ha : A ≤ R) {X Y : Op}
    (hx : X ∈ localAlg A) (hy : Y ∈ localAlg R) (hc : ∀ Z ∈ localAlg A, Commute Y Z) :
    (states A : ℂ) * patchTrace R (X*Y) = patchTrace A X * patchTrace R Y := by
  obtain ⟨z,hz⟩ := operatorUnit_span A hx
  rw [hz]
  simp only [Finset.sum_mul, Finset.mul_sum, patchTrace_sum,smul_mul_assoc,patchTrace_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm _ (z i j),patchTrace_entry_product ha hy hc, mul_assoc]

theorem patchTrace_product (ha : A ≤ R) (hb : B ≤ R) (hd : Disjoint A B)
    {X Y : Op} (hx : X ∈ localAlg A) (hy : Y ∈ localAlg B) :
    (states A : ℂ) * patchTrace R (X*Y) = patchTrace A X * patchTrace R Y := by
  let P := regionParity B
  have hp : LocalEven B P := regionParity_local B
  have hs := Prod.disjoint_iff.mp hd.symm
  have hx' := hp.fixes hs hx
  have hz : Y + conjugate P Y ∈ localAlg B := add_mem hy (hp.ad_mem hy)
  have he : IsEven (Y + conjugate P Y) := by
    rw [IsEven,← regionParity_conjugate hz]
    change conjugate P (Y + conjugate P Y) = _
    rw [map_add,← conjugate_mul,show P*P = 1 from regionParity_square B,conjugate_one,add_comm]
  have hu := localAlg_mono hb hp.1
  have hv := localAlg_mono hb hy
  have hm := mul_mem (localAlg_mono ha hx) hv
  have h := patchTrace_product_aux ha hx (localAlg_mono hb hz)
    (fun _ hZ ↦ commute_external hs hz he hZ)
  have hxy : X * conjugate P Y = conjugate P (X*Y) := by rw [map_mul,hx']
  rw [mul_add,hxy,patchTrace_add,patchTrace_add,patchTrace_conjugate hu hm,patchTrace_conjugate hu hv,
    mul_add,mul_add] at h
  exact (mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)).mp (by rw [two_mul,two_mul]; exact h)

/-- Factorization for arbitrary operators on two disjoint sets of registers. -/
theorem normalizedTrace_product (ha : A ≤ R) (hb : B ≤ R) (hd : Disjoint A B)
    {X Y : Op} (hx : X ∈ localAlg A) (hy : Y ∈ localAlg B) :
    normalizedTrace R (X*Y) = normalizedTrace A X * normalizedTrace B Y := by
  rw [← normalizedTrace_restrict hb hy]
  unfold normalizedTrace
  rw [div_mul_div_comm,div_eq_div_iff (states_ne R) (mul_ne_zero (states_ne A) (states_ne R)),
    ← patchTrace_product ha hb hd hx hy]
  ring

end Onsiteability
