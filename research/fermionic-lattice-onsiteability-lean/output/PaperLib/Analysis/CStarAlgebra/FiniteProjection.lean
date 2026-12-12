/- Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
   PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean lines 52–346.
   Apache-2.0, see PaperLib/LICENSE. Split across modules, imports
   reduced to the selected results and helper visibility adjusted. -/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Congr
public import PaperLib.TauCeti.Projection

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator Matrix

/-! ### Normal and Central Idempotents in $C^*$-Algebras -/

section NormalIdempotent

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Every normal idempotent $e$ (satisfying $e^2 = e$ and $e e^* = e^* e$) in a possibly
non-unital complex $C^*$-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_commute_star {e : A} (he : IsIdempotentElem e)
    (hc : Commute e (star e)) : IsSelfAdjoint e := by
  have hse : star e * star e = star e := by
    simpa only [star_mul] using congrArg star he.eq
  have hzero : star (e - star e * e) * (e - star e * e) = 0 := by
    have h1 : star (e - star e * e) = star e - star e * e := by
      simp [star_sub, star_mul]
    rw [h1]
    calc
      (star e - star e * e) * (e - star e * e) =
          star e * e - (star e * star e) * e - star e * (e * e) +
            star e * (e * star e) * e := by noncomm_ring
      _ = star e * e - (star e * star e) * e - star e * (e * e) +
            (star e * star e) * (e * e) := by
        rw [hc.eq]
        noncomm_ring
      _ = 0 := by
        rw [hse, he.eq]
        abel
  have heq : e = star e * e := sub_eq_zero.mp (star_mul_self_eq_zero.mp hzero)
  rw [heq]
  exact IsSelfAdjoint.star_mul_self e

/-- Every normal idempotent $e$ in a possibly non-unital complex $C^*$-algebra is a
$\ast$-projection. -/
theorem isStarProjection_of_isIdempotentElem_of_commute_star {e : A} (he : IsIdempotentElem e)
    (hc : Commute e (star e)) : IsStarProjection e :=
  ⟨he, isSelfAdjoint_of_isIdempotentElem_of_commute_star he hc⟩

/-- Every central idempotent $e \in Z(A)$ in a possibly non-unital complex $C^*$-algebra is
self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_mem_center {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subsemigroup.center A) : IsSelfAdjoint e :=
  isSelfAdjoint_of_isIdempotentElem_of_commute_star he
    ((Subsemigroup.mem_center_iff.mp hz (star e)).symm)

/-- Every central idempotent $e \in Z(A)$ in a possibly non-unital complex $C^*$-algebra is a
$\ast$-projection. -/
theorem isStarProjection_of_isIdempotentElem_of_mem_center {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subsemigroup.center A) : IsStarProjection e :=
  ⟨he, isSelfAdjoint_of_isIdempotentElem_of_mem_center he hz⟩

end NormalIdempotent

section UnitalCenterIdempotent

variable {A : Type*} [CStarAlgebra A]

/-- Every idempotent $e$ belonging to the algebra center `Subalgebra.center ℂ A` of a unital
complex $C^*$-algebra is self-adjoint. -/
theorem isSelfAdjoint_of_isIdempotentElem_of_mem_subalgebraCenter {e : A} (he : IsIdempotentElem e)
    (hz : e ∈ Subalgebra.center ℂ A) : IsSelfAdjoint e :=
  isSelfAdjoint_of_isIdempotentElem_of_mem_center he
    (Subsemigroup.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hz))

end UnitalCenterIdempotent

/-! ### Semisimplicity of Finite-Dimensional $C^*$-Algebras -/

section Semisimple

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- Every finite-dimensional unital complex $C^*$-algebra has vanishing Jacobson radical and is
therefore a semisimple ring. -/
theorem isSemisimpleRing_of_finiteDimensional : IsSemisimpleRing A := by
  have : IsArtinianRing A := .of_finite ℂ A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  have hh_mem : star x * x ∈ Ring.jacobson A := Ideal.mul_mem_left _ (star x) hx
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hpow_mem : (star x * x) ^ (2 ^ m) ∈ (Ring.jacobson A) ^ (2 ^ m) :=
    Ideal.pow_mem_pow hh_mem (2 ^ m)
  have hpow_le : (Ring.jacobson A) ^ (2 ^ m) ≤ (Ring.jacobson A) ^ m :=
    Ideal.pow_le_pow_right m.lt_two_pow_self.le
  have hpow_zero : (star x * x) ^ (2 ^ m) = 0 := by
    have hbot : (star x * x) ^ (2 ^ m) ∈ (0 : Ideal A) := hm ▸ hpow_le hpow_mem
    simpa using hbot
  have hnorm_pow : ‖star x * x‖ ^ (2 ^ m) = 0 := by
    rw [← (IsSelfAdjoint.star_mul_self x).norm_pow_two_pow m, hpow_zero, norm_zero]
  have hh_zero : star x * x = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_pow)
  exact star_mul_self_eq_zero.mp hh_zero

end Semisimple

/-! ### Minimal Projections, Matrix Units, and Simple Finite-Dimensional $C^*$-Algebras -/

section SimpleMatrix

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

def IsMinStarProj (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q₁ q₂ : A, IsStarProjection q₁ → IsStarProjection q₂ →
      q₁ * q₂ = 0 → p = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0

omit [FiniteDimensional ℂ A] in
lemma isStarProjection_sum {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, IsStarProjection (f i))
    (horth : (s : Set ι).Pairwise fun i j ↦ f i * f j = 0) :
    IsStarProjection (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : IsStarProjection (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsStarProjection (∑ i ∈ s, f i) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (horth.mono (Finset.subset_insert a s))
    refine hfa.add hfs ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ horth (Finset.mem_insert_self a s)
      (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm

lemma finite_spectrum_real (h : A) : (spectrum ℝ h).Finite := by
  by_cases hnt : Nontrivial A
  · obtain ⟨P, hP_monic, hP_eval⟩ :=
      isIntegral_of_noetherian (IsNoetherian.iff_fg.2 ‹FiniteDimensional ℂ A›) h
    have hC : (spectrum ℂ h).Finite := by
      refine (P.rootSet_finite ℂ).subset fun z hz ↦ ?_
      have hsub := spectrum.subset_polynomial_aeval h P ⟨z, hz, rfl⟩
      rw [Polynomial.aeval_def, hP_eval, spectrum.zero_eq, Set.mem_singleton_iff] at hsub
      exact (Polynomial.mem_rootSet_of_ne hP_monic.ne_zero).mpr hsub
    rw [← spectrum.preimage_algebraMap ℂ]
    exact hC.preimage (algebraMap ℝ ℂ).injective.injOn
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hemp : spectrum ℝ h = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr ↦
        hr ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    rw [hemp]
    exact Set.finite_empty

omit [FiniteDimensional ℂ A] in
lemma coe_real_smul_eq (r : ℝ) (x : A) : (r : ℂ) • x = r • x := by
  calc
    (r : ℂ) • x = (r • (1 : ℂ)) • x := by simp
    _ = r • x := by rw [smul_assoc, one_smul]

lemma exists_real_smul_of_isMinStarProj {p h : A} (hp : IsMinStarProj p)
    (hh : IsSelfAdjoint h) (hph : p * h = h) (hhp : h * p = h) :
    ∃ r : ℝ, h = (r : ℂ) • p := by
  classical
  rcases hp with ⟨hp_proj, hp_ne, hp_min⟩
  have hfin : (spectrum ℝ h).Finite := finite_spectrum_real h
  let s : Finset ℝ := hfin.toFinset
  have hp_comm : Commute p h := hph.trans hhp.symm
  let ind : ℝ → ℝ → ℝ := fun μ ↦ ({μ} : Set ℝ).indicator (1 : ℝ → ℝ)
  let Q : ℝ → A := fun μ ↦ p * cfc (ind μ) h
  have hQ_comm : ∀ μ, Commute p (cfc (ind μ) h) :=
    fun μ ↦ (Commute.cfc_real hp_comm.symm (ind μ)).symm
  have hQ_proj : ∀ μ, IsStarProjection (Q μ) :=
    fun μ ↦ hp_proj.mul (TauCeti.isStarProjection_cfc_indicator h {μ}) (hQ_comm μ)
  have hQ_orth : ∀ {μ ν : ℝ}, μ ≠ ν → Q μ * Q ν = 0 := by
    intro μ ν hne
    have hcfc_orth : cfc (ind μ) h * cfc (ind ν) h = 0 := by
      rw [← cfc_mul (ind μ) (ind ν) h (hfin.continuousOn _) (hfin.continuousOn _)]
      have hcongr : cfc (fun x ↦ ind μ x * ind ν x) h = cfc (fun _ : ℝ ↦ (0 : ℝ)) h :=
        cfc_congr fun x _ ↦ by
          by_cases hx : x = μ <;> simp [ind, hx, hne]
      rw [hcongr, cfc_const_zero]
    calc
      Q μ * Q ν = p * (cfc (ind μ) h * p) * cfc (ind ν) h := by
        simp only [Q]
        noncomm_ring
      _ = p * (p * cfc (ind μ) h) * cfc (ind ν) h := by rw [(hQ_comm μ).eq]
      _ = (p * p) * (cfc (ind μ) h * cfc (ind ν) h) := by noncomm_ring
      _ = 0 := by rw [hcfc_orth, mul_zero]
  have hsum_Q : ∑ μ ∈ s, Q μ = p := by
    have hsum_cfc : ∑ μ ∈ s, cfc (ind μ) h = 1 := by
      rw [← cfc_sum ind h s (fun μ _ ↦ hfin.continuousOn _), ← cfc_const_one ℝ h]
      refine cfc_congr fun x hx ↦ ?_
      have hxs : x ∈ s := hfin.mem_toFinset.mpr hx
      simp only [Finset.sum_apply, ind]
      rw [Finset.sum_eq_single x]
      · simp
      · intro μ _ hμx
        simp [Ne.symm hμx]
      · intro hx_not
        exact absurd hxs hx_not
    rw [← Finset.mul_sum, hsum_cfc, mul_one]
  obtain ⟨μ₀, hμ₀s, hQμ₀⟩ : ∃ μ₀ ∈ s, Q μ₀ ≠ 0 := by
    by_contra! hall
    exact hp_ne (hsum_Q.symm.trans (Finset.sum_eq_zero hall))
  have hrest_zero : ∑ μ ∈ s.erase μ₀, Q μ = 0 := by
    let R := ∑ μ ∈ s.erase μ₀, Q μ
    have hR_proj : IsStarProjection R :=
      isStarProjection_sum (s.erase μ₀) Q (fun μ _ ↦ hQ_proj μ)
        (fun μ _ ν _ hne ↦ hQ_orth hne)
    have hQR : Q μ₀ * R = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun μ hμ ↦ hQ_orth (Finset.ne_of_mem_erase hμ).symm
    have hp_split : p = Q μ₀ + R := by
      rw [← hsum_Q, ← Finset.add_sum_erase _ _ hμ₀s]
    exact (hp_min (Q μ₀) R (hQ_proj μ₀) hR_proj hQR hp_split).resolve_left hQμ₀
  have hQ_eq_zero : ∀ μ ∈ s, μ ≠ μ₀ → Q μ = 0 := by
    intro μ hμ hne
    have hmem : μ ∈ s.erase μ₀ := Finset.mem_erase.mpr ⟨hne, hμ⟩
    have hmul : Q μ * (∑ ν ∈ s.erase μ₀, Q ν) = 0 := by rw [hrest_zero, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single μ] at hmul
    · rwa [(hQ_proj μ).isIdempotentElem.eq] at hmul
    · intro ν _ hνμ
      exact hQ_orth hνμ.symm
    · intro hnot
      exact absurd hmem hnot
  have hQμ₀_eq_p : Q μ₀ = p := by
    rw [← hsum_Q, ← Finset.add_sum_erase _ _ hμ₀s, hrest_zero, add_zero]
  have hid_cfc : cfc (fun x : ℝ ↦ x) h = ∑ μ ∈ s, (μ : ℂ) • cfc (ind μ) h := by
    have hsmul : ∀ μ : ℝ, (μ : ℂ) • cfc (ind μ) h = cfc (fun x ↦ μ • ind μ x) h := by
      intro μ
      rw [cfc_smul μ (ind μ) h (hfin.continuousOn _), coe_real_smul_eq]
    simp_rw [hsmul]
    rw [← cfc_sum (fun μ x ↦ μ • ind μ x) h s (fun μ _ ↦ hfin.continuousOn _)]
    refine cfc_congr fun x hx ↦ ?_
    have hxs : x ∈ s := hfin.mem_toFinset.mpr hx
    simp only [Finset.sum_apply, ind, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro μ _ hμx
      simp [Ne.symm hμx]
    · intro hnot
      exact absurd hxs hnot
  refine ⟨μ₀, ?_⟩
  calc
    h = p * cfc (fun x : ℝ ↦ x) h := by rw [cfc_id' ℝ h hh, hph]
    _ = ∑ μ ∈ s, (μ : ℂ) • Q μ := by
      rw [hid_cfc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_smul_comm]
    _ = (μ₀ : ℂ) • p := by
      rw [Finset.sum_eq_single μ₀]
      · rw [hQμ₀_eq_p]
      · intro μ hμ hne
        rw [hQ_eq_zero μ hμ hne, smul_zero]
      · intro hnot
        exact absurd hμ₀s hnot

lemma exists_complex_smul_of_isMinStarProj {p : A} (hp : IsMinStarProj p) (x : A) :
    ∃ c : ℂ, p * x * p = c • p := by
  let y : A := p * x * p
  have hpy : p * y = y := by
    calc p * (p * x * p) = (p * p) * x * p := by noncomm_ring
      _ = y := by rw [hp.1.isIdempotentElem.eq]
  have hyp : y * p = y := by
    calc (p * x * p) * p = p * x * (p * p) := by noncomm_ring
      _ = y := by rw [hp.1.isIdempotentElem.eq]
  have hp_sy : p * star y = star y := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hyp
  have hsy_p : star y * p = star y := by
    simpa only [star_mul, hp.1.isSelfAdjoint.star_eq] using congrArg star hpy
  let h₁ : A := (2⁻¹ : ℂ) • (y + star y)
  let h₂ : A := (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
  have hh₁_sa : IsSelfAdjoint h₁ := by
    change star h₁ = h₁
    simp [h₁, star_smul, star_add, add_comm]
  have hh₂_sa : IsSelfAdjoint h₂ := by
    change star h₂ = h₂
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [Complex.conj_I]
    rw [star_smul, hc, star_sub, star_star]
    change ((2⁻¹ : ℂ) * Complex.I) • (star y - y) = (-(2⁻¹ : ℂ) * Complex.I) • (y - star y)
    module
  obtain ⟨r₁, hr₁⟩ := exists_real_smul_of_isMinStarProj hp hh₁_sa
    (by simp [h₁, mul_add, hpy, hp_sy])
    (by simp [h₁, add_mul, hyp, hsy_p])
  obtain ⟨r₂, hr₂⟩ := exists_real_smul_of_isMinStarProj hp hh₂_sa
    (by simp [h₂, mul_sub, hpy, hp_sy])
    (by simp [h₂, sub_mul, hyp, hsy_p])
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hy_decomp : h₁ + Complex.I • h₂ = y := by
    simp only [h₁, h₂, smul_smul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I)
          = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, smul_add, smul_sub]
    module
  calc
    p * x * p = h₁ + Complex.I • h₂ := hy_decomp.symm
    _ = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • p := by
      rw [hr₁, hr₂, smul_smul, add_smul]

end SimpleMatrix
end CStarAlgebra
