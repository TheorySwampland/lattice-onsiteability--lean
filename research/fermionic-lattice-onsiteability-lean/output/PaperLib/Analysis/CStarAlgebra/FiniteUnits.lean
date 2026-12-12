/- Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
   PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean lines 348–591.
   Apache-2.0, see PaperLib/LICENSE. Split across modules, imports
   reduced to the selected results and helper visibility adjusted. -/
module

public import PaperLib.Analysis.CStarAlgebra.FiniteProjection

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator Matrix

section SimpleMatrix

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

lemma card_le_finrank_of_orthogonal_proj {m : ℕ} {p : Fin m → A}
    (hp_proj : ∀ i, IsStarProjection (p i)) (hp_ne : ∀ i, p i ≠ 0)
    (hp_orth : Pairwise fun i j ↦ p i * p j = 0) :
    m ≤ Module.finrank ℂ A := by
  have hli : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : p i * ∑ j, c j • p j = 0 := by rw [hc, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single i] at hmul
    · rw [mul_smul_comm, (hp_proj i).isIdempotentElem.eq, smul_eq_zero] at hmul
      exact hmul.resolve_right (hp_ne i)
    · intro j _ hji
      rw [mul_smul_comm, hp_orth hji.symm, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  simpa using hli.fintype_card_le_finrank

omit [FiniteDimensional ℂ A] in
lemma extend_orthogonal_family {Q : A → Prop} {m : ℕ} {p : Fin m → A}
    (hp_proj : ∀ i, IsStarProjection (p i)) (hpQ : ∀ i, Q (p i)) (hp_ne : ∀ i, p i ≠ 0)
    (hp_orth : Pairwise fun i j ↦ p i * p j = 0) (hp_sum : ∑ i, p i = 1)
    {i₀ : Fin m} {q₁ q₂ : A} (hq₁ : IsStarProjection q₁) (hq₁Q : Q q₁)
    (hq₂ : IsStarProjection q₂) (hq₂Q : Q q₂) (hq₁_ne : q₁ ≠ 0) (hq₂_ne : q₂ ≠ 0)
    (hq_orth : q₁ * q₂ = 0) (hsplit : p i₀ = q₁ + q₂) :
    ∃ p' : Fin (m + 1) → A,
      (∀ k, IsStarProjection (p' k)) ∧ (∀ k, Q (p' k)) ∧ (∀ k, p' k ≠ 0) ∧
      Pairwise (fun k₁ k₂ ↦ p' k₁ * p' k₂ = 0) ∧ ∑ k, p' k = 1 := by
  classical
  have hq₂₁ : q₂ * q₁ = 0 := by
    simpa only [star_mul, hq₁.isSelfAdjoint.star_eq, hq₂.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hq_orth
  have hpj_q₁ : ∀ j, j ≠ i₀ → p j * q₁ = 0 := fun j hj ↦ by
    have h0 : p j * (q₁ + q₂) * q₁ = 0 := by rw [← hsplit, hp_orth hj, zero_mul]
    simpa [mul_add, add_mul, mul_assoc, hq₁.isIdempotentElem.eq, hq₂₁] using h0
  have hq₁_pj : ∀ j, j ≠ i₀ → q₁ * p j = 0 := fun j hj ↦ by
    simpa only [star_mul, hq₁.isSelfAdjoint.star_eq, (hp_proj j).isSelfAdjoint.star_eq, star_zero]
      using congrArg star (hpj_q₁ j hj)
  have hpj_q₂ : ∀ j, j ≠ i₀ → p j * q₂ = 0 := fun j hj ↦ by
    have h0 : p j * (q₁ + q₂) * q₂ = 0 := by rw [← hsplit, hp_orth hj, zero_mul]
    simpa [mul_add, add_mul, mul_assoc, hq₂.isIdempotentElem.eq, hq_orth] using h0
  have hq₂_pj : ∀ j, j ≠ i₀ → q₂ * p j = 0 := fun j hj ↦ by
    simpa only [star_mul, hq₂.isSelfAdjoint.star_eq, (hp_proj j).isSelfAdjoint.star_eq, star_zero]
      using congrArg star (hpj_q₂ j hj)
  let u : Fin m → A := Function.update p i₀ q₁
  let p' : Fin (m + 1) → A := Fin.snoc u q₂
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁, hp_proj j]
    · simpa [p'] using hq₂
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁Q, hpQ j]
    · simpa [p'] using hq₂Q
  · intro k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · by_cases hj : j = i₀ <;> simp [p', u, hj, hq₁_ne, hp_ne j]
    · simpa [p'] using hq₂_ne
  · intro k₁ k₂ hk
    rcases Fin.eq_castSucc_or_eq_last k₁ with ⟨j₁, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last k₂ with ⟨j₂, rfl⟩ | rfl
      · have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hk (congrArg Fin.castSucc h)
        simp only [p', Fin.snoc_castSucc, u]
        by_cases hj₁ : j₁ = i₀
        · subst hj₁; simp [hj₁₂.symm, hq₁_pj j₂ hj₁₂.symm]
        · by_cases hj₂ : j₂ = i₀
          · subst hj₂; simp [hj₁, hpj_q₁ j₁ hj₁]
          · simp [hj₁, hj₂, hp_orth hj₁₂]
      · simp only [p', Fin.snoc_castSucc, Fin.snoc_last, u]
        by_cases hj₁ : j₁ = i₀
        · subst hj₁; simpa using hq_orth
        · simpa [hj₁] using hpj_q₂ j₁ hj₁
    · rcases Fin.eq_castSucc_or_eq_last k₂ with ⟨j₂, rfl⟩ | rfl
      · simp only [p', Fin.snoc_last, Fin.snoc_castSucc, u]
        by_cases hj₂ : j₂ = i₀
        · subst hj₂; simpa using hq₂₁
        · simpa [hj₂] using hq₂_pj j₂ hj₂
      · exact absurd rfl hk
  · rw [Fin.sum_univ_castSucc]
    simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [u, Function.update_self]
    have herase : ∑ x ∈ Finset.univ.erase i₀, Function.update p i₀ q₁ x =
        ∑ x ∈ Finset.univ.erase i₀, p x :=
      Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) q₁ p
    rw [herase, add_right_comm, ← hsplit, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hp_sum]

lemma exists_max_orthogonal_partition [Nontrivial A] (Q : A → Prop) (hQ1 : Q 1) :
    ∃ (n : ℕ) (_ : NeZero n) (p : Fin n → A),
      (∀ i, IsStarProjection (p i)) ∧ (∀ i, Q (p i)) ∧ (∀ i, p i ≠ 0) ∧
      (∀ i q₁ q₂, IsStarProjection q₁ → Q q₁ → IsStarProjection q₂ → Q q₂ →
        q₁ * q₂ = 0 → p i = q₁ + q₂ → q₁ = 0 ∨ q₂ = 0) ∧
      Pairwise (fun i j ↦ p i * p j = 0) ∧ ∑ i, p i = 1 := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ p : Fin m → A, (∀ i, IsStarProjection (p i)) ∧ (∀ i, Q (p i)) ∧ (∀ i, p i ≠ 0) ∧
      Pairwise (fun i j ↦ p i * p j = 0) ∧ ∑ i, p i = 1
  have hP1 : P 1 :=
    ⟨fun _ ↦ 1, fun _ ↦ .one A, fun _ ↦ hQ1, fun _ ↦ one_ne_zero, Subsingleton.pairwise, by simp⟩
  let N : ℕ := max 1 (Module.finrank ℂ A)
  have h1N : 1 ≤ N := le_max_left _ _
  let n : ℕ := Nat.findGreatest P N
  have hn_pos : 1 ≤ n := Nat.le_findGreatest h1N hP1
  have hn_ne : NeZero n := ⟨by omega⟩
  have ⟨p, hp_proj, hpQ, hp_ne, hp_orth, hp_sum⟩ := Nat.findGreatest_spec h1N hP1
  refine ⟨n, hn_ne, p, hp_proj, hpQ, hp_ne, ?_, hp_orth, hp_sum⟩
  intro i q₁ q₂ hq₁ hq₁Q hq₂ hq₂Q hq_orth hsplit
  by_contra! hboth
  have hPsucc : P (n + 1) :=
    extend_orthogonal_family hp_proj hpQ hp_ne hp_orth hp_sum hq₁ hq₁Q hq₂ hq₂Q
      hboth.1 hboth.2 hq_orth hsplit
  have ⟨p', hp'₁, _, hp'₃, hp'₄, _⟩ := hPsucc
  have hle : n + 1 ≤ N :=
    (card_le_finrank_of_orthogonal_proj hp'₁ hp'₃ hp'₄).trans (le_max_right _ _)
  exact Nat.findGreatest_is_greatest (lt_add_one n) hle hPsucc

lemma exists_matrixUnits_of_isSimpleRing [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n) (p : Fin n → A) (e : Fin n → Fin n → A),
      (∀ i, IsMinStarProj (p i)) ∧ ∑ i, p i = 1 ∧
      (∀ i, e i i = p i) ∧ (∀ i j, star (e i j) = e j i) ∧
      (∀ i j, p i * e i j = e i j) ∧ (∀ i j, e i j * p j = e i j) ∧
      (∀ i j k l, e i j * e k l = if j = k then e i l else 0) := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨n, hn, p, hp_proj, _, hp_ne, hp_min', hp_orth, hp_sum⟩ :=
    exists_max_orthogonal_partition (A := A) (fun _ ↦ True) trivial
  have hp_min : ∀ i, IsMinStarProj (p i) := fun i ↦
    ⟨hp_proj i, hp_ne i, fun q₁ q₂ h₁ h₂ ↦ hp_min' i q₁ q₂ h₁ trivial h₂ trivial⟩
  have hex_corner : ∀ i : Fin n, ∃ v : A, p 0 * v * p i ≠ 0 := by
    intro i
    by_contra! hzero
    let I : Ideal A :=
      { carrier := {x : A | ∀ a b : A, a * x * b * p i = 0}
        add_mem' := fun {x y} hx hy a b ↦ by
          rw [mul_add, add_mul, add_mul, hx a b, hy a b, add_zero]
        zero_mem' := fun a b ↦ by simp
        smul_mem' := fun r {x} hx a b ↦ by
          simpa only [smul_eq_mul, mul_assoc] using hx (a * r) b }
    have hI_two : I.IsTwoSided :=
      ⟨fun {x} r hx a b ↦ by simpa only [mul_assoc] using hx a (r * b)⟩
    have hp0_mem : p 0 ∈ I := fun a b ↦ by
      calc
        a * p 0 * b * p i = a * (p 0 * b * p i) := by noncomm_ring
        _ = 0 := by rw [hzero b, mul_zero]
    have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hp_ne 0 (by simpa [hbot] using hp0_mem)
    have hI_top : I = ⊤ :=
      ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing A›).2 I hI_two).resolve_left hI_ne_bot
    have h1_mem : (1 : A) ∈ I := hI_top ▸ Submodule.mem_top
    exact hp_ne i (by simpa using h1_mem 1 1)
  choose v hv using hex_corner
  let u : Fin n → A := fun i ↦ p 0 * v i * p i
  have hu_left : ∀ i, p 0 * u i = u i := fun i ↦ by
    calc p 0 * (p 0 * v i * p i) = (p 0 * p 0) * v i * p i := by noncomm_ring
      _ = u i := by rw [(hp_proj 0).isIdempotentElem.eq]
  have hu_right : ∀ i, u i * p i = u i := fun i ↦ by
    calc (p 0 * v i * p i) * p i = p 0 * v i * (p i * p i) := by noncomm_ring
      _ = u i := by rw [(hp_proj i).isIdempotentElem.eq]
  have hu_pos_scalar : ∀ i : Fin n, ∃ r : ℝ, 0 < r ∧ u i * star (u i) = (r : ℂ) • p 0 := by
    intro i
    have hsa : IsSelfAdjoint (u i * star (u i)) := IsSelfAdjoint.mul_star_self (u i)
    have hleft : p 0 * (u i * star (u i)) = u i * star (u i) := by
      rw [← mul_assoc, hu_left i]
    have hright : (u i * star (u i)) * p 0 = u i * star (u i) := by
      simpa only [star_mul, hsa.star_eq, (hp_proj 0).isSelfAdjoint.star_eq]
        using congrArg star hleft
    obtain ⟨r, hr⟩ := exists_real_smul_of_isMinStarProj (hp_min 0) hsa hleft hright
    have hne : u i * star (u i) ≠ 0 := mul_star_self_ne_zero.mpr (hv i)
    have hr_ne : r ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hr)
    have hr_pos : 0 < r := by
      by_contra! hr_le
      have hr_neg : 0 < -r := neg_pos.mpr (lt_of_le_of_ne hr_le hr_ne)
      have hnonneg₁ : 0 ≤ (r : ℂ) • p 0 := by
        rw [← hr]
        exact mul_star_self_nonneg (u i)
      have hnonneg₂ : 0 ≤ -((r : ℂ) • p 0) := by
        have h : -((r : ℂ) • p 0) = (-r : ℝ) • p 0 := by
          rw [← neg_smul, ← Complex.ofReal_neg, coe_real_smul_eq]
        rw [h]
        exact smul_nonneg hr_neg.le (hp_proj 0).nonneg
      exact hne (hr.trans (le_antisymm (neg_nonneg.mp hnonneg₂) hnonneg₁))
    exact ⟨r, hr_pos, hr⟩
  choose r hr_pos hr_eq using hu_pos_scalar
  let w : Fin n → A := fun i ↦ (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) • u i
  have hw_left : ∀ i, p 0 * w i = w i := fun i ↦ by
    simp [w, hu_left i]
  have hw_right : ∀ i, w i * p i = w i := fun i ↦ by
    simp [w, hu_right i]
  have hw_mul_star : ∀ i, w i * star (w i) = p 0 := by
    intro i
    have hsq : (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) =
        ((r i)⁻¹ : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hr_pos i).le]
    simp only [w, star_smul, Complex.star_def, Complex.conj_ofReal, mul_smul_comm, smul_mul_assoc,
      smul_smul, hr_eq i]
    have hri_ne : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos i).ne'
    rw [← mul_assoc, hsq, inv_mul_cancel₀ hri_ne, one_smul]
  have hstar_mul_w : ∀ i, star (w i) * w i = p i := by
    intro i
    let q : A := star (w i) * w i
    have hq_proj : IsStarProjection q := by
      refine ⟨?_, IsSelfAdjoint.star_mul_self (w i)⟩
      change (star (w i) * w i) * (star (w i) * w i) = star (w i) * w i
      calc
        (star (w i) * w i) * (star (w i) * w i) = star (w i) * (w i * star (w i)) * w i := by
          noncomm_ring
        _ = star (w i) * (p 0 * w i) := by rw [hw_mul_star i, mul_assoc]
        _ = q := by rw [hw_left i]
    have hw_ne : w i ≠ 0 := fun h0 ↦ hp_ne 0 (by simpa [h0] using (hw_mul_star i).symm)
    have hq_ne : q ≠ 0 := star_mul_self_ne_zero.mpr hw_ne
    have hq_pi : q * p i = q := by simp [q, mul_assoc, hw_right i]
    have hsub_proj : IsStarProjection (p i - q) := hq_proj.sub_of_mul_eq_left (hp_proj i) hq_pi
    have hq_orth_sub : q * (p i - q) = 0 := by
      rw [mul_sub, hq_pi, hq_proj.isIdempotentElem.eq, sub_self]
    have hsub_zero : p i - q = 0 :=
      ((hp_min i).2.2 q (p i - q) hq_proj hsub_proj hq_orth_sub (add_sub_cancel q (p i)).symm)
        |>.resolve_left hq_ne
    exact (sub_eq_zero.mp hsub_zero).symm
  let e : Fin n → Fin n → A := fun i j ↦ star (w i) * w j
  have he_diag : ∀ i, e i i = p i := hstar_mul_w
  have he_star : ∀ i j, star (e i j) = e j i := fun i j ↦ by simp [e]
  have he_left : ∀ i j, p i * e i j = e i j := fun i j ↦ by
    have hpi_sw : p i * star (w i) = star (w i) := by
      simpa only [star_mul, (hp_proj i).isSelfAdjoint.star_eq] using congrArg star (hw_right i)
    rw [← mul_assoc, hpi_sw]
  have he_right : ∀ i j, e i j * p j = e i j := fun i j ↦ by
    rw [mul_assoc, hw_right j]
  have he_mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0 := by
    intro i j k l
    split_ifs with hjk
    · subst hjk
      calc
        (star (w i) * w j) * (star (w j) * w l) = star (w i) * (w j * star (w j)) * w l := by
          noncomm_ring
        _ = star (w i) * (p 0 * w l) := by rw [hw_mul_star j, mul_assoc]
        _ = e i l := by rw [hw_left l]
    · calc
        e i j * e k l = (e i j * p j) * (p k * e k l) := by rw [he_right i j, he_left k l]
        _ = e i j * (p j * p k) * e k l := by noncomm_ring
        _ = 0 := by rw [hp_orth hjk, mul_zero, zero_mul]
  exact ⟨n, hn, p, e, hp_min, hp_sum, he_diag, he_star, he_left, he_right, he_mul⟩

end SimpleMatrix
end CStarAlgebra
