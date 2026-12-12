/- Google DeepMind formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
   PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean lines 593–698.
   Apache-2.0, see PaperLib/LICENSE. Split across modules, imports
   reduced to the selected results and helper visibility adjusted. -/
module

public import PaperLib.Analysis.CStarAlgebra.FiniteUnits

@[expose] public section

namespace CStarAlgebra

open scoped Matrix.Norms.L2Operator Matrix

section SimpleMatrix

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- Every simple finite-dimensional unital complex $C^*$-algebra is $\ast$-isomorphic to a full
complex matrix algebra $M_n(\mathbb{C})$ for some $n \ge 1$. -/
theorem exists_starAlgEquiv_matrix_of_isSimpleRing [IsSimpleRing A] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
  classical
  obtain ⟨n, hn, p, e, hp_min, hp_sum, he_diag, he_star, he_left, he_right, he_mul⟩ :=
    exists_matrixUnits_of_isSimpleRing (A := A)
  have hex_entry : ∀ (x : A) (i j : Fin n), ∃ c : ℂ, e 0 i * x * e j 0 = c • p 0 := by
    intro x i j
    have h0 : p 0 * (e 0 i * x * e j 0) * p 0 = e 0 i * x * e j 0 := by
      calc
        p 0 * (e 0 i * x * e j 0) * p 0 = (p 0 * e 0 i) * x * (e j 0 * p 0) := by noncomm_ring
        _ = e 0 i * x * e j 0 := by rw [he_left 0 i, he_right j 0]
    obtain ⟨c, hc⟩ := exists_complex_smul_of_isMinStarProj (hp_min 0) (e 0 i * x * e j 0)
    exact ⟨c, h0.symm.trans hc⟩
  choose ψ hψ using hex_entry
  let φ : Matrix (Fin n) (Fin n) ℂ → A := fun M ↦ ∑ i, ∑ j, M i j • e i j
  have hleft_inv : Function.LeftInverse (fun x ↦ Matrix.of (ψ x)) φ := by
    intro M
    ext i j
    have hcalc : e 0 i * φ M * e j 0 = M i j • p 0 := by
      simp only [φ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [he_mul, he_diag 0]
        · intro l _ hlj
          simp [he_mul, hlj]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [he_mul, Ne.symm hki]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    have heq : ψ (φ M) i j • p 0 = M i j • p 0 := (hψ (φ M) i j).symm.trans hcalc
    have hsub : (ψ (φ M) i j - M i j) • p 0 = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hp_min 0).2.1)
  have hright_inv : Function.RightInverse (fun x ↦ Matrix.of (ψ x)) φ := by
    intro x
    have hterm : ∀ k l : Fin n, ψ x k l • e k l = p k * x * p l := by
      intro k l
      have hekl : e k 0 * p 0 * e 0 l = e k l := by
        rw [← he_diag 0, he_mul k 0 0 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          he_mul k 0 0 l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      calc
        ψ x k l • e k l = e k 0 * (ψ x k l • p 0) * e 0 l := by
          rw [mul_smul_comm, smul_mul_assoc, hekl]
        _ = e k 0 * (e 0 k * x * e l 0) * e 0 l := by rw [← hψ x k l]
        _ = (e k 0 * e 0 k) * x * (e l 0 * e 0 l) := by noncomm_ring
        _ = p k * x * p l := by
          rw [he_mul k 0 0 k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            he_mul l 0 0 l, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), he_diag k, he_diag l]
    simp only [φ, Matrix.of_apply, hterm]
    calc
      ∑ k, ∑ l, p k * x * p l = ∑ k, p k * x * (∑ l, p l) := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ k, p k) * x * (∑ l, p l) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ = x := by rw [hp_sum, one_mul, mul_one]
  let equiv : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] A :=
    { toFun := φ
      invFun := fun x ↦ Matrix.of (ψ x)
      left_inv := hleft_inv
      right_inv := hright_inv
      map_mul' := fun M N ↦ by
        calc
          φ (M * N) = ∑ i, ∑ l, ∑ j, (M i j * N j l) • e i l := by
            simp only [φ, Matrix.mul_apply, Finset.sum_smul]
          _ = ∑ i, ∑ j, ∑ l, (M i j * N j l) • e i l := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, ∑ l, (M i j * N k l) • (e i j * e k l) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            symm
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [he_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            · intro k _ hkj
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have h0 : e i j * e k l = 0 := by
                rw [he_mul]
                simp [hkj.symm]
              rw [h0, smul_zero]
            · intro hnot
              exact absurd (Finset.mem_univ j) hnot
          _ = φ M * φ N := by
            simp only [φ]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      map_add' := fun M N ↦ by
        simp only [φ, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [φ, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      map_star' := fun M ↦ by
        simp only [φ, star_sum, star_smul, he_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
        exact Finset.sum_comm }
  exact ⟨n, hn, ⟨equiv.symm⟩⟩

end SimpleMatrix
end CStarAlgebra
