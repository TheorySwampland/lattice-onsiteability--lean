import Onsiteability.CornerExchange
import Mathlib.NumberTheory.Real.Irrational

/-! # A square-dimensional graded factor is a single matrix block -/

noncomputable section
namespace Onsiteability.Corner

variable {A : Type} [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A]
  (g : A ≃⋆ₐ[ℂ] A)

theorem matrix_dimension (n : ℕ) : Module.finrank ℂ (Mat n) = n ^ 2 := by
  unfold Mat
  rw [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one,pow_two]

theorem two_blocks (n : ℕ) :
    Module.finrank ℂ (Mat n × Mat n) = 2 * n ^ 2 := by
  rw [Module.finrank_prod,matrix_dimension,two_mul]

theorem dimension (hg : Function.Involutive g) (hi : Indecomposable g) :
    ∃ n : ℕ, 0 < n ∧ (Module.finrank ℂ A = n ^ 2 ∨ Module.finrank ℂ A = 2 * n ^ 2) := by
  obtain ⟨n,hn,h⟩ := classify g hg hi
  refine ⟨n,Nat.pos_of_ne_zero hn.out,?_⟩
  rcases h with ⟨⟨e⟩⟩ | ⟨e,_⟩
  · exact Or.inl (e.toAlgEquiv.toLinearEquiv.finrank_eq.trans (matrix_dimension n))
  · exact Or.inr (e.toAlgEquiv.toLinearEquiv.finrank_eq.trans (two_blocks n))

theorem nonsquare (m n : ℕ) (hn : 0 < n) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro he
  have h : (m : ℝ) ^ 2 = 2 * (n : ℝ)^2 := by exact_mod_cast he
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply irrational_sqrt_two.ne_rat ((m : ℚ) / n)
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have sq : ((m : ℝ) / n) ^ 2 = 2 := by
    rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero 2 ne)]
  rw [← sq,Real.sqrt_sq (by positivity)]

theorem full (hg : Function.Involutive g) (hi : Indecomposable g) {d : ℕ}
    (hd : Module.finrank ℂ A = d ^ 2) : Nonempty (A ≃⋆ₐ[ℂ] Mat d) := by
  obtain ⟨n,hn,h⟩ := classify g hg hi
  rcases h with ⟨⟨e⟩⟩ | ⟨e,_⟩
  · have h₁ := hd.symm.trans (e.toAlgEquiv.toLinearEquiv.finrank_eq.trans (matrix_dimension n))
    have he := Nat.pow_left_injective (by decide : 2 ≠ 0) h₁
    exact he.symm ▸ ⟨e⟩
  · exact False.elim (nonsquare d n (Nat.pos_of_ne_zero hn.out)
      (hd.symm.trans (e.toAlgEquiv.toLinearEquiv.finrank_eq.trans (two_blocks n))))

end Onsiteability.Corner
