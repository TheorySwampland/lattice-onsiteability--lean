import Onsiteability.CutClassification

/-!
# Exact value group and matrix blocks at index one

Both conclusions start from the finite-window test of the problem.
The matrix identifications here preserve star and scalar multiplication.
No grading-preserving conjugator is postulated or claimed at this stage.
-/

noncomputable section
namespace Onsiteability.Cut

variable {u : U} {S K J I V W L R O P : Region}

theorem Band.center (b : Band u L R I O P) : ScalarEvenCenter I (edge u L I O) :=
  scalar_even_center b.generate (edge_graded b.preserves R I P) b.pair

theorem Band.shape (b : Band u L R I O P) :
    ∃ n : ℕ, 0 < n ∧ (Module.finrank ℂ (edge u L I O) = n ^ 2 ∨
      Module.finrank ℂ (edge u L I O) = 2 * n ^ 2) :=
  graded_dimension (edge_le ..) (edge_graded b.preserves L I O) b.center

theorem Band.matrix (b : Band u L R I O P) (a : Module.finrank ℂ (edge u L I O) = states V ^ 2) :
    Nonempty (edge u L I O ≃⋆ₐ[ℂ] localAlg V) := by
  obtain ⟨f⟩ := graded_full (edge_le ..) (edge_graded b.preserves L I O) b.center a
  obtain ⟨g⟩ := full_local V
  exact ⟨f.trans g.symm⟩

theorem Band.complement_size (b : Band u L R I O P) (i : I = V ⊔ W)
    (d : Disjoint V W) (a : Module.finrank ℂ (edge u L I O) = states V ^ 2) :
    Module.finrank ℂ (edge u R I P) = states W ^ 2 := by
  have e := b.dimension
  have y : states I = states V * states W := by rw [i,states_sup d]
  rw [a,y,mul_pow] at e
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (states_pos V) 2) e

variable (hu : u.val ∈ localAlg S)
  (h : Window u⁻¹ S K J I W L R O P) (k : Window u⁻¹ S J K I V R L P O)
  (i : I = V ⊔ W) (d : Disjoint V W)
include hu h k i d

theorem index_one_blocks (one : IndexOneAt S K J u) :
    Nonempty (edge u⁻¹ L I O ≃⋆ₐ[ℂ] localAlg V) ∧
      Nonempty (edge u⁻¹ R I P ≃⋆ₐ[ℂ] localAlg W) := by
  have a := (index_one_iff hu h k i d).mp one
  exact ⟨h.band.matrix a,h.band.symm.matrix (h.band.complement_size i d a)⟩

theorem index_values :
    ∃ q : ℚ, 0 < q ∧ (overlapIndex S K J u = q ∨ overlapIndex S K J u = Real.sqrt 2 * q) := by
  obtain ⟨n,hn,a⟩ := h.band.shape
  have v := states_pos V
  refine ⟨(n : ℚ) / states V,by positivity,?_⟩
  have e := overlap_ratio hu h k i d
  rw [overlapIndex,e,ratio,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rcases a with a | a
  · left
    rw [a,Nat.cast_pow,← div_pow,Real.sqrt_sq (by positivity)]
  · right
    rw [a,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_div_assoc,← div_pow,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (by positivity)]

end Onsiteability.Cut
