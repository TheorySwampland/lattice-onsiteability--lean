import Onsiteability.CutWindow

/-!
# The exact support-dimension interpretation of IndexOneAt

Both windows use the inverse-conjugation convention of the problem.
The two reductions are interlocked at the same band, with the same input
regions, exteriors, parity, ambient trace and physical unitary.
-/

noncomputable section
namespace Onsiteability.Cut

variable {u : U} {S K J I V W L R O P : Region}
  (hu : u.val ∈ localAlg S)
  (h : Window u⁻¹ S K J I W L R O P)
  (k : Window u⁻¹ S J K I V R L P O)
  (i : I = V ⊔ W) (d : Disjoint V W)
include hu h k i d

theorem overlap_balance :
    (Module.finrank ℂ (edge u⁻¹ L I O) : ℂ) * (normalizedOverlapSq S K J 1 u : ℂ) =
      (states V : ℂ)^2 * (normalizedOverlapSq S K J u 1 : ℂ) := by
  have inv : (u⁻¹).val ∈ localAlg S := star_mem hu
  let p := DualBasis.standard (edge_le u⁻¹ L I O)
  let q := DualBasis.standard (edge_le u⁻¹ R I P)
  let w := DualBasis.standard (localAlg_mono h.2.2.1)
  let v := DualBasis.standard (localAlg_mono k.2.2.1)
  have ha : localAlg W ⊔ localAlg V = localAlg I := by rw [local_sup,sup_comm W V,i]
  have b := h.band
  have t := p.complement q w v b.generate (edge_graded b.preserves L I O)
    (edge_graded b.preserves R I P) b.pair ha (graded_local W) (graded_local V) (local_pair d.symm)
  have e : states I = states V * states W := by rw [i,states_sup d]
  rw [← h.reduce inv p w,← k.reduce inv q v,normalizedOverlap_swap S J K u 1,
    local_finrank,e,Nat.cast_mul,Nat.cast_pow,mul_pow] at t
  apply (mul_left_inj' (pow_ne_zero 2 (states_ne W))).mp
  rw [mul_right_comm,mul_right_comm ((states V : ℂ)^2)]
  exact t

theorem overlap_ratio :
    normalizedOverlapSq S K J u 1 / normalizedOverlapSq S K J 1 u =
      (ratio u⁻¹ L I O V : ℝ) := by
  have e := overlap_balance hu h k i d
  have f : (Module.finrank ℂ (edge u⁻¹ L I O) : ℝ) * normalizedOverlapSq S K J 1 u =
      (states V : ℝ)^2 * normalizedOverlapSq S K J u 1 := by exact_mod_cast e
  have v : (states V : ℝ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  rw [ratio,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,
    div_eq_div_iff (normalizedOverlap_pos _ _ _ _ _).ne' (pow_ne_zero 2 v),mul_comm]
  exact f.symm

/-- Equation (5) in squared and orientation-explicit form. -/
theorem overlap_index_sq : overlapIndex S K J u ^ 2 = (ratio u⁻¹ L I O V : ℝ) := by
  rw [overlapIndex,Real.sq_sqrt (div_pos (normalizedOverlap_pos _ _ _ _ _)
    (normalizedOverlap_pos _ _ _ _ _)).le,overlap_ratio hu h k i d]

/-- The literal, unnormalized finite-ring test is one exactly when the
left support has the full dimension of the left half band. -/
theorem index_one_iff : IndexOneAt S K J u ↔
    Module.finrank ℂ (edge u⁻¹ L I O) = states V ^ 2 := by
  have v : (states V : ℝ) ≠ 0 := by exact_mod_cast (states_pos V).ne'
  rw [indexOneAt_iff,overlapIndex,Real.sqrt_eq_one,overlap_ratio hu h k i d,
    ratio,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,
    div_eq_one_iff_eq (pow_ne_zero 2 v)]
  norm_cast

end Onsiteability.Cut
