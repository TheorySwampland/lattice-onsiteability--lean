import Onsiteability.Support
import Onsiteability.Phase

/-!
# Diagonal gates in an actual graded finite-volume algebra

Locality is derived from single-coordinate tests. If different eigenvalues
can always be distinguished inside S, an external operator has zero matrix
blocks between them. The local commutant theorem then puts the gate in S.
We permit degenerate label eigenspaces.
-/

noncomputable section
namespace Onsiteability

/-- Additive notation for the exact unit circle. -/
abbrev Angle := Additive Phase

/-- Scalar acting on the common factor. -/
def scalar (z : Angle) : Op := (phase z.toMul).val

@[simp] theorem scalar_zero : scalar 0 = 1 := by
  change (phase 1).val = _
  rw [map_one]
  rfl

theorem scalar_add (z w : Angle) : scalar (z+w) = scalar z * scalar w :=
  congrArg Subtype.val (map_mul phase z.toMul w.toMul)

theorem scalar_comm (z : Angle) (X : Op) : Commute (scalar z) X :=
  Algebra.commutes z.toMul.val X

@[simp] theorem star_scalar (z : Angle) : star (scalar z) = scalar (-z) := by
  change ((phase z.toMul)⁻¹).val = (phase (z.toMul)⁻¹).val
  rw [map_inv]

/-- A resolution of the identity by even orthogonal projections in the
finite region, with no assumption on their individual ranks. -/
structure Resolution (R : Region) (I : Type) [Fintype I] where
  P : I → Op
  mem : ∀ i, P i ∈ localAlg R
  even : ∀ i, IsEven (P i)
  adj : ∀ i, star (P i) = P i
  idem : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

namespace Resolution
variable {R : Region} {I : Type} [Fintype I] (p : Resolution R I)

/-- Equality checked on all columns of the finite resolution. -/
theorem ext_right {X Y : Op} (h : ∀ i, X * p.P i = Y * p.P i) : X = Y := by
  have he : ∑ i, X * p.P i = ∑ i, Y * p.P i := Finset.sum_congr rfl fun i _ ↦ h i
  rw [← Finset.mul_sum, ← Finset.mul_sum, p.total, mul_one, mul_one] at he
  exact he

theorem ext_blocks {X Y : Op} (h : ∀ i j, p.P i * X * p.P j = p.P i * Y * p.P j) :
    X = Y := by
  have he : ∑ i, p.P i * X = ∑ i, p.P i * Y :=
    Finset.sum_congr rfl fun i _ ↦ p.ext_right (h i)
  rw [← Finset.sum_mul, ← Finset.sum_mul, p.total, one_mul, one_mul] at he
  exact he

def diag (f : I → Angle) : Op := ∑ i, scalar (f i) * p.P i

theorem diag_right (f : I → Angle) (i : I) :
    p.diag f * p.P i = scalar (f i) * p.P i := by
  classical
  rw [diag, Finset.sum_mul, Finset.sum_eq_single i, mul_assoc, p.idem]
  · exact fun j _ hj ↦ by rw [mul_assoc, p.orthogonal _ _ hj, mul_zero]
  · simp

theorem diag_star (f : I → Angle) : star (p.diag f) = p.diag (fun i ↦ -f i) := by
  rw [diag, star_sum, diag]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [star_mul, p.adj, star_scalar, (scalar_comm _ _).eq])

theorem diag_left (f : I → Angle) (i : I) :
    p.P i * p.diag f = scalar (f i) * p.P i := by
  have he := congrArg star (p.diag_right (fun i ↦ -f i) i)
  simp only [star_mul, p.adj, p.diag_star, star_scalar, neg_neg] at he
  exact he.trans (scalar_comm _ _).symm.eq

theorem diag_product (f h : I → Angle) :
    p.diag f * p.diag h = p.diag (fun i ↦ f i + h i) := by
  apply p.ext_right
  intro i
  rw [mul_assoc, p.diag_right, ← mul_assoc, (scalar_comm _ _).symm.eq,
    mul_assoc, p.diag_right f, p.diag_right, ← mul_assoc, ← scalar_add, add_comm]

theorem diag_unitary (f : I → Angle) : p.diag f ∈ unitary Op := by
  rw [Unitary.mem_iff, p.diag_star, p.diag_product, p.diag_product]
  simp [diag, p.total]

/-- The diagonal unitary with the specified phases. -/
def gate (f : I → Angle) : U := ⟨p.diag f, p.diag_unitary f⟩

theorem gate_local (f : I → Angle) : LocalEven R (p.gate f) := by
  constructor
  · exact sum_mem fun i _ ↦ mul_mem (phase_local R (f i).toMul).1 (p.mem i)
  · change grade (p.diag f) = p.diag f
    rw [diag, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, show grade (scalar (f i)) = scalar (f i) from (phase_local R _).2,
      show grade (p.P i) = p.P i from p.even i]

/-- All distinct values can be distinguished by local even operators. -/
def Detectable (S : Region) (f : I → Angle) : Prop :=
  ∀ i j, f i ≠ f j → ∃ Z ∈ localAlg S, IsEven Z ∧ p.P i * Z = p.P i ∧ Z * p.P j = 0

theorem gate_on {S : Region} {f : I → Angle} (h : p.Detectable S f) :
    LocalEven S (p.gate f) := by
  apply Supported.localEven
  refine ⟨⟨R, p.gate_local f⟩, fun T hd X hx ↦ ?_⟩
  have hc : (p.gate f).val * X = X * (p.gate f).val := by
    apply p.ext_blocks
    intro i j
    change p.P i * (p.diag f * X) * p.P j = p.P i * (X * p.diag f) * p.P j
    rw [← mul_assoc, p.diag_left, mul_assoc (p.P i) (X * _), mul_assoc X, p.diag_right,
      ← mul_assoc X, (scalar_comm (f j) X).symm.eq, mul_assoc (scalar (f j)) X,
      ← mul_assoc (p.P i) (scalar _), (scalar_comm (f j) _).symm.eq]
    simp only [mul_assoc]
    by_cases he : f i = f j
    · rw [he]
    · obtain ⟨Z,hz,heven,hl,hr⟩ := h i j he
      have he0 : p.P i * (X * p.P j) = 0 := by
        calc
          _ = p.P i * Z * (X * p.P j) := by rw [hl]
          _ = 0 := by
            rw [mul_assoc, ← mul_assoc Z, (commute_external hd hz heven hx).eq,
              mul_assoc X, hr, mul_zero, mul_zero]
      rw [he0, mul_zero, mul_zero]
  rw [conjugate_apply, hc, mul_assoc, (p.gate f).property.2, mul_one]

end Resolution
end Onsiteability
