import Onsiteability.Product
import Onsiteability.Propagation

/-!
# Removing a commuting full matrix factor

An elementary proof of the finite relative commutant calculation. We keep
entries in the remaining star algebra and work with arbitrary matrix units,
so neither a dimension formula nor an abstract tensor-product isomorphism
has to be assumed. This is useful for auditing operational support in Atlas 96.
-/

noncomputable section
namespace Onsiteability

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Matrix units commuting with a specified star algebra. -/
structure MatrixFactor (S : StarSubalgebra ℂ A) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Entry of the system of matrix units. -/
  E : ι → ι → A
  /-- Multiplication of two matrix units. -/
  mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0
  /-- The algebraic star is the adjoint of a matrix unit. -/
  adj : ∀ i j, star (E i j) = E j i
  /-- All diagonal projections sum to the identity. -/
  total : ∑ i, E i i = 1
  /-- Entries commute with the remaining factor. -/
  comm : ∀ i j x, x ∈ S → Commute (E i j) x

namespace MatrixFactor
variable {S : StarSubalgebra ℂ A} (m : MatrixFactor S ι)

/-- The matrix coefficient at each pair of indices lies in the smaller algebra. -/
def HasEntries (X : A) : Prop :=
  ∀ i j, ∃ z ∈ S, ∀ a b, m.E a i * X * m.E j b = m.E a b * z

theorem of_mem {x : A} (h : x ∈ S) : m.HasEntries x := by
  intro i j
  by_cases he : i = j
  · subst j
    refine ⟨x, h, fun a b ↦ ?_⟩
    rw [mul_assoc, (m.comm _ _ _ h).symm.eq, ← mul_assoc, m.mul, ite_eq_left rfl]
  · refine ⟨0, zero_mem _, fun a b ↦ ?_⟩
    rw [mul_assoc, (m.comm _ _ _ h).symm.eq, ← mul_assoc, m.mul, ite_eq_right he, zero_mul, mul_zero]

theorem matrix (r s : ι) : m.HasEntries (m.E r s) := by
  intro i j
  by_cases hr : i = r
  · by_cases hs : s = j
    · exact ⟨1, one_mem _, fun a b ↦ by rw [m.mul, ite_eq_left hr, m.mul, ite_eq_left hs, mul_one]⟩
    · exact ⟨0, zero_mem _, fun a b ↦ by rw [m.mul, ite_eq_left hr, m.mul, ite_eq_right hs, mul_zero]⟩
  · exact ⟨0, zero_mem _, fun a b ↦ by rw [m.mul, ite_eq_right hr, zero_mul, mul_zero]⟩

variable {m} {X Y : A}

theorem HasEntries.add (hx : m.HasEntries X) (hy : m.HasEntries Y) :
    m.HasEntries (X+Y) := by
  intro i j
  obtain ⟨x,hx,he⟩ := hx i j
  obtain ⟨y,hy,hf⟩ := hy i j
  exact ⟨x+y, add_mem hx hy, fun a b ↦ by rw [mul_add, add_mul, he, hf, mul_add]⟩

theorem HasEntries.adjoint (hx : m.HasEntries X) : m.HasEntries (star X) := by
  intro i j
  obtain ⟨x,hx,he⟩ := hx j i
  refine ⟨star x, star_mem hx, fun a b ↦ ?_⟩
  have h := congrArg star (he b a)
  rw [star_mul, star_mul, star_mul, m.adj, m.adj, m.adj, ← mul_assoc,
    (m.comm _ _ _ (star_mem hx)).symm.eq] at h
  exact h

theorem HasEntries.mul (hx : m.HasEntries X) (hy : m.HasEntries Y) :
    m.HasEntries (X*Y) := by
  intro i j
  choose x hx he using hx i
  choose y hy hf using fun k ↦ hy k j
  refine ⟨∑ k, x k * y k, sum_mem fun k _ ↦ mul_mem (hx k) (hy k), fun a b ↦ ?_⟩
  calc
    _ = (m.E a i * X) * (∑ k, m.E k k) * (Y * m.E j b) := by
      rw [m.total, mul_one, mul_assoc, mul_assoc, mul_assoc]
    _ = ∑ k, (m.E a i * X * m.E k k) * (m.E k k * Y * m.E j b) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (m.E k k), ← mul_assoc _ (m.E k k),
        mul_assoc (m.E a i * X) (m.E k k) (m.E k k), m.mul, ite_eq_left rfl]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [he k, hf k, mul_assoc, ← mul_assoc (x k), (m.comm _ _ _ (hx k)).symm.eq,
        mul_assoc, ← mul_assoc, m.mul, ite_eq_left rfl]

theorem adjoin {T : Set A} (h : ∀ x ∈ T, m.HasEntries x)
    (hx : X ∈ StarAlgebra.adjoin ℂ T) : m.HasEntries X := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap z => exact m.of_mem (S.algebraMap_mem z)
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact h.mul k
  | star _ _ h => exact h.adjoint

theorem HasEntries.eliminate (h : m.HasEntries X) (o : ι)
    (hc : ∀ i j, Commute X (m.E i j)) : X ∈ S := by
  obtain ⟨z,hz,he⟩ := h o o
  have eq (i : ι) : m.E i i * X = m.E i i * z := by
    have hi := he i i
    rw [mul_assoc, (hc _ _).eq, ← mul_assoc, m.mul, ite_eq_left rfl] at hi
    exact hi
  have hx : X = z := by
    have hs : ∑ i, m.E i i * X = ∑ i, m.E i i * z := Finset.sum_congr rfl fun i _ ↦ eq i
    rw [← Finset.sum_mul, ← Finset.sum_mul, m.total, one_mul, one_mul] at hs
    exact hs
  exact hx.symm ▸ hz

end MatrixFactor
end Onsiteability
