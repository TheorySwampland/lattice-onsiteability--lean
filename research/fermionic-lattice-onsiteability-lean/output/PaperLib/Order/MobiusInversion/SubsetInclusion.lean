/- Google DeepMind, formal-papers 6fbdced1be1cb1154052f19f5ca64052e32dc819,
   PaperLib/Order/MobiusInversion/SubsetInclusion.lean. Apache-2.0, see
   PaperLib/LICENSE. Adapted for this unit by retaining only the first
   finite-set section and its imports. All proofs in that section are unchanged. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section

/-! ### 1. Subset-inclusion Möbius inversion on `Finset` -/

namespace Finset

/-- Alternating cardinality sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ X.card` over subsets
intermediate between `Y` and `A` in a commutative ring. -/
theorem sum_powerset_filter_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ X.card =
      if Y = A then (-1 : R) ^ A.card else 0 := by
  have hfilt : (A.powerset.filter fun X ↦ Y ⊆ X) = Icc Y A := by
    ext X
    simp only [mem_filter, mem_powerset, mem_Icc]
    exact and_comm
  have hdisj : ∀ Z ∈ (A \ Y).powerset, Disjoint Y Z := fun Z hZ ↦
    disjoint_sdiff.mono_right (mem_powerset.1 hZ)
  rw [hfilt, Icc_eq_image_powerset hYA, sum_image fun U hU V hV hUV ↦ by
    rw [← union_sdiff_cancel_left (hdisj U hU), hUV, union_sdiff_cancel_left (hdisj V hV)]]
  have hterm : ∀ Z ∈ (A \ Y).powerset, (-1 : R) ^ (Y ∪ Z).card =
      (-1 : R) ^ Y.card * (-1 : R) ^ Z.card := fun Z hZ ↦ by
    rw [card_union_of_disjoint (hdisj Z hZ), pow_add]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hint := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := A \ Y))
  push_cast at hint
  rw [hint]
  have hempty : A \ Y = ∅ ↔ Y = A := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ subset_antisymm hYA h, fun h ↦ h ▸ subset_rfl⟩
  split_ifs with h1 h2 h2
  · subst h2; ring
  · exact absurd (hempty.1 h1) h2
  · exact absurd (hempty.2 h2) h1
  · ring

/-- Shifted alternating cardinality sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ (A.card + X.card)`
over subsets intermediate between `Y` and `A`, evaluating to `1` if `Y = A` and `0` otherwise. -/
theorem sum_powerset_filter_neg_one_pow_add {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ (A.card + X.card) =
      if Y = A then (1 : R) else 0 := by
  have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Y ⊆ X),
      (-1 : R) ^ (A.card + X.card) = (-1 : R) ^ A.card * (-1 : R) ^ X.card := fun X _ ↦
    pow_add (-1 : R) A.card X.card
  rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_filter_neg_one_pow hYA]
  split_ifs with hYA_eq
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · ring

/-- Difference-exponent alternating sum `∑ X ∈ A.powerset with Y ⊆ X, (-1) ^ (A.card - X.card)`
over subsets intermediate between `Y` and `A`, evaluating to `1` if `Y = A` and `0` otherwise. -/
theorem sum_powerset_filter_neg_one_pow_sub {α R : Type*} [DecidableEq α] [CommRing R]
    {Y A : Finset α} (hYA : Y ⊆ A) :
    ∑ X ∈ A.powerset with Y ⊆ X, (-1 : R) ^ (A.card - X.card) =
      if Y = A then (1 : R) else 0 := by
  have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Y ⊆ X),
      (-1 : R) ^ (A.card - X.card) = (-1 : R) ^ (A.card + X.card) := fun X hX ↦ by
    have hXA : X ⊆ A := mem_powerset.1 (mem_filter.1 hX).1
    have hcard : X.card ≤ A.card := card_le_card hXA
    calc
      (-1 : R) ^ (A.card - X.card)
        = (-1 : R) ^ (A.card - X.card) * ((-1 : R) ^ X.card * (-1 : R) ^ X.card) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : R) ^ ((A.card - X.card + X.card) + X.card) := by ring
      _ = (-1 : R) ^ (A.card + X.card) := by rw [Nat.sub_add_cancel hcard]
  rw [sum_congr rfl hterm]
  exact sum_powerset_filter_neg_one_pow_add hYA

/-- **Predicate-filtered subset-inclusion Möbius inversion**: for any decidable predicate `P` on
`Finset α`, any `R`-module-valued function `Φ : Finset α → E`, and any `A : Finset α` satisfying
`P A`, alternating inclusion sums recover `Φ A` from downward cumulative sums over `P`. -/
theorem sum_powerset_mobius_inversion_filter {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (P : Finset α → Prop) [DecidablePred P]
    (Φ : Finset α → E) {A : Finset α} (hA : P A) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset with P Y, Φ Y) = Φ A := by
  classical
  have hswap : ∀ X ∈ A.powerset,
      (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset with P Y, Φ Y) =
        ∑ Y ∈ A.powerset with P Y,
          if Y ⊆ X then (-1 : R) ^ (A.card + X.card) • Φ Y else 0 := fun X hX ↦ by
    rw [smul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext Y
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hYX, hPY⟩ ↦ ⟨⟨hYX.trans (mem_powerset.1 hX), hPY⟩, hYX⟩,
      fun ⟨⟨_, hPY⟩, hYX⟩ ↦ ⟨hYX, hPY⟩⟩
  rw [sum_congr rfl hswap, sum_comm]
  have hinner : ∀ Y ∈ A.powerset.filter P,
      (∑ X ∈ A.powerset, if Y ⊆ X then (-1 : R) ^ (A.card + X.card) • Φ Y else 0) =
        if Y = A then Φ Y else 0 := fun Y hY ↦ by
    rw [← sum_filter, ← sum_smul,
      sum_powerset_filter_neg_one_pow_add (mem_powerset.1 (mem_filter.1 hY).1)]
    split_ifs <;> simp
  rw [sum_congr rfl hinner, sum_congr rfl fun Y _ ↦ if_congr eq_comm rfl rfl]
  exact sum_ite_eq_of_mem (A.powerset.filter P) A Φ
    (mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hA⟩)

/-- **Unfiltered subset-inclusion Möbius inversion**: for any `R`-module-valued function
`Φ : Finset α → E` and any `A : Finset α`, alternating inclusion sums recover `Φ A` from the
downward cumulative sums `∑ Y ∈ X.powerset, Φ Y`. -/
theorem sum_powerset_mobius_inversion {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (Φ : Finset α → E) (A : Finset α) :
    ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • (∑ Y ∈ X.powerset, Φ Y) = Φ A := by
  classical
  simpa using sum_powerset_mobius_inversion_filter (R := R) (fun _ ↦ True) Φ (A := A) trivial

/-- **Bidirectional subset-inclusion Möbius transform equivalence**: `Ψ` is the downward powerset
cumulative sum of `Φ` everywhere if and only if `Φ` is the alternating powerset transform of `Ψ`
everywhere. -/
theorem sum_powerset_mobius_iff {α E R : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] (Φ Ψ : Finset α → E) :
    (∀ A, Ψ A = ∑ Y ∈ A.powerset, Φ Y) ↔
      (∀ A, Φ A = ∑ X ∈ A.powerset, (-1 : R) ^ (A.card + X.card) • Ψ X) := by
  classical
  refine ⟨fun hΨ A ↦ ?_, fun hΦ A ↦ ?_⟩
  · simp_rw [hΨ]
    exact (sum_powerset_mobius_inversion (R := R) Φ A).symm
  · have hswap : ∀ X ∈ A.powerset,
        (∑ Z ∈ X.powerset, (-1 : R) ^ (X.card + Z.card) • Ψ Z) =
          ∑ Z ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 :=
        fun X hX ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext Z
      simp only [mem_filter, mem_powerset]
      exact ⟨fun hZX ↦ ⟨hZX.trans (mem_powerset.1 hX), hZX⟩, fun ⟨_, hZX⟩ ↦ hZX⟩
    have hcol : ∀ Z ∈ A.powerset,
        (∑ X ∈ A.powerset with Z ⊆ X, (-1 : R) ^ (X.card + Z.card)) =
          if Z = A then (1 : R) else 0 := fun Z hZ ↦ by
      have hterm : ∀ X ∈ A.powerset.filter (fun X ↦ Z ⊆ X),
          (-1 : R) ^ (X.card + Z.card) = (-1 : R) ^ Z.card * (-1 : R) ^ X.card := fun X _ ↦ by
        rw [add_comm, pow_add]
      rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_filter_neg_one_pow (mem_powerset.1 hZ)]
      split_ifs with hZA
      · subst hZA; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      · ring
    calc
      Ψ A = ∑ Z ∈ A.powerset, (if Z = A then (1 : R) else 0) • Ψ Z := by
            have h := sum_ite_eq_of_mem A.powerset A Ψ (mem_powerset.2 Subset.rfl)
            rw [← h]
            refine sum_congr rfl fun Z _ ↦ ?_
            by_cases hZA : Z = A
            · subst hZA; simp
            · have hAZ : A ≠ Z := Ne.symm hZA
              simp [hZA, hAZ]
      _ = ∑ Z ∈ A.powerset,
            (∑ X ∈ A.powerset with Z ⊆ X, (-1 : R) ^ (X.card + Z.card)) • Ψ Z := by
            refine sum_congr rfl fun Z hZ ↦ ?_
            rw [hcol Z hZ]
      _ = ∑ Z ∈ A.powerset,
            ∑ X ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 := by
            refine sum_congr rfl fun Z _ ↦ ?_
            rw [sum_smul, ← sum_filter]
      _ = ∑ X ∈ A.powerset,
            ∑ Z ∈ A.powerset, if Z ⊆ X then (-1 : R) ^ (X.card + Z.card) • Ψ Z else 0 :=
            sum_comm
      _ = ∑ X ∈ A.powerset, ∑ Z ∈ X.powerset, (-1 : R) ^ (X.card + Z.card) • Ψ Z := by
            refine sum_congr rfl fun X hX ↦ (hswap X hX).symm
      _ = ∑ X ∈ A.powerset, Φ X := by
            refine sum_congr rfl fun X _ ↦ (hΦ X).symm

end Finset
