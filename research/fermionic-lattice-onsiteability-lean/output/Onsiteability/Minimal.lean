import Onsiteability.Register

/-!
# Every occupation projection is minimal in its actual local algebra

Peel off spin factors and twisted fermion factors in the order of the
operator product. The two twisted diagonal entries are the original
occupation projections. Multiplicity from external registers is harmless.
-/

noncomputable section
namespace Onsiteability

theorem fermion_diagonal {R : Region} {x : Address} (hx : x ∉ R.1) (b : Bool) :
    (fermionFactor hx).E b b = modeUnit x b b := by
  cases b with
  | false => exact twisted_vacuum hx
  | true =>
    have he := (fermionFactor hx).total
    rw [Fintype.sum_bool,twisted_vacuum] at he
    change _ = occupied x
    rw [eq_sub_of_add_eq he,sub_sub_cancel]

theorem Ray.add_mode {R : Region} {P : Op} (h : Ray (localAlg R) P)
    {x : Address} (hx : x ∉ R.1) (b : Bool) :
    Ray (localAlg (R ⊔ ({x},∅))) (modeUnit x b b * P) := by
  have ht := (fermionFactor hx).extend_ray h (localAlg_mono le_sup_left)
    (mode_entries_mem hx) (fun _ ↦ mode_entries hx) b
  rw [← fermion_diagonal hx,((fermionFactor hx).comm b b _ h.mem).eq]
  exact ht

theorem Ray.add_spin {R : Region} {P : Op} (h : Ray (localAlg R) P)
    {x : Address} (hx : x ∉ R.2) (b : Fin (level x+1)) :
    Ray (localAlg (R ⊔ (∅,{x}))) (spin x b b * P) := by
  have ht := (bosonFactor hx).extend_ray h (localAlg_mono le_sup_left)
    (fun _ _ ↦ spin_mem (x := x) (by simp) _ _) (fun _ ↦ spin_entries hx) b
  have hc : Commute (spin x b b) P := (bosonFactor hx).comm b b _ h.mem
  rw [hc.eq]
  exact ht

namespace Port
variable {R : Region}

def area : List (Port R) → Region
  | [] => ⊥
  | i::l => area l ⊔ support i

theorem area_le (l : List (Port R)) : area l ≤ R := by
  induction l with
  | nil => exact bot_le
  | cons i l ih =>
    refine sup_le ih ?_
    cases i with
    | inl x => exact ⟨Finset.singleton_subset_iff.mpr x.property,bot_le⟩
    | inr x => exact ⟨bot_le, Finset.singleton_subset_iff.mpr x.property⟩

theorem support_le {i : Port R} {l : List (Port R)} (h : i ∈ l) : support i ≤ area l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_right
    · exact le_sup_of_le_left (ih h)

theorem area_order (R : Region) : area (order R) = R := by
  apply le_antisymm (area_le _)
  constructor
  · intro x hx
    have he := support_le (all (R := R) (.inl ⟨x,hx⟩))
    exact he.1 (Finset.mem_singleton_self x)
  · intro x hx
    have he := support_le (all (R := R) (.inr ⟨x,hx⟩))
    exact he.2 (Finset.mem_singleton_self x)

theorem disjoint_area {i : Port R} {l : List (Port R)} (h : i ∉ l) :
    Disjoint (support i) (area l) := by
  induction l with
  | nil => exact disjoint_bot_right
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    exact disjoint_sup_right.mpr ⟨ih h.2,disjoint h.1⟩

theorem minimal (a : ∀ i : Port R, State i) (l : List (Port R)) (hl : l.Nodup) :
    Ray (localAlg (area l)) ((frame R).word l a a) := by
  induction l with
  | nil => exact empty_even_ray.1
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hd := Prod.disjoint_iff.mp (disjoint_area hi)
    rw [Frame.cons,area]
    cases i with
    | inl x =>
      have hx : x.val ∉ (area l).1 :=
        Finset.disjoint_left.mp hd.1 (Finset.mem_singleton_self _)
      exact (ih ht).add_mode hx (a (.inl x))
    | inr x =>
      have hx : x.val ∉ (area l).2 :=
        Finset.disjoint_left.mp hd.2 (Finset.mem_singleton_self _)
      exact (ih ht).add_spin hx (a (.inr x))

end Port

theorem operatorUnit_minimal (R : Region) (a : Label R) :
    Ray (localAlg R) (operatorUnit R a a) := by
  have h := Port.minimal (Port.label R a) _ (Port.nodup R)
  rw [Port.area_order,Port.word] at h
  exact h

theorem operatorUnit_ne_zero (R : Region) (a b : Label R) : operatorUnit R a b ≠ 0 := by
  intro he
  have h := operatorUnit_target R a b
  rw [he,zero_mul] at h
  exact (operatorUnit_minimal R a).ne h.symm

/-- Rank-one decomposition of an arbitrary local operator, without taking
the ambient multiplicity space to be one-dimensional. -/
theorem operatorUnit_corner (R : Region) {X : Op} (hX : X ∈ localAlg R) (a b : Label R) :
    ∃ z : ℂ, operatorUnit R a a * X * operatorUnit R b b = z • operatorUnit R a b := by
  let U := operatorUnit R a b
  obtain ⟨z,hz⟩ := (operatorUnit_minimal R a).sandwich (X * star U)
    (mul_mem hX (star_mem (operatorUnit_mem R a b)))
  have he := congrArg (fun Y ↦ Y * U) hz
  change operatorUnit R a a * (X * star U) * operatorUnit R a a * U = (z • operatorUnit R a a) * U at he
  unfold U at he
  rw [mul_assoc _ (operatorUnit R a a), operatorUnit_row, smul_mul_assoc,
    operatorUnit_row, mul_assoc, mul_assoc X, operatorUnit_source, ← mul_assoc] at he
  exact ⟨z,he⟩

theorem operatorUnit_span (R : Region) {X : Op} (hX : X ∈ localAlg R) :
    ∃ z : Label R → Label R → ℂ, X = ∑ a, ∑ b, z a b • operatorUnit R a b := by
  choose z hz using fun a b ↦ operatorUnit_corner R hX a b
  refine ⟨z,?_⟩
  simp_rw [← hz,← Finset.mul_sum,operatorUnit_total,mul_one]
  rw [← Finset.sum_mul,operatorUnit_total,one_mul]

end Onsiteability
