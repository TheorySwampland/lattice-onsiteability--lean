import Onsiteability.Support
import Onsiteability.Phase

/-!
# Even minimal projections in any finite mixed region

A ray is minimal inside the finite local algebra, allowing arbitrary multiplicity
in the ambient Hilbert representation. We use commuting matrix factors to extend
a ray by a single basis state, including the vacuum of a fresh fermionic mode.
-/

noncomputable section
namespace Onsiteability

/-- A rank-one projection in the indicated factor. -/
structure Ray (S : StarSubalgebra ℂ Op) (P : Op) : Prop where
  mem : P ∈ S
  ne : P ≠ 0
  adj : star P = P
  idem : P * P = P
  sandwich : ∀ X ∈ S, ∃ z : ℂ, P * X * P = z • P

namespace MatrixFactor

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S T : StarSubalgebra ℂ Op} (m : MatrixFactor S ι) {P : Op}

theorem entry_ne (hp : P ∈ S) (hne : P ≠ 0) (o : ι) : P * m.E o o ≠ 0 := by
  intro h
  have empty (i : ι) : P * m.E i i = 0 := by
    calc
      _ = m.E i o * (P * m.E o o) * m.E o i := by
        rw [← mul_assoc (m.E i o), (m.comm _ _ _ hp).eq, mul_assoc P, m.mul,
          ite_eq_left rfl, mul_assoc P, m.mul, ite_eq_left rfl]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  apply hne
  calc
    P = P * ∑ i, m.E i i := by rw [m.total, mul_one]
    _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ ↦ empty i

theorem extend_ray (h : Ray S P) (hst : S ≤ T)
    (he : ∀ i j, m.E i j ∈ T) (ha : ∀ X ∈ T, m.HasEntries X) (o : ι) :
    Ray T (P * m.E o o) := by
  have hc := (m.comm o o _ h.mem).eq
  refine ⟨mul_mem (hst h.mem) (he _ _), m.entry_ne h.mem h.ne o, ?_, ?_, ?_⟩
  · rw [star_mul, m.adj, h.adj, hc]
  · rw [mul_assoc, ← mul_assoc (m.E o o), hc, mul_assoc P (m.E o o),
      m.mul, ite_eq_left rfl, ← mul_assoc, h.idem]
  · intro X hx
    obtain ⟨z,hz,hz'⟩ := ha X hx o o
    obtain ⟨a,ha⟩ := h.sandwich z hz
    refine ⟨a, ?_⟩
    calc
      _ = P * (m.E o o * X * m.E o o) * P := by
        conv_lhs => rhs; rw [← hc]
        simp only [mul_assoc]
      _ = (P * z * P) * m.E o o := by
        rw [hz', (m.comm _ _ _ hz).eq]
        simp only [mul_assoc, hc]
      _ = _ := by rw [ha, smul_mul_assoc]

end MatrixFactor

theorem spin_entries {R : Region} {x : Address} (hx : x ∉ R.2)
    {X : Op} (h : X ∈ localAlg (R ⊔ (∅, {x}))) : (bosonFactor hx).HasEntries X := by
  let m := bosonFactor hx
  refine MatrixFactor.adjoin ?_ h
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, a, b, rfl⟩)
  · exact m.of_mem (create_mem (by simpa using hy))
  · rcases Finset.mem_union.mp hy with h | h
    · exact m.of_mem (spin_mem h _ _)
    · have hxy : y = x := Finset.mem_singleton.mp h
      subst y
      exact m.matrix a b

theorem mode_entries {R : Region} {x : Address} (hx : x ∉ R.1)
    {X : Op} (h : X ∈ localAlg (R ⊔ ({x}, ∅))) : (fermionFactor hx).HasEntries X := by
  let m := fermionFactor hx
  refine MatrixFactor.adjoin ?_ h
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, a, b, rfl⟩)
  · rcases Finset.mem_union.mp hy with h | h
    · exact m.of_mem (create_mem h)
    · have hxy : y = x := Finset.mem_singleton.mp h
      subst y
      have h := (m.of_mem (regionParity_local R).1).mul (m.matrix true false)
      change m.HasEntries ((regionParity R).val * (star (regionParity R).val * create x)) at h
      rw [← mul_assoc, (regionParity R).property.2, one_mul] at h
      exact h
  · exact m.of_mem (spin_mem (by simpa using hy) _ _)

theorem mode_entries_mem {R : Region} {x : Address} (hx : x ∉ R.1) (a b : Bool) :
    (fermionFactor hx).E a b ∈ localAlg (R ⊔ ({x}, ∅)) := by
  have ht : twisted R x ∈ localAlg (R ⊔ ({x}, ∅)) :=
    mul_mem ((regionParity_local R).inv.mono le_sup_left).1 (create_mem (by simp))
  cases a <;> cases b
  · exact mul_mem (star_mem ht) ht
  · exact star_mem ht
  · exact ht
  · exact mul_mem ht (star_mem ht)

theorem twisted_vacuum {R : Region} {x : Address} (hx : x ∉ R.1) :
    (fermionFactor hx).E false false = 1 - occupied x := by
  change star (star (regionParity R).val * create x) *
    (star (regionParity R).val * create x) = _
  rw [star_mul, star_star, mul_assoc, ← mul_assoc (regionParity R).val,
    (regionParity R).property.2, one_mul]
  exact eq_sub_of_add_eq' (by simpa [occupied] using create_star_anticomm x x)

/-- An even vector in the region represented by its local minimal projection. -/
def EvenRay (R : Region) (P : Op) : Prop :=
  Ray (localAlg R) P ∧ (regionParity R).val * P = P

theorem empty_even_ray : EvenRay ⊥ 1 := by
  let _ := hilbert_nontrivial
  refine ⟨⟨one_mem _, one_ne_zero, star_one _, one_mul _, fun X hx ↦ ?_⟩, ?_⟩
  · have hbot : localAlg ⊥ ≤ (⊥ : StarSubalgebra ℂ Op) :=
      StarAlgebra.adjoin_le (by simp [generator])
    obtain ⟨z, rfl⟩ := StarSubalgebra.mem_bot.mp (hbot hx)
    exact ⟨z, by rw [one_mul, mul_one, Algebra.algebraMap_eq_smul_one]⟩
  · rw [parity_bosonic (by rfl)]
    exact one_mul _

theorem EvenRay.spin {R : Region} {P : Op} (h : EvenRay R P)
    {x : Address} (hx : x ∉ R.2) (o : Fin (level x + 1)) :
    EvenRay (R ⊔ (∅,{x})) (P * Onsiteability.spin x o o) := by
  refine ⟨(bosonFactor hx).extend_ray h.1 (localAlg_mono le_sup_left)
    (fun _ _ ↦ spin_mem (x := x) (by simp) _ _) (fun _ ↦ spin_entries hx) o, ?_⟩
  rw [show regionParity (R ⊔ (∅,{x})) = regionParity R by simp [regionParity],
    ← mul_assoc, h.2]

theorem EvenRay.mode {R : Region} {P : Op} (h : EvenRay R P)
    {x : Address} (hx : x ∉ R.1) :
    EvenRay (R ⊔ ({x},∅)) (P * (1 - occupied x)) := by
  have ht := (fermionFactor hx).extend_ray h.1 (localAlg_mono le_sup_left)
    (mode_entries_mem hx) (fun _ ↦ mode_entries hx) false
  rw [twisted_vacuum] at ht
  refine ⟨ht, ?_⟩
  have hd : Disjoint R ({x}, ∅) := by simp [Prod.disjoint_iff,hx]
  have hp : regionParity ({x}, ∅) = modeParity x := by simp [regionParity]
  have hc := commute_external (Prod.disjoint_iff.mp hd.symm)
    (modeParity_local (x := x) (by simp)).1 (modeParity_local (R := ({x},∅)) (x := x) (by simp)).2 h.1.mem
  have hv : (modeParity x).val * (1 - occupied x) = 1 - occupied x := by
    change (1 - occupied x - occupied x) * (1 - occupied x) = _
    simp only [mul_sub, mul_one, sub_mul, one_mul, occupied_idempotent]
    abel
  rw [regionParity_sup hd, hp]
  change (regionParity R).val * (modeParity x).val * _ = _
  rw [mul_assoc, ← mul_assoc (modeParity x).val, hc.eq, mul_assoc P, hv, ← mul_assoc, h.2]

/-- Every finite region has an even minimal projection. No irreducibility of
the ambient representation is assumed. -/
theorem even_ray (R : Region) : ∃ P, EvenRay R P := by
  obtain ⟨s,t⟩ := R
  have first : ∃ P, EvenRay (s,∅) P := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, empty_even_ray⟩
    | @insert x s hx ih =>
      obtain ⟨P,hP⟩ := ih
      exact ⟨_, by simpa [Finset.union_comm] using hP.mode hx⟩
  induction t using Finset.induction_on with
  | empty => exact first
  | @insert x t hx ih =>
    obtain ⟨P,hP⟩ := ih
    exact ⟨_, by simpa [Finset.union_comm] using hP.spin hx 0⟩

end Onsiteability
