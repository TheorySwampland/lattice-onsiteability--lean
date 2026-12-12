import Onsiteability.MatrixFactor
import Onsiteability.Grading

/-!
# Equivalence of operational support and membership in the finite graded algebra

For a finite even unitary, fixing all unused registers in the common representation
leaves exactly the allowed finite matrix algebra. To peel off a fermion, twist the
creator by the inverse parity of the remaining modes. This gives commuting ordinary
two-by-two matrix units without changing the CAR of the extra mode.
-/

noncomputable section
namespace Onsiteability

section Mode

variable {A : Type} [Ring A] [StarRing A]

/-- Single-mode matrix units for an arbitrary CAR creator. -/
def carUnit (c : A) : Bool → Bool → A
  | false, false => star c * c
  | false, true => star c
  | true, false => c
  | true, true => c * star c

theorem carUnit_mul {c : A} (hc : c * c = 0) (hn : c * star c + star c * c = 1)
    (a b i j : Bool) :
    carUnit c a b * carUnit c i j = if b = i then carUnit c a j else 0 := by
  have hs : star c * star c = 0 := by rw [← star_mul, hc, star_zero]
  have h1 : c * (star c * c) = c := by
    rw [eq_sub_of_add_eq' hn, mul_sub, mul_one, ← mul_assoc, hc, zero_mul, sub_zero]
  have h2 : star c * (c * star c) = star c := by
    rw [eq_sub_of_add_eq hn, mul_sub, mul_one, ← mul_assoc, hs, zero_mul, sub_zero]
  have h3 (z : A) : c * (c * z) = 0 := by rw [← mul_assoc, hc, zero_mul]
  have h4 (z : A) : star c * (star c * z) = 0 := by rw [← mul_assoc, hs, zero_mul]
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [carUnit, mul_assoc, hc, hs, h1, h2, h3, h4]

theorem star_carUnit (c : A) (a b : Bool) :
    star (carUnit c a b) = carUnit c b a := by cases a <;> cases b <;> simp [carUnit]

theorem carUnit_commute {c x : A} (h : Commute x c) (hs : Commute x (star c))
    (a b : Bool) : Commute x (carUnit c a b) := by
  cases a <;> cases b
  · exact hs.mul_right h
  · exact hs
  · exact h
  · exact h.mul_right hs

end Mode

/-- Apply the adjoint of regional parity to an outside creator. -/
def twisted (R : Region) (x : Address) : Op := ((regionParity R)⁻¹).val * create x

theorem twisted_commute {R : Region} {x : Address} (hx : x ∉ R.1)
    {Y : Op} (hy : Y ∈ localAlg R) : Commute (twisted R x) Y := by
  have hp := (regionParity R).property.1
  have h := (create_crosses hx hy).1
  rw [← regionParity_conjugate hy, conjugate_apply] at h
  change star (regionParity R).val * create x * Y = Y * (star (regionParity R).val * create x)
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, ← mul_assoc, hp, one_mul, mul_assoc]

theorem twisted_anticomm {R : Region} {x : Address} (hx : x ∉ R.1) :
    twisted R x * star (twisted R x) + star (twisted R x) * twisted R x = 1 := by
  let u := (regionParity R)⁻¹
  have hloc : LocalEven R u := (regionParity_local R).inv
  have hs : Separate R ({x}, ∅) := by simp [Separate, hx]
  have hn : create x * star (create x) ∈ localAlg ({x}, ∅) :=
    mul_mem (create_mem (by simp)) (star_mem (create_mem (by simp)))
  have he := hloc.fixes hs hn
  rw [conjugate_apply] at he
  change u.val * create x * star (u.val * create x) + star (u.val * create x) * (u.val * create x) = _
  rw [star_mul, ← mul_assoc, mul_assoc u.val (create x), he,
    mul_assoc (star (create x)), ← mul_assoc (star u.val), u.property.1, one_mul]
  simpa using create_star_anticomm x x

theorem twisted_square {R : Region} {x : Address} (hx : x ∉ R.1) :
    twisted R x * twisted R x = 0 := by
  have hs : Separate R ({x}, ∅) := by simp [Separate, hx]
  have hc := commute_external hs (regionParity_local R).inv.1 (regionParity_local R).inv.2
    (create_mem (x := x) (by simp))
  rw [twisted, mul_assoc, ← mul_assoc (create x), hc.symm.eq, mul_assoc ((regionParity R)⁻¹).val,
    create_sq_zero, mul_zero, mul_zero]

/-- The two-dimensional commuting factor left by the twist. -/
def fermionFactor {R : Region} {x : Address} (hx : x ∉ R.1) :
    MatrixFactor (localAlg R) Bool where
  E := carUnit (twisted R x)
  mul := carUnit_mul (twisted_square hx) (twisted_anticomm hx)
  adj := star_carUnit _
  total := by
    rw [Fintype.sum_bool]
    exact twisted_anticomm hx
  comm := fun i j _ hy ↦ (carUnit_commute (twisted_commute hx hy).symm
    (commute_star_comm.mp (twisted_commute hx (star_mem hy)).symm) i j).symm

/-- The ordinary matrix factor at a fresh qudit. -/
def bosonFactor {R : Region} {x : Address} (hx : x ∉ R.2) :
    MatrixFactor (localAlg R) (Fin (level x + 1)) where
  E := spin x
  mul := Boson.matrixUnit_mul level Fock x
  adj := star_spin x
  total := Boson.matrixUnit_sum level Fock x
  comm := fun i j _ hy ↦ (spin_crosses hx i j hy).1

theorem fixed_commute {u : U} {X : Op} (h : conjugate u X = X) :
    Commute u.val X := by
  have he := congrArg (fun Y ↦ Y * u.val) h
  change u.val * X * star u.val * u.val = X * u.val at he
  rw [mul_assoc _ (star u.val), u.property.1, mul_one] at he
  exact he

theorem remove_spin {R : Region} {x : Address} (hx : x ∉ R.2) {u : U}
    (hu : LocalEven (R ⊔ (∅, {x})) u)
    (hf : ∀ X ∈ localAlg (∅, {x}), conjugate u X = X) : LocalEven R u := by
  let m := bosonFactor (R := R) hx
  refine ⟨MatrixFactor.HasEntries.eliminate (m := m) ?_ 0 (fun i j ↦
    fixed_commute (hf _ (spin_mem (x := x) (by simp) _ _))), hu.2⟩
  refine MatrixFactor.adjoin ?_ hu.1
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, a, b, rfl⟩)
  · exact m.of_mem (create_mem (by simpa using hy))
  · rcases Finset.mem_union.mp hy with h | h
    · exact m.of_mem (spin_mem h _ _)
    · have hxy : y = x := Finset.mem_singleton.mp h
      subst y
      exact m.matrix a b

theorem remove_mode {R : Region} {x : Address} (hx : x ∉ R.1) {u : U}
    (hu : LocalEven (R ⊔ ({x}, ∅)) u)
    (hf : ∀ X ∈ localAlg ({x}, ∅), conjugate u X = X) : LocalEven R u := by
  let m := fermionFactor (R := R) hx
  have hp : Commute (regionParity R) u := by
    have ht := hu.commutes_parity
    rw [regionParity_sup (R := R) (S := ({x}, ∅)) (by simp [Prod.disjoint_iff, hx])] at ht
    have hs : Commute u (regionParity ({x}, ∅)) :=
      Subtype.ext (fixed_commute (hf _ (regionParity_local _).1)).eq
    have he := ht.mul_left hs.symm.inv_left
    rw [mul_inv_cancel_right] at he
    exact he
  have hc : Commute u.val (twisted R x) :=
    (show Commute u.val ((regionParity R)⁻¹).val from congrArg Subtype.val hp.symm.inv_right.eq).mul_right
      (fixed_commute (hf _ (create_mem (by simp))))
  have hc' : Commute u.val (star (twisted R x)) :=
    commute_star_comm.mp (show Commute (star u.val) (twisted R x) from by
      change Commute (u⁻¹).val (twisted R x)
      show (u⁻¹).val * twisted R x = twisted R x * (u⁻¹).val
      calc
        _ = (u⁻¹).val * (twisted R x * u.val) * star u.val := by
          rw [mul_assoc, mul_assoc (twisted R x), u.property.2, mul_one]
        _ = _ := by rw [← hc.eq, ← mul_assoc, show (u⁻¹).val * u.val = 1 from u.property.1, one_mul]; rfl)
  refine ⟨MatrixFactor.HasEntries.eliminate (m := m) ?_ false (carUnit_commute hc hc'), hu.2⟩
  refine MatrixFactor.adjoin ?_ hu.1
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

/-- Eliminate every unused qudit and mode, one address at a time. -/
theorem Supported.localEven {R : Region} {u : U} (hu : Supported R u) : LocalEven R u := by
  obtain ⟨⟨T, ht⟩, hf⟩ := hu
  have removeF : ∀ s : Finset Address, Disjoint R.1 s → LocalEven (R ⊔ (s, ∅)) u →
      LocalEven R u := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ h; simpa only [show ((∅, ∅) : Region) = ⊥ from rfl, sup_bot_eq] using h
    | @insert x s hx ih =>
      intro hd h
      have hR : x ∉ R.1 := Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)
      have he : R ⊔ (insert x s, ∅) = R ⊔ (s, ∅) ⊔ ({x}, ∅) := by
        ext <;> simp [or_comm]
      rw [he] at h
      apply ih (hd.mono_right (Finset.subset_insert _ _))
      exact remove_mode (by simp [hx,hR]) h (hf _ (by simp [Separate,hR]))
  let s := T.1 \ R.1
  have removeQ : ∀ t : Finset Address, Disjoint R.2 t → LocalEven (R ⊔ (s, t)) u →
      LocalEven (R ⊔ (s, ∅)) u := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ h ↦ h
    | @insert x t hx ih =>
      intro hd h
      have hR : x ∉ R.2 := Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)
      have he : R ⊔ (s, insert x t) = R ⊔ (s, t) ⊔ (∅, {x}) := by
        ext <;> simp [or_comm]
      rw [he] at h
      apply ih (hd.mono_right (Finset.subset_insert _ _))
      exact remove_spin (by simp [hx,hR]) h (hf _ (by simp [Separate,hR]))
  apply removeF s (Finset.disjoint_right.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)
  apply removeQ (T.2 \ R.2) (Finset.disjoint_right.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2)
  apply ht.mono
  constructor
  · intro x hx
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h ↦ Finset.mem_sdiff.mpr ⟨hx, h⟩)
  · intro x hx
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h ↦ Finset.mem_sdiff.mpr ⟨hx, h⟩)

theorem supported_iff {R : Region} {u : U} : Supported R u ↔ LocalEven R u :=
  ⟨Supported.localEven, LocalEven.supported⟩

end Onsiteability
