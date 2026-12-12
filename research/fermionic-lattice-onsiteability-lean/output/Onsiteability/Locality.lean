import Onsiteability.Parity

/-!
# Graded locality for mixed sites

The proof extends the graded centralizer argument of PaperLib's CARAlgebra
to the mixed net. Only the gate is required to be even. In particular the
disjoint observable may be odd.
-/

noncomputable section
namespace Onsiteability

section Twisted

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  (θ : R ≃⋆ₐ[ℂ] R) (p : R)

/-- Twisted commutation across a homogeneous generator, including the adjoint. -/
def Crosses (x : R) : Prop :=
  p * x = θ x * p ∧ p * star x = θ (star x) * p

theorem crosses_adjoin {S : Set R} (h : ∀ x ∈ S, Crosses θ p x)
    {x : R} (hx : x ∈ StarAlgebra.adjoin ℂ S) : Crosses θ p x := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap z =>
    have hs (w : ℂ) : θ (algebraMap ℂ R w) = algebraMap ℂ R w := θ.toAlgEquiv.commutes w
    rw [Crosses, ← algebraMap_star_comm, hs, hs]
    exact ⟨(Algebra.commutes z p).symm, (Algebra.commutes (star z) p).symm⟩
  | add x y _ _ hx hy =>
    exact ⟨by rw [mul_add, hx.1, hy.1, map_add, add_mul],
      by rw [star_add, mul_add, hx.2, hy.2, map_add, add_mul]⟩
  | mul x y _ _ hx hy =>
    exact ⟨by rw [← mul_assoc, hx.1, mul_assoc, hy.1, ← mul_assoc, map_mul],
      by rw [star_mul, ← mul_assoc, hy.2, mul_assoc, hx.2, ← mul_assoc, map_mul]⟩
  | star x _ hx =>
    exact ⟨hx.2, by rw [star_star]; exact hx.1⟩

omit [StarModule ℂ R] in
theorem Crosses.of_commute {x : R} (h : Commute p x) (hs : Commute p (star x)) :
    Crosses (StarAlgEquiv.refl ℂ R) p x := ⟨h.eq, hs.eq⟩

omit [StarModule ℂ R] in
theorem Crosses.reverse {θ : R ≃⋆ₐ[ℂ] R} {p x : R} (h : Crosses θ p x)
    (hx : θ x = x) : Crosses (StarAlgEquiv.refl ℂ R) x p := by
  have h1 : Commute p x := by rw [Commute, SemiconjBy, h.1, hx]
  have h2 : Commute p (star x) := by rw [Commute, SemiconjBy, h.2, map_star, hx]
  exact Crosses.of_commute _ h1.symm (commute_star_comm.mp h2.symm)

end Twisted

/-- The two independent lists of factors are disjoint. -/
def Separate (R S : Region) : Prop := Disjoint R.1 S.1 ∧ Disjoint R.2 S.2

theorem create_crosses {R : Region} {x : Address} (hx : x ∉ R.1)
    {X : Op} (hX : X ∈ localAlg R) : Crosses grade (create x) X := by
  refine crosses_adjoin _ _ ?_ hX
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, _, a, b, rfl⟩)
  · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
    have h1 := create_anticomm x y
    have h2 := create_star_anticomm x y
    rw [ite_eq_right hxy] at h2
    rw [Crosses, map_star grade (create y), grade_create, star_neg, neg_mul, neg_mul]
    exact ⟨eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2⟩
  · rw [Crosses, star_spin, grade_spin, grade_spin]
    exact ⟨(spin_create _ _ _ _).symm.eq, (spin_create _ _ _ _).symm.eq⟩

theorem spin_crosses {R : Region} {x : Address} (hx : x ∉ R.2) (a b : Fin (level x + 1))
    {X : Op} (hX : X ∈ localAlg R) :
    Crosses (StarAlgEquiv.refl ℂ Op) (spin x a b) X := by
  refine crosses_adjoin _ _ ?_ hX
  rintro _ (⟨y, _, rfl⟩ | ⟨y, hy, c, d, rfl⟩)
  · apply Crosses.of_commute _ (spin_create x a b y)
    rw [← commute_star_comm, star_spin]
    exact spin_create x b a y
  · have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
    apply Crosses.of_commute _ (Boson.matrixUnit_commute level Fock hxy a b c d)
    rw [Boson.star_matrixUnit]
    exact Boson.matrixUnit_commute level Fock hxy a b d c

/-- A mixed even operator commutes with every disjoint operator, regardless of degree. -/
theorem commute_external {R S : Region} (h : Separate R S) {X Y : Op}
    (hX : X ∈ localAlg R) (he : IsEven X) (hY : Y ∈ localAlg S) : Commute X Y := by
  suffices Crosses (StarAlgEquiv.refl ℂ Op) X Y from this.1
  refine crosses_adjoin _ _ ?_ hY
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, a, b, rfl⟩)
  · exact (create_crosses (Finset.disjoint_right.mp h.1 hy) hX).reverse he
  · exact (spin_crosses (Finset.disjoint_right.mp h.2 hy) a b hX).reverse rfl

/-- Conjugation by an even gate is exactly trivial outside its support. -/
theorem LocalEven.fixes {R S : Region} {u : U} (hu : LocalEven R u) (h : Separate R S)
    {X : Op} (hX : X ∈ localAlg S) : conjugate u X = X := by
  rw [conjugate_apply, (commute_external h hu.1 hu.2 hX).eq, mul_assoc,
    u.property.2, mul_one]

theorem LocalEven.commute {R S : Region} {u v : U} (hu : LocalEven R u) (hv : LocalEven S v)
    (h : Separate R S) : Commute u v :=
  Subtype.ext (commute_external h hu.1 hu.2 hv.1).eq

end Onsiteability
