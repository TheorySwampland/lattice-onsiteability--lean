import Onsiteability.CutTensor

/-!
# The two internal factors are mutual graded commutants

The test includes all odd observables. In particular it is not an ordinary
centralizer test on the even part. We first prove closure for arbitrary
sets of generators and then apply the strict dimension comparison.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R : Region} {X Y : Op}

def Test (D : Algebra) (X : Op) : Prop :=
  ∀ Y ∈ D, (IsEven Y → Commute Y X) ∧ (IsOdd Y → Y * X = grade X * Y)

theorem Test.graded (ht : Test D X) : Test D (grade X) := by
  intro Y hy
  constructor
  · intro he
    have h := congrArg grade ((ht Y hy).1 he).eq
    rw [map_mul,map_mul,show grade Y = Y from he] at h
    exact h
  · intro ho
    have h := congrArg grade ((ht Y hy).2 ho)
    rw [map_mul,map_mul,show grade Y = -Y from ho,neg_mul,mul_neg,neg_inj] at h
    exact h

theorem Test.adjoint (ht : Test D X) (hx : X ∈ localAlg R) : Test D (star X) := by
  intro Y hy
  have hY : star Y ∈ D := star_mem hy
  constructor
  · intro he
    have e : IsEven (star Y) := (map_star grade Y).trans (congrArg star he)
    have h := congrArg star ((ht _ hY).1 e).eq
    rw [star_mul,star_mul,star_star] at h
    exact h.symm
  · intro ho
    have o : IsOdd (star Y) := by rw [IsOdd,map_star,show grade Y = -Y from ho,star_neg]
    have h := congrArg star ((ht.graded _ hY).2 o)
    rw [twice hx,star_mul,star_mul,star_star,← map_star grade X] at h
    exact h.symm

theorem graded_adjoin {S : Set Op} (hg : ∀ X ∈ S, grade X ∈ StarAlgebra.adjoin ℂ S) :
    Graded (StarAlgebra.adjoin ℂ S) := by
  intro X hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | star x _ hx => rw [map_star]; exact star_mem hx
  | algebraMap z =>
    rw [show grade (algebraMap ℂ Op z) = _ from grade.toAlgEquiv.commutes z]
    exact (StarAlgebra.adjoin ℂ S).algebraMap_mem _

theorem supercommute_adjoin {S : Set Op} (hr : ∀ X ∈ S, X ∈ localAlg R)
    (ht : ∀ X ∈ S, Test D X) : Supercommute (StarAlgebra.adjoin ℂ S) D := by
  intro Y hy X hx
  constructor
  · intro he
    suffices Crosses (StarAlgEquiv.refl ℂ Op) Y X from this.1
    apply crosses_adjoin _ _ _ hx
    intro Z hz
    exact Crosses.of_commute _ ((ht Z hz Y hy).1 he)
      (((ht Z hz).adjoint (hr Z hz) Y hy).1 he)
  · intro ho
    suffices Crosses grade Y X from this.1
    apply crosses_adjoin _ _ _ hx
    intro Z hz
    exact ⟨(ht Z hz Y hy).2 ho,((ht Z hz).adjoint (hr Z hz) Y hy).2 ho⟩

def relative (R : Region) (D : Algebra) : Algebra :=
  StarAlgebra.adjoin ℂ {X | X ∈ localAlg R ∧ Test D X}

theorem relative_le (R : Region) (D : Algebra) : relative R D ≤ localAlg R :=
  StarAlgebra.adjoin_le (fun _ hx ↦ hx.1)

theorem relative_graded (R : Region) (D : Algebra) : Graded (relative R D) :=
  graded_adjoin (fun X hx ↦ StarAlgebra.subset_adjoin ℂ _
    ⟨graded_local R X hx.1,hx.2.graded⟩)

theorem relative_supercommute (R : Region) (D : Algebra) : Supercommute (relative R D) D :=
  supercommute_adjoin (R := R) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)

theorem mem_relative : X ∈ relative R D ↔ X ∈ localAlg R ∧ Test D X :=
  ⟨fun hx ↦ ⟨relative_le R D hx,fun Y hy ↦ relative_supercommute R D Y hy X hx⟩,
    fun hx ↦ StarAlgebra.subset_adjoin ℂ _ hx⟩

theorem relative_eq (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) : relative R D = C := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have cr : C ≤ relative R D := fun X hx ↦
    mem_relative.mpr ⟨c hx,fun Y hy ↦ hs Y hy X hx⟩
  exact (maximal_left h hc hd hs cr (relative_le R D)
    (relative_graded R D) (relative_supercommute R D)).symm

theorem mutual_relative (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) : relative R D = C ∧ relative R C = D :=
  ⟨relative_eq h hc hd hs,relative_eq ((sup_comm D C).trans h) hd hc
    (hs.symm (le_sup_right.trans h.le) hd)⟩

end Onsiteability.Cut
