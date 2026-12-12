import Onsiteability.Cochain
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Union

/-!
# Finite-coordinate phase densities and explicit low-degree primitives

A distinguished free label at the origin contracts the group cochain in
degrees one, two and three. The union of its supports over the finite group
is still finite. We do not need a translation-invariant contraction.
-/

noncomputable section
namespace Onsiteability.Density

abbrev Point := ℤ × ℤ
abbrev Config (L : Type) := Point → L

variable {L A G : Type} [AddCommGroup A] [Group G] [MulAction G L]

/-- A local rule has no dependence on labels outside a finite set. -/
def Local (f : Config L → A) : Prop :=
  ∃ S : Finset Point, ∀ x y : Config L, (∀ i ∈ S, x i = y i) → f x = f y

/-- Additive group of genuinely finite-coordinate functions. -/
def functions (L A : Type) [AddCommGroup A] : AddSubgroup (Config L → A) where
  carrier := {f | Local f}
  zero_mem' := ⟨∅, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,fun x y h ↦ ?_⟩
    exact congrArg₂ (· + ·) (hs x y fun i hi ↦ h i (Finset.mem_union_left _ hi))
      (ht x y fun i hi ↦ h i (Finset.mem_union_right _ hi))
  neg_mem' := by
    rintro f ⟨s,hs⟩
    exact ⟨s, fun x y h ↦ congrArg Neg.neg (hs x y h)⟩

abbrev Rule (L A : Type) [AddCommGroup A] := ↥(functions L A)

def evaluate (x : Config L) : Rule L A →+ A where
  toFun f := f.val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rule_ext {f h : Rule L A} (he : ∀ x, evaluate x f = evaluate x h) : f = h :=
  Subtype.ext (funext he)

/-- A scalar independent of every local label. -/
def const (L : Type) : A →+ Rule L A where
  toFun a := ⟨fun _ ↦ a, ∅, fun _ _ _ ↦ rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evaluate_const (x : Config L) (a : A) : evaluate x (const L a) = a := rfl

def translate (p : Point) (x : Config L) : Config L := fun i ↦ x (p + i)

/-- Translation of the input configuration. -/
def move (p : Point) : End (Rule L A) where
  toFun f := ⟨fun x ↦ f.val (translate p x), by
    obtain ⟨S,hS⟩ := f.property
    exact ⟨S.image (p + ·), fun x y h ↦ hS _ _ (fun i hi ↦ h _ (Finset.mem_image_of_mem _ hi))⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pull back a function by left multiplication of all its labels. -/
def pull (g : G) : End (Rule L A) where
  toFun f := ⟨fun x ↦ f.val (g • x), by
    obtain ⟨S,hS⟩ := f.property
    exact ⟨S, fun x y h ↦ hS _ _ (fun i hi ↦ congrArg (g • ·) (h i hi))⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evaluate_move (p : Point) (x : Config L) (f : Rule L A) :
    evaluate x (move p f) = evaluate (translate p x) f := rfl

@[simp] theorem evaluate_pull (g : G) (x : Config L) (f : Rule L A) :
    evaluate x (pull g f) = evaluate (g • x) f := rfl

@[simp] theorem move_const (p : Point) (a : A) :
    move p (const L a) = const L a := rfl

@[simp] theorem pull_const (g : G) (a : A) :
    pull g (const L a) = const L a := rfl

theorem end_ext {M : Type} [AddCommGroup M] {X Y : End M} (h : ∀ a, X a = Y a) :
    X = Y := DFunLike.ext _ _ h

theorem mul_pull (g h : G) : pull (L := L) (A := A) (g*h) = pull h * pull g := by
  apply end_ext
  intro f
  apply rule_ext
  intro x
  rw [end_mul, evaluate_pull, evaluate_pull, evaluate_pull, mul_smul]

theorem pull_comm (g : G) (p : Point) : Commute (pull (L := L) (A := A) g) (move p) := rfl

theorem add_move (p q : Point) :
    move (L := L) (A := A) (p+q) = move p * move q := by
  apply end_ext
  intro f
  apply rule_ext
  intro x
  have ht : translate (p+q) x = translate q (translate p x) := by
    funext i
    simp [translate, add_assoc]
  rw [end_mul, evaluate_move, evaluate_move, evaluate_move, ht]

theorem move_comm (p q : Point) : Commute (move (L := L) (A := A) p) (move q) := by
  rw [Commute, SemiconjBy, ← add_move, ← add_move, add_comm]

variable (q : L → G) (hq : ∀ g a, q (g • a) = g * q a)

/-- The quotient coordinate of the label at one fixed site. -/
def base (x : Config L) : G := q (x 0)

def normalize (x : Config L) : Config L := (base q x)⁻¹ • x

include hq in
theorem base_mul (g : G) (x : Config L) : base q (g • x) = g * base q x := hq g _

include hq in
theorem normalize_mul (g : G) (x : Config L) : normalize q (g • x) = normalize q x := by
  simp [normalize, base_mul q hq, mul_inv_rev, mul_smul]

@[simp] theorem base_normalize (x : Config L) : base q x • normalize q x = x :=
  smul_inv_smul _ _

variable [Fintype G]

/-- Only the finite union of the input supports and the origin are read. -/
def select (d : G → Rule L A) : Rule L A :=
  ⟨fun x ↦ evaluate (normalize q x) (d (base q x)), by
    choose S hS using fun g ↦ (show Local (d g).val from (d g).property)
    refine ⟨insert 0 (Finset.univ.biUnion S), fun x y h ↦ ?_⟩
    have he : base q x = base q y := congrArg q (h _ (Finset.mem_insert_self ..))
    dsimp only [normalize]
    rw [he]
    apply hS (base q y) ((base q y)⁻¹ • x) ((base q y)⁻¹ • y)
    intro i hi
    exact congrArg ((base q y)⁻¹ • ·) (h i (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hi⟩)))⟩

@[simp] theorem evaluate_select (x : Config L) (d : G → Rule L A) :
    evaluate x (select q d) = evaluate (normalize q x) (d (base q x)) := rfl

include hq

theorem exact₁ (d : G → Rule L A) (hd : ∀ g h, d₁ pull d g h = 0) :
    ∃ f, ∀ g, d₀ pull f g = d g := by
  refine ⟨select q d, fun g ↦ rule_ext fun x ↦ ?_⟩
  have h := congrArg (evaluate (normalize q x)) (hd g (base q x))
  simp only [d₁, map_add, map_sub, map_zero, evaluate_pull, base_normalize] at h
  simp only [d₀, map_sub, evaluate_pull, evaluate_select, base_mul q hq, normalize_mul q hq]
  rw [eq_neg_of_add_eq_zero_right h]
  abel

theorem exact₂ (a : G → G → Rule L A) (ha : ∀ g h k, d₂ pull a g h k = 0) :
    ∃ u, ∀ g h, d₁ pull u g h = a g h := by
  refine ⟨fun g ↦ select q (a g), fun g h ↦ rule_ext fun x ↦ ?_⟩
  have e := congrArg (evaluate (normalize q x)) (ha g h (base q x))
  simp only [d₂, map_add, map_sub, map_zero, evaluate_pull, base_normalize] at e
  simp only [d₁, map_sub, map_add, evaluate_pull, evaluate_select,
    base_mul q hq, normalize_mul q hq]
  exact sub_eq_zero.mp e

theorem exact₃ (b : G → G → G → Rule L A) (hb : ∀ g h k l, d₃ pull b g h k l = 0) :
    ∃ a, ∀ g h k, d₂ pull a g h k = b g h k := by
  refine ⟨fun g h ↦ -select q (b g h), fun g h k ↦ rule_ext fun x ↦ ?_⟩
  have e := congrArg (evaluate (normalize q x)) (hb g h k (base q x))
  simp only [d₃, map_add, map_sub, map_zero, evaluate_pull, base_normalize] at e
  simp only [d₂, map_sub, map_add, map_neg, evaluate_pull, evaluate_select,
    base_mul q hq, normalize_mul q hq]
  rw [eq_neg_of_add_eq_zero_right e]
  abel

end Onsiteability.Density
