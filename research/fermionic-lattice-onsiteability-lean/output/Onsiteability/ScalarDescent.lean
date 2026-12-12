import Onsiteability.Descent
import Onsiteability.Density

/-!
# A fixed scalar density with vanishing strong class

The two spatial lifts and the constant three-cochain must refer to one and
the same density. We do not identify this choice with an arbitrary compatible
disk witness. Formulas are evaluated on input labels. Multiplication by
a diagonal scalar applied *after* a permutation uses the translated label.
-/

noncomputable section
namespace Onsiteability.Density

open Finset
variable {L A G : Type} [AddCommGroup A] [Group G] [MulAction G L]

def ex : Point := (1,0)
def ey : Point := (0,1)

/-- First two lifts of the density. The two leftovers must be constant
functions of the labels. -/
def Lifts (d : G → Rule L A) (a b : G → G → Rule L A) (c : G → G → G → Rule L A) : Prop :=
  (∀ g h, d₁ pull d g h = div (move ex) (move ey) (a g h) (b g h)) ∧
    ∀ g h k, ∃ r s : A,
      d₂ pull a g h k + (move (L := L) (A := A) ey - 1) (c g h k) = const L r ∧
      d₂ pull b g h k - (move (L := L) (A := A) ex - 1) (c g h k) = const L s

/-- Vanishing for the specified strong representative. The primitive for
the four-coboundary is required to be independent of the configuration. -/
def StrongZero (c : G → G → G → Rule L A) : Prop :=
  ∃ t : G → G → G → A, ∀ g h k l, d₃ pull c g h k l =
    d₃ pull (fun i j w ↦ const L (t i j w)) g h k l

/-- The block size used below is the group order. -/
theorem local_descent [Fintype G]
    (q : L → G) (hq : ∀ g a, q (g • a) = g * q a)
    {d : G → Rule L A} {a b : G → G → Rule L A} {c : G → G → G → Rule L A}
    (hd : Lifts d a b c) (hz : StrongZero c) :
    let N := Fintype.card G
    ∃ (f : Rule L A) (u v : G → Rule L A), ∀ g,
      square (move ex) (move ey) N (d g) = d₀ pull f g +
        div (move ex ^ N) (move ey ^ N) (u g) (v g) := by
  obtain ⟨t,ht⟩ := hz
  let c' := fun i j w ↦ c i j w - const L (t i j w)
  refine descend pull (move ex) (move ey) mul_pull
    (exact₁ q hq) (exact₂ q hq) (exact₃ q hq)
    (fun g ↦ pull_comm g ex) (fun g ↦ pull_comm g ey) (move_comm ex ey)
    d a b c' hd.1 ?_ ?_ ?_
  · intro g h k
    obtain ⟨r,_,hr,_⟩ := hd.2 g h k
    unfold c'
    rw [map_sub (move (L := L) (A := A) ey - 1), end_sub _ _ (const L _), move_const, end_id,
      sub_self, sub_zero, hr]
    exact ⟨rfl,rfl,fun _ ↦ rfl⟩
  · intro g h k
    obtain ⟨_,s,_,hs⟩ := hd.2 g h k
    unfold c'
    rw [map_sub (move (L := L) (A := A) ex - 1), end_sub _ _ (const L _), move_const, end_id,
      sub_self, sub_zero, hs]
    exact ⟨rfl,rfl,fun _ ↦ rfl⟩
  · intro g h k l
    unfold c'
    rw [d₃_sub, ht, sub_self]

section Tile
variable {M : Type} [AddCommGroup M]

theorem tile_sweep (X : End M) (N n : ℕ) :
    sweep (X^N) n * sweep X N = sweep X (N*n) := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have ht : sweep (X^N) (n+1) = sweep (X^N) n + (X^N)^n := sum_range_succ _ _
    rw [ht, add_mul, ih, ← pow_mul, Nat.mul_succ]
    unfold sweep
    rw [sum_range_add, mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ (pow_add X _ i).symm)

theorem tile_square {X Y : End M} (h : Commute X Y) (N n : ℕ) :
    square (X^N) (Y^N) n * square X Y N = square X Y (N*n) := by
  have he := sweep_comm (sweep_comm (h.pow_right N) n).symm N
  unfold square
  rw [mul_assoc, ← mul_assoc (sweep (Y^N) n), he.eq, mul_assoc (sweep X N),
    ← mul_assoc, tile_sweep, tile_sweep]

end Tile

/-- A label field periodic in both directions at the stated size. -/
def Periodic (n : ℕ) (x : Config L) : Prop :=
  translate (n • ex) x = x ∧ translate (n • ey) x = x

theorem move_pow (p : Point) (n : ℕ) :
    (move p : End (Rule L A)) ^ n = move (n • p) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    apply end_ext
    intro f
    apply rule_ext
    intro x
    rw [end_id, evaluate_move, show translate 0 x = x by funext i; simp [translate]]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, add_move]

/-- A square sum of a spatial divergence on the block torus vanishes exactly. -/
theorem telescope (N n : ℕ) {x : Config L} (hx : Periodic (N*n) x) (a b : Rule L A) :
    let X : End (Rule L A) := move ex ^ N
    let Y : End (Rule L A) := move ey ^ N
    evaluate x (square X Y n (div X Y a b)) = 0 := by
  dsimp only
  rw [block_div (((move_comm ex ey).pow_left N).pow_right N), div,
    ← pow_mul, ← pow_mul, move_pow ex (N*n), move_pow ey (N*n)]
  simp only [end_sub, end_id, map_add, map_sub, evaluate_move, hx.1, hx.2, sub_self, add_zero]

/-- Total phase density in an n by n square. -/
def total (n : ℕ) (x : Config L) (f : Rule L A) : A :=
  evaluate x (square (move ex) (move ey) n f)

/-- Use one translate of the primitive per blocked site. -/
def blocked (N n : ℕ) (x : Config L) (f : Rule L A) : A :=
  evaluate x (square (move ex ^ N) (move ey ^ N) n f)

/-- A single local primitive works at *every* compatible size. All group
elements use the same primitive and the same choice of spatial blocking. -/
theorem periodic_primitive [Fintype G]
    (q : L → G) (hq : ∀ g a, q (g • a) = g * q a)
    {d : G → Rule L A} {a b : G → G → Rule L A} {c : G → G → G → Rule L A}
    (hd : Lifts d a b c) (hz : StrongZero c) :
    let N := Fintype.card G
    ∃ f : Rule L A, ∀ n x, Periodic (N*n) x → ∀ g,
      total (N*n) x (d g) = blocked N n (g • x) f - blocked N n x f := by
  let N := Fintype.card G
  obtain ⟨f,u,v,hf⟩ := local_descent q hq hd hz
  refine ⟨f,fun n x hx g ↦ ?_⟩
  have hcomm := square_comm ((pull_comm (L := L) (A := A) g ex).pow_right N)
    ((pull_comm g ey).pow_right N) n
  rw [total, ← tile_square (move_comm ex ey), end_mul, hf, map_add, map_add,
    telescope N n hx, add_zero, d₀, map_sub, map_sub, commute_at hcomm.symm, evaluate_pull]
  rfl

end Onsiteability.Density
