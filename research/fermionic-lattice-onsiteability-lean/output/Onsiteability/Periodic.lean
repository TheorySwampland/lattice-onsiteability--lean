import Onsiteability.Circuit
import Onsiteability.Parity
import Onsiteability.Extension

/-!
# A single periodic local rule and its exact unitary lifts

Atlas 96, "Exact lattice action". A gate is a finite star polynomial in creation
operators and boson matrix units, with arbitrary complex coefficients. On a finite
factor these generate the whole matrix algebra. Replacing each address by its
periodic representative changes no coefficient and introduces no boundary sign.
The plane test uses equality on finite regions eventually, with no error term.
-/

noncomputable section
namespace Onsiteability

/-- A local gate formula before choosing a translate or a torus. -/
inductive Formula where
  /-- A complex multiple of the identity. -/
  | scalar (z : ℂ)
  /-- A creator with an offset and a mode number. -/
  | creator (x : Site) (i : ℕ)
  /-- A boson matrix unit in a factor of size `d + 1`. -/
  | matrix (x : Site) (d : ℕ) (i j : Fin (d + 1))
  /-- Sum of two operator expressions. -/
  | plus (a b : Formula)
  /-- Ordered product. -/
  | times (a b : Formula)
  /-- Hermitian adjoint. -/
  | adjoint (a : Formula)

/-- Every generator must be an actual factor in the declared support. -/
def Formula.Fits (c : Cell) (S : Finset Site) : Formula → Prop
  | .scalar _ => True
  | .creator x i => x ∈ S ∧ i < (c.device x).modes
  | .matrix x d _ _ => x ∈ S ∧ d = (c.device x).levels
  | .plus a b | .times a b => Fits c S a ∧ Fits c S b
  | .adjoint a => Fits c S a

/-- Substitution in the full graded algebra, retaining the input order. -/
def Formula.eval (f : Site → Site) : Formula → Op
  | .scalar z => algebraMap ℂ Op z
  | .creator x i => create (f x, 0, i)
  | .matrix x d a b => spin (f x, 0, d) a b
  | .plus a b => eval f a + eval f b
  | .times a b => eval f a * eval f b
  | .adjoint a => star (eval f a)

/-- Gate offsets are relative to one cell origin and may leave the unit cell. -/
structure Pattern (c : Cell) where
  /-- Geometric support in plane coordinates. -/
  support : Finset Site
  /-- Ordered formula for this gate. -/
  formula : Formula
  /-- All addresses occur in the support and have the right size. -/
  fits : formula.Fits c support

/-- A list of layers of templates, with one copy per cell. -/
abbrev Rule (c : Cell) : Type := List (List (Pattern c))

/-- A compatible size is positive, sufficiently large and divisible by the period. -/
def Compatible (q N L : ℕ) : Prop := 0 < L ∧ N ≤ L ∧ q ∣ L

/-- One product of copies of all layer templates on a finite torus. -/
def instantiate {c : Cell} (L : ℕ) (r : Rule c) : List (List (Finset Site × Op)) :=
  r.map (fun l ↦ (torus (L / c.q)).toList.flatMap (fun z ↦
    l.map (fun p ↦
      let f := fun x ↦ wrap L (x + shift c.q z)
      (p.support.image f, p.formula.eval f))))

/-- Forget the unitarity proof without discarding any phase. -/
def raw (C : Circuit) : List (List (Finset Site × Op)) :=
  C.map (List.map (fun g ↦ (g.support, g.op.val)))

/-- Literal periodic input family. Only sufficiently large compatible entries are used. -/
structure Family (G : Type) where
  /-- One square unit cell. -/
  cell : Cell
  /-- Fixed rules, also fixing a lift of every scalar. -/
  rule : G → Rule cell
  /-- Concrete circuits, constrained on the compatible tail by `Admissible`. -/
  volume : ℕ → G → Circuit

variable {G B : Type} [Group G] [Group B]

/-- The exact finite-volume unitaries before stabilization. -/
def Family.op (F : Family G) (L : ℕ) (g : G) : U := value (F.volume L g)

/-- All finite-torus hypotheses of Atlas 96. -/
def Admissible (e : Extension G B) (F : Family G) : Prop :=
  ∃ N r : ℕ, ∀ L, Compatible F.cell.q N L →
    (∀ g, raw (F.volume L g) = instantiate L (F.rule g) ∧
      ValidCircuit F.cell.net (torus L : Set Site) L r (F.volume L g)) ∧
    (∀ g h, F.op L g * F.op L h = F.op L (g*h)) ∧
    F.op L 1 = 1 ∧ F.op L (parity e) = regionParity ((torus L).sup F.cell.net)

/-- The graph of the induced plane action on a fixed local operator. Centered
representatives make comparison literal on all sufficiently large tori. -/
def PlaneValue (F : Family G) (g : G) (X Y : Op) : Prop :=
  ∃ N : ℕ, ∀ L, Compatible F.cell.q N L → conjugate (F.op L g) X = Y

/-- The continuous full-algebra formulation of the induced action. -/
def Induces (e : Extension G B) (F : Family G)
    (α : G →* (quasiLocal F.cell.net ≃⋆ₐ[ℂ] quasiLocal F.cell.net)) : Prop :=
  (∀ g X (h : LocalIn F.cell.net Set.univ X),
    PlaneValue F g X (α g ⟨X, h.quasi⟩).val) ∧
  (∀ X, (α (parity e) X).val = grade X.val)

theorem Formula.eval_congr {c : Cell} {S : Finset Site} {a : Formula}
    (ha : a.Fits c S) {f g : Site → Site} (h : ∀ x ∈ S, f x = g x) :
    a.eval f = a.eval g := by
  induction a with
  | scalar => rfl
  | creator x i => simp only [eval, h x ha.1]
  | matrix x d i j => exact congrArg (fun y : Site ↦ spin (y, 0, d) i j) (h x ha.1)
  | plus a b ia ib => rw [eval, eval, ia ha.1, ib ha.2]
  | times a b ia ib => rw [eval, eval, ia ha.1, ib ha.2]
  | adjoint a ia => rw [eval, eval, ia ha]

theorem Pattern.no_wrap {c : Cell} (p : Pattern c) {L : ℕ} {z : Site}
    (h : ∀ x ∈ p.support, x + shift c.q z ∈ torus L) :
    p.formula.eval (fun x ↦ wrap L (x + shift c.q z)) =
      p.formula.eval (fun x ↦ x + shift c.q z) :=
  Formula.eval_congr p.fits (fun x hx ↦ wrap_of_mem (h x hx))

theorem compatible_large {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ L, Compatible q N L := by
  refine ⟨q * (N+1), Nat.mul_pos hq (Nat.succ_pos N), ?_, dvd_mul_right _ _⟩
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq)

omit [Group G] in
theorem PlaneValue.unique {F : Family G} {g : G} {X Y Z : Op}
    (hy : PlaneValue F g X Y) (hz : PlaneValue F g X Z) : Y = Z := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hz
  obtain ⟨L, hp, hs, hq⟩ := compatible_large F.cell.positive (max m n)
  exact (hm L ⟨hp, (le_max_left _ _).trans hs, hq⟩).symm.trans
    (hn L ⟨hp, (le_max_right _ _).trans hs, hq⟩)

end Onsiteability
