import Onsiteability.EdgeTest

/-! # One physical panel for the full, truncated and oriented edge programs -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}

def gradeWidth (n a d : ℕ) := 0+2*n*reach a d

def Wired (p : PhysicalPanel P K net a f) :=
  (∀ i, p.center i = shift (2*n) (cellCenter d i)) ∧
  Nonempty (LabelArray net aux (torus (2*n*(d*N))) P)

def fill (v : 0 < 2*n*(d*N)) (u t : B → Bits B) (g : B)
    (x : torus (2*n*(d*N)) → B) : Edges (Square N) :=
  edgeValues d (g⁻¹ • torusField v (2*n) x) (u g) (t g)

def partialFill (v : 0 < 2*n*(d*N)) (l : ℕ) (u t : B → Bits B) (g : B)
    (x : torus (2*n*(d*N)) → B) :=
  diskEdges N l d (g⁻¹ • torusField v (2*n) x) (u g) (t g)

def currentEdges (v : 0 < 2*n*(d*N)) (l : ℕ) (M : Mask) (c : B → B → Bits B)
    (g h : B) (x : torus (2*n*(d*N)) → B) :=
  rimEdges N l d M ((g*h)⁻¹ • torusField v (2*n) x) (c g h)

def GradeRange (a : ℕ) (u t : B → Bits B) (c : B → B → Bits B) :=
  (∀ g, Bounds a (u g) (t g)) ∧ ∀ g h, Interaction.Depends a (c g h)

omit [Group B] in
theorem grade_range (u t : B → Bits B) (c : B → B → Bits B) : ∃ a, GradeRange a u t c := by
  let w : B ⊕ B ⊕ (B × B) → Bits B :=
    Sum.elim u (Sum.elim t (Function.uncurry c))
  obtain ⟨a,h⟩ := common_range w
  exact ⟨a,fun g ↦ ⟨h (.inl g),h (.inr (.inl g))⟩,fun g l ↦ h (.inr (.inr (g,l)))⟩

namespace Wired
variable (wire : Wired p) (b₀ : GradeRange a u t c₀)
include wire b₀
omit [NeZero d] in
theorem whole_read (g : B) : p.Reads (fill v u t g) := by
  obtain ⟨e,⟨a₀⟩⟩ := wire
  refine pair_read e v a₀.pattern a₀.le ?_
  intro i x y h
  apply (show Interaction.Depends a (if i.1 then u g else t g) by
    split <;> first | exact (b₀.1 g).1 | exact (b₀.1 g).2)
  exact fun _ hi ↦ (h.smul g⁻¹) _ (box_mono (by unfold reach; omega) hi)

omit [NeZero d] in
theorem disk_read (g : B) : p.Reads (partialFill v l u t g) := by
  obtain ⟨e,⟨a₀⟩⟩ := wire
  refine pair_read e v a₀.pattern a₀.le ?_
  exact fun i x y h ↦ disk_test (b₀.1 g) (smul_periodic (field_period v rfl x) _)
    (smul_periodic (field_period v rfl y) _) i (h.smul g⁻¹)

omit [NeZero d] in
theorem arc_read (g k : B) : p.Reads (currentEdges v l M c₀ g k) := by
  obtain ⟨e,⟨a₀⟩⟩ := wire
  refine pair_read e v a₀.pattern a₀.le ?_
  exact fun i x y h ↦ rim_test (b₀.2 g k) (smul_periodic (field_period v rfl x) _)
    (smul_periodic (field_period v rfl y) _) i (h.smul (g*k)⁻¹)

end Wired

end Onsiteability.Face
