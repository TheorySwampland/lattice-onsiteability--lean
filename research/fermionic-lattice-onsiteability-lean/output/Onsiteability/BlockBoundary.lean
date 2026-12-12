import Onsiteability.BlockSample

/-!
# The two incidence identities and the unchanged three-cocycle on a finite mesh

The blocked edge coefficients and the face cochain are evaluated on
the same periodic label field as the actual vertex degree.
-/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture
open Onsiteability.Texture

variable {B : Type} [Group B] {d n : ℕ} [NeZero n] {u v : B → Bits B}
  {c : B → B → Bits B} {V : VertexRule B} {x : Config B}

theorem edge_boundary (t : Degree.BlockLift d (inputBits V) u v c)
    (p : Periodic (d*n) x) (g : B) (i : Square n) :
    (degreeSum d (applyDegree V g (g • onGrid (d*n) x)) i).toAdd =
      incidence (X n) (Y n) (edgeValues d x (u g) (v g)) i := by
  rw [← cell_degree V g p,t.1,sample_div p]

omit [NeZero n] in
theorem cell_d₁ (d : ℕ) (x : Config B) (u : B → Bits B) (g h : B) (i : Square n) :
    cellValue d x (d₁ pull u g h) i = cellValue d x (u h) i - cellValue d x (u (g*h)) i +
      cellValue d (h • x) (u g) i := by
  rw [d₁,← cell_pull]
  rfl

theorem face_boundary (t : Degree.BlockLift d (inputBits V) u v c)
    (p : Periodic (d*n) x) (g h : B) :
    edgeValues (n := n) d x (u h) (v h) - edgeValues d x (u (g*h)) (v (g*h)) +
      edgeValues d (h • x) (u g) (v g) =
      gradient (X n) (Y n) (cellValue d x (c g h)) := by
  funext i
  obtain ⟨w,i⟩ := i
  obtain ⟨a,b⟩ := t.2 g h
  cases w
  · change cellValue d x (v h) i - cellValue d x (v (g*h)) i + cellValue d (h • x) (v g) i =
      step (reduce n ex) (cellValue d x (c g h)) i
    rw [← cell_d₁,sub_eq_zero.mp b,cell_step p]
  · change cellValue d x (u h) i - cellValue d x (u (g*h)) i + cellValue d (h • x) (u g) i =
      step (reduce n ey) (cellValue d x (c g h)) i
    rw [← cell_d₁,eq_neg_of_add_eq_zero_left a,field_minus,cell_step p]

omit [NeZero n] in
theorem constant_boundary {a b : B → Bits B} (t : Degree.Lifts (inputBits V) a b c)
    (d : ℕ) (x : Config B) (g h k : B) (i : Square n) :
    cellValue d x (c h k) i - cellValue d x (c (g*h) k) i +
      cellValue d x (c g (h*k)) i - cellValue d (k • x) (c g h) i =
      Degree.strong 1 c g h k := by
  have e := congrArg (fun f ↦ cellValue d x f i) (t.constant 1 g h k)
  exact e

theorem removable_boundary (u v : Bits B) (g : B)
    (e : square (move ex) (move ey) d (inputBits V g) =
      d₀ pull (div (move ex ^ d) (move ey ^ d) u v) g)
    (p : Periodic (d*n) x) (i : Square n) :
    (degreeSum d (applyDegree V g (g • onGrid (d*n) x)) i).toAdd =
      incidence (X n) (Y n) (edgeValues d (g • x) u v) i -
      incidence (X n) (Y n) (edgeValues d x u v) i := by
  rw [← cell_degree V g p,e,d₀,← sample_div p,← sample_div (smul_periodic p g),← cell_pull]
  rfl

end Onsiteability.Face
