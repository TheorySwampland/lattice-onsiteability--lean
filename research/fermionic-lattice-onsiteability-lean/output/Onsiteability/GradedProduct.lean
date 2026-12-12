import Onsiteability.WiredGrade

/-! # The exact arc degrees and the neutral remainder in the physical defect -/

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
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}

def rimWord (p : PhysicalPanel P K net a f) (v : 0 < 2*n*(d*N)) (l : ℕ) (M : Mask)
    (c : B → B → Bits B) (g h : B) := value (p.program (currentEdges v l M c g h))

def completeRim (p : PhysicalPanel P K net a f) (v : 0 < 2*n*(d*N)) (l : ℕ)
    (c : B → B → Bits B) (g h : B) :=
  rimWord p v l backHalf c g h *
    (rimWord p v l bottom c g h * rimWord p v l top c g h)

omit [NeZero d] [NeZero N] [Fintype B] in
theorem east_bits (g h : B) :
    arcBits v l bottom c₀ g h + arcBits v l top c₀ g h = arcBits v l east c₀ g h := by
  funext x i
  exact congrFun (two_arcs (round l) d ((g*h)⁻¹ • torusField v (2*n) x) (c₀ g h)).symm (coord i)

omit [NeZero d] [NeZero N] [Fintype B] in
theorem whole_bits (g h : B) :
    arcBits v l backHalf c₀ g h + arcBits v l east c₀ g h =
      arcBits v l (fun _ ↦ true) c₀ g h := by
  funext x i
  exact congrFun (whole_arc (round l) d ((g*h)⁻¹ • torusField v (2*n) x) (c₀ g h)).symm (coord i)

omit [NeZero d] in
theorem rim_profile (p : PhysicalPanel P K net a f) (big : 2*(l+1+1) < N)
    (v : 0 < 2*n*(d*N)) (c₀ : B → B → Bits B) (g h : B) :
    Profile P K (completeRim p v l c₀ g h) (arcBits v l (fun _ ↦ true) c₀ g h) := by
  rw [← whole_bits,← east_bits]
  exact (edge_profile p big backHalf g h).mul
    ((edge_profile p big bottom g h).mul (edge_profile p big top g h))

omit [NeZero d] in
theorem rim_remainder (p : PhysicalPanel P K net a f) (big : 2*(l+1+1) < N)
    (b₀ : Degree.BlockLift d e₀ u t c₀)
    (m : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (z : ∀ g, IsEven (Z g).val) (norm : ∀ g i, Cut.Normalizes (Z g) (K i))
    (h : ∀ g, Profile P K (U₀ g) (zoneBits v l u t g)) (g k : B) :
    Profile P K (residueDefect Z U₀ g k * (completeRim p v l c₀ g k)⁻¹) 0 :=
  (defect_profile b₀ m z norm h g k).paired (rim_profile p big v c₀ g k)

omit [NeZero d] in
theorem full_remainder (p : PhysicalPanel P K net a f) {U : Onsiteability.U}
    (g : B) (b : Profile P K U (fullBits n d N v u t g)) :
    Profile P K (U * (value (p.program (fill v u t g)))⁻¹) 0 :=
  b.paired (p.profile (fill v u t g))

end Onsiteability.Face
