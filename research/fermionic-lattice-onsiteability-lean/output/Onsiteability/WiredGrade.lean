import Onsiteability.GradeArc

/-! # From the actual pair programs to the matching edge currents -/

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

def zoneBits (v : 0 < 2*n*(d*N)) (l : ℕ) (u t : B → Bits B) (g : B)
    (x : torus (2*n*(d*N)) → B) (i : Square N) :=
  diskValue (round l) d u t g (g⁻¹ • torusField v (2*n) x) (coord i)

def arcBits (v : 0 < 2*n*(d*N)) (l : ℕ) (M : Mask) (c : B → B → Bits B) (g h : B)
    (x : torus (2*n*(d*N)) → B) (i : Square N) :=
  arcValue (round l) M d ((g*h)⁻¹ • torusField v (2*n) x) (c g h) (coord i)

def residueDefect (Z U₀ : B → U) (g h : B) :=
  U₀ g * act (Z g) (U₀ h) * (U₀ (g*h))⁻¹

omit [NeZero d] in
theorem disk_profile (p : PhysicalPanel P K net a f) (big : 2*(l+1+1) < N)
    (g : B) :
    Profile P K (value (p.program (partialFill v l u t g))) (zoneBits v l u t g) := by
  have q := p.profile (partialFill v l u t g)
  have e : (fun x ↦ Texture.incidence (Texture.X N) (Texture.Y N) (partialFill v l u t g x)) =
      zoneBits v l u t g := by
    funext x i
    exact disk_incidence (w := g⁻¹ • torusField v (2*n) x) big (u g) (t g) i
  rwa [e] at q

omit [NeZero d] in
theorem edge_profile (p : PhysicalPanel P K net a f) (big : 2*(l+1+1) < N)
    (M : Mask) (g h : B) :
    Profile P K (value (p.program (currentEdges v l M c₀ g h))) (arcBits v l M c₀ g h) := by
  have q := p.profile (currentEdges v l M c₀ g h)
  have e : (fun x ↦ Texture.incidence (Texture.X N) (Texture.Y N) (currentEdges v l M c₀ g h x)) =
      arcBits v l M c₀ g h := by
    funext x i
    exact rim_incidence (M := M) (d := d) (a := c₀ g h)
      (w := (g*h)⁻¹ • torusField v (2*n) x) big i
  rwa [e] at q

omit [NeZero d] in
theorem defect_profile (b₀ : Degree.BlockLift d e₀ u t c₀)
    (m : ∀ g x, conjugate (Z g) (P.P (g⁻¹ • x)) = P.P x)
    (z : ∀ g, IsEven (Z g).val) (norm : ∀ g i, Cut.Normalizes (Z g) (K i))
    (h : ∀ g, Profile P K (U₀ g) (zoneBits v l u t g)) (g k : B) :
    Profile P K (residueDefect Z U₀ g k) (arcBits v l (fun _ ↦ true) c₀ g k) := by
  have q := ((h g).mul ((h k).turn (fun x ↦ g⁻¹ • x) (m g) (z g) (norm g))).mul (h (g*k)).inv
  have e : zoneBits v l u t g + (zoneBits v l u t k ∘ (fun x ↦ g⁻¹ • x)) + zoneBits v l u t (g*k) =
      arcBits v l (fun _ ↦ true) c₀ g k := by
    funext x i
    exact congrFun (disk_coboundary b₀ (round l) (torusField v (2*n) x) g k) (coord i)
  rw [e] at q
  exact q

end Onsiteability.Face
