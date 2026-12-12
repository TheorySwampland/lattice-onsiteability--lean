import Onsiteability.VertexReadout

/-!
# An actual table on the four labels at each vertex

The order is the base face, the top neighbor, the right neighbor and
the diagonal. The extension below serves only to evaluate an entry.
-/

noncomputable section
namespace Onsiteability.Face
open scoped Classical

abbrev Quad (B : Type) := B × B × B × B

variable {N : ℕ} {B : Type}

def paint (i : Grid N) (v : Quad B) (j : Grid N) :=
  if j.1 = i.1 then (if j.2 = i.2 then v.1 else v.2.1)
  else (if j.2 = i.2 then v.2.2.1 else v.2.2.2)

theorem around_paint (p : 2 ≤ N) (i : Grid N) (v : Quad B) : around i (paint i v) = v := by
  simp [around,paint,Side.next,(Side.inc_ne p i.1).symm,(Side.inc_ne p i.2).symm]

variable [Group B] {G : Type} [Group G] {e : Extension G B} {s : Section e}
  {K : Grid N → Region} {X : B → (Grid N → B) → U} {T' : G →* U}

def rotate (g : B) (v : Quad B) : Quad B := (g*v.1,g*v.2.1,g*v.2.2.1,g*v.2.2.2)

theorem around_smul (g : B) (i : Grid N) (z : Grid N → B) :
    around i (g • z) = rotate g (around i z) := rfl

theorem paint_smul (g : B) (i : Grid N) (v : Quad B) :
    g • paint i v = paint i (rotate g v) := by
  funext j
  simp only [Pi.smul_apply,paint,rotate,smul_eq_mul]
  split_ifs <;> rfl

def readFour (K : Grid N → Region) (X : B → (Grid N → B) → U)
    (i : Grid N) (g : B) (v : Quad B) := Piece.read (K i) (X g (paint i v))

def FourLaw (s : Section e) (K : Grid N → Region) (T' : G →* U)
    (X : B → (Grid N → B) → U) : Prop :=
  let F := readFour K X
  (∀ i g z, Piece.read (K i) (X g z) = F i g (around i z)) ∧
  (∀ i g v, LocalDegree (K i) (F i g v).1 (F i g v).2) ∧
  (∀ i g h v, (F i (g*h) v).2 = (F i g v).2 * (F i h (rotate g⁻¹ v)).2 ∧
    ∃! a : Phase, (F i (g*h) v).1 =
      phase a * ((F i g v).1 * act (T' (lift s g)) (F i h (rotate g⁻¹ v)).1)) ∧
  ∀ g z, (∏ i, (F i g (around i z)).2) = 1 ∧
    ∃! a : Phase, X g z = phase a * across (fun i ↦ (F i g (around i z)).1)

theorem VertexLaw.four (law : VertexLaw s K T' X) (p : 2 ≤ N)
    (locality : ∀ i g z z', around i z = around i z' →
      Piece.read (K i) (X g z) = Piece.read (K i) (X g z')) : FourLaw s K T' X := by
  have r (i g z) : Piece.read (K i) (X g z) = readFour K X i g (around i z) :=
    locality i g z _ (around_paint p i _).symm
  refine ⟨r,fun i g v ↦ ((law.1 g (paint i v)).1 i (Finset.mem_univ i)).1.1,?_,?_⟩
  · intro i g h v
    have q := law.2.2 i g h (paint i v)
    dsimp only at q
    rw [paint_smul] at q
    exact q
  intro g z
  have q := law.total g z
  simp only [Piece.unitary,Piece.degreeAt,r] at q
  exact q

variable {n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}
variable {pn : 0 < n}

theorem TileData.four_law (h : TileData e f D j r k pn v R Y)
    (eq : GridEquations s f n D j r k m Y v R A T P)
    (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
    (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
    (p : 2 ≤ N) (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    FourLaw s (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m))) T'
      (reduced s A' T' Y P E) := by
  have pos : 0 < N := by omega
  have law := (eq.vertex_equations pad H pn pos wide size).law pad pn pos
  exact law.four p fun _ g _ _ a ↦ h.read_vertex eq pad H pos size a g

end Onsiteability.Face
