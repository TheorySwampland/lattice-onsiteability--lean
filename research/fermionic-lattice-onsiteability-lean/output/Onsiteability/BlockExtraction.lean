import Onsiteability.EvenBlocks

/-!
# Blocking and word extraction from the common family

A single pair of finite label rules controls the extracted Majorana
word at every size. The last phase remains a function of the whole
configuration. This step precedes the disk comparison.
-/

noncomputable section
namespace Onsiteability
open Face Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

def Face.Setup.Extraction (H : Setup S q b C M) (α : VertexPhase B) (d : ℕ) [NeZero d] : Prop :=
  ∃ (x y u v : B → Bits B) (c : B → B → Bits B),
    Density.Degree.Lifts (inputBits H.rule) x y c ∧
    Density.Degree.BlockLift d (inputBits H.rule) u v c ∧
    (∀ g h k, Density.d₂ Density.pull c g h k =
      Density.const B (Density.Degree.strong 1 c g h k)) ∧
    (∀ g h k l, Density.d₃ Density.trivial (Density.Degree.strong 1 c) g h k l = 0) ∧
    (Density.Degree.StrongZero c → Removable H.rule) ∧
    ∀ (N : ℕ) [NeZero N], M ≤ d*N → ∃ L : Setup S q b C (d*N), L.Uses H.rule α ∧
      ∀ g z, EvenBlocks (zones f.cell D n b r j m d B (N := N))
        (L.residue g z * (edgeWord n d u v g z)⁻¹)

variable [Finite B]

theorem Face.Setup.extraction (H : Setup S q b C M) (α : VertexPhase B)
    (l : Face.Descent H.rule) (size : vertexSize b r j m ≤ n)
    (tail : ∀ N ≥ M, ∃ L : Setup S q b C N, L.Uses H.rule α)
    (d : ℕ) [NeZero d] (e : d = Nat.card B) : H.Extraction α d := by
  obtain ⟨_,x,y,c,t,q,r,_,_,z⟩ := l
  obtain ⟨u,v,h⟩ := t.clear 1
  rw [← e] at h
  refine ⟨x,y,u,v,c,t,h,q,r,z,fun N _ m ↦ ?_⟩
  obtain ⟨L,g⟩ := tail _ m
  exact ⟨L,g,g.extract_word h size⟩

def BlockExtraction (s : Section e) (f : Family G) : Prop :=
  ∃ q, RegularCopy e q ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (H : Setup S q b C a)
      (α : VertexPhase B), H.Law α ∧ Face.Descent H.rule ∧
      let d := Nat.card B
      let _ : NeZero d := ⟨Nat.ne_of_gt Nat.card_pos⟩
      H.Extraction α d

theorem VertexDescent.extraction (h : VertexDescent s f) : BlockExtraction s f := by
  obtain ⟨q,hq,D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,S,C,H,α,l,p,y⟩ := t b hb n hn pn sub
  let _ : NeZero (Nat.card B) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  exact ⟨v,R,X,a,S,C,H,α,l,p,H.extraction α p (max_le_iff.mp hn).2 y _ rfl⟩

variable [Finite G]

theorem Admissible.block_extraction (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : BlockExtraction s f :=
  (h.vertex_descent he input).extraction

theorem Vanishing.block_extraction (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    BlockExtraction s f := (z.vertex_descent he h).extraction

end Onsiteability
